/-
The c0vc test harness, run with `lake test`.

    lake test                          run every suite
    lake test -- --update              rewrite the expected-output files
    lake test -- -j 4 verify/loops     run with 4 jobs, only matching tests

Each suite is a directory of C0 programs (or, for `cli`, argument files) with
an expected-output file next to each test. A `// args: ...` line in a program
adds compiler options. See tests/README.md.

The harness runs the c0vc binary as a separate process, so it tests exactly
what users run. It builds the binary first unless $C0VC names one.
-/

open System

namespace Harness

/-! ## Processes -/

structure Output where
  stdout : String
  stderr : String
  code : UInt32

def run (cmd : String) (args : Array String) (cwd : Option FilePath := none) : IO Output := do
  let out ← IO.Process.output { cmd, args, cwd }
  pure { stdout := out.stdout, stderr := out.stderr, code := out.exitCode }

/-- Run an executable with a CPU-time limit. The shell `exec`s the program, so
the exit status is the program's own (128 + N for signal N) and no wrapper or
shell is left to print messages about signals. A program that runs out of
time gets SIGXCPU. -/
def runProgram (exe : FilePath) (cwd : FilePath) (seconds : Nat) : IO Output :=
  run "sh" #["-c", s!"ulimit -c 0; ulimit -t {seconds}; exec \"$0\"", exe.toString] cwd

/-! ## Expected output -/

def lines (s : String) : List String :=
  (s.splitOn "\n").filter (· ≠ "")

def status (code : UInt32) : String :=
  match code with
  | 0 => "exit 0"
  | 152 => "timeout (SIGXCPU)"
  | 134 => "abort (SIGABRT)"
  | 136 => "arithmetic error (SIGFPE)"
  | 139 => "segmentation fault (SIGSEGV)"
  | 140 => "memory error (SIGUSR2)"
  | n => s!"exit {n}"

/-- Compiler options from `// args: ...` lines. -/
def testArgs (source : String) : Array String :=
  (source.splitOn "\n").foldl (init := #[]) fun acc line =>
    if line.startsWith "// args: " then
      acc ++ (((line.drop "// args: ".length).toString.splitOn " ").filter (· ≠ "")).toArray
    else acc

/-- `n of m proof obligations verified`, from the last line of `--verify`. -/
def provedCounts (output : String) : Option (Nat × Nat) := do
  let last ← (lines output).getLast?
  let words := (last.splitOn " ").filter (· ≠ "")
  let i ← words.findIdx? (· == "of")
  if i == 0 then none
  let proved ← words[i - 1]?.bind String.toNat?
  let total ← words[i + 1]?.bind String.toNat?
  pure (proved, total)

def hasMain (source : String) : Bool :=
  (source.splitOn "int main(").length > 1 || (source.splitOn "int main (").length > 1

/-! ## Tests -/

inductive Kind where
  /-- Compile and run; the expected file holds the program's output and exit status. -/
  | run
  /-- The compiler must reject the program; the expected file holds the diagnostics. -/
  | reject
  /-- Verify; the expected file holds the verifier's report. -/
  | verify
  /-- The program must verify completely; no expected file. -/
  | proved
  /-- Run c0vc with the arguments in a `.args` file. -/
  | cli
deriving BEq

structure Test where
  suite : String
  kind : Kind
  /-- The test file, relative to the repository root. -/
  file : FilePath

def Test.name (t : Test) : String := t.file.toString

def Test.expectedFile (t : Test) : FilePath :=
  t.file.withExtension "expected"

inductive Result where
  | pass
  | fail (why : String)
  /-- The actual output, to compare with the expected file. -/
  | output (actual : String)

structure Config where
  c0vc : FilePath
  update : Bool
  jobs : Nat
  filters : List String
  runTimeout : Nat := 10

def withTempDir (f : FilePath → IO α) : IO α := do
  let dir ← IO.FS.createTempDir
  try f dir finally IO.FS.removeDirAll dir

/-- Compile `file` (in `dir`) to an executable and run it. -/
def compileAndRun (cfg : Config) (dir : FilePath) (file : String) (args : Array String) :
    IO (Except String Output) :=
  withTempDir fun tmp => do
    let exe := tmp / "p.exe"
    let cc ← run cfg.c0vc.toString (#["--emit=exe"] ++ args ++ #["-o", exe.toString, file]) dir
    if cc.code != 0 then
      return .error cc.stderr
    return .ok (← runProgram exe tmp cfg.runTimeout)

/--
Differential check: a program the verifier proves completely must run without
a contract failure, arithmetic error or memory error when compiled with `-d`.
-/
def differential (cfg : Config) (dir : FilePath) (file : String) (args : Array String) :
    IO (Option String) := do
  match ← compileAndRun cfg dir file (#["-d"] ++ args) with
  | .error err => pure (some s!"verified, but does not compile with -d:\n{err}")
  | .ok out =>
      if out.code == 0 || out.code == 152 then pure none
      else pure (some s!"verified, but fails at run time with -d: {status out.code}\n{out.stderr}")

def runTest (cfg : Config) (t : Test) : IO Result := do
  let dir := t.file.parent.getD "."
  let file := t.file.fileName.getD t.name
  let source ← IO.FS.readFile t.file
  let args := testArgs source
  match t.kind with
  | .run =>
      match ← compileAndRun cfg dir file args with
      | .error err =>
          pure (.output (String.intercalate "\n" ((lines err).map ("compile: " ++ ·) ++ ["status: compile error"])))
      | .ok out =>
          let stderr := (lines out.stderr).map ("stderr: " ++ ·)
          pure (.output (String.intercalate "\n" (lines out.stdout ++ stderr ++ [s!"status: {status out.code}"])))
  | .reject =>
      withTempDir fun tmp => do
        let out ← run cfg.c0vc.toString (args ++ #["-o", (tmp / "out").toString, file]) dir
        if out.code == 0 then
          pure (.fail "compiled, but should have been rejected")
        else
          pure (.output (String.intercalate "\n" (lines out.stdout ++ lines out.stderr)))
  | .verify | .proved =>
      let out ← run cfg.c0vc.toString (#["--verify"] ++ args ++ #[file]) dir
      let report := String.intercalate "\n" (lines out.stdout ++ lines out.stderr)
      let complete := match provedCounts out.stdout with
        | some (p, n) => p == n
        | none => false
      if t.kind == .proved && !complete then
        return .fail s!"does not verify completely:\n{report}"
      if complete && hasMain source then
        if let some why ← differential cfg dir file args then
          return .fail why
      if t.kind == .proved then pure .pass else pure (.output report)
  | .cli =>
      let argv := ((source.trimAscii.toString.splitOn " ").filter (· ≠ "")).toArray
      let out ← run cfg.c0vc.toString argv dir
      pure (.output (String.intercalate "\n"
        (lines out.stdout ++ (lines out.stderr).map ("stderr: " ++ ·) ++ [s!"status: {status out.code}"])))

/-- Compare with (or, with --update, write) the expected file. -/
def check (cfg : Config) (t : Test) : IO (Option String) := do
  match ← runTest cfg t with
  | .pass => pure none
  | .fail why => pure (some why)
  | .output actual =>
      let actual := actual ++ "\n"
      if cfg.update then
        IO.FS.writeFile t.expectedFile actual
        return none
      if !(← t.expectedFile.pathExists) then
        return some s!"missing {t.expectedFile}; run `lake test -- --update`"
      let expected ← IO.FS.readFile t.expectedFile
      if expected == actual then
        return none
      withTempDir fun tmp => do
        IO.FS.writeFile (tmp / "actual") actual
        let d ← run "diff" #["-u", "--label", "expected", "--label", "actual",
          t.expectedFile.toString, (tmp / "actual").toString]
        pure (some d.stdout.trimAsciiEnd.toString)

/-! ## Suites -/

def suites : List (String × Kind × FilePath × String) :=
  [ ("run", .run, "tests/run", "c0")
  , ("reject", .reject, "tests/reject", "c0")
  , ("verify", .verify, "tests/verify", "c0")
  , ("examples", .proved, "examples/verified", "c0")
  , ("cli", .cli, "tests/cli", "args")
  ]

def collect : IO (Array Test) := do
  let mut tests := #[]
  for (suite, kind, dir, ext) in suites do
    if !(← dir.pathExists) then continue
    let entries ← dir.readDir
    let files := entries.filter (·.path.extension == some ext) |>.map (·.path)
    for file in files.qsort (·.toString < ·.toString) do
      tests := tests.push { suite, kind, file }
  pure tests

/-- Run `jobs` at a time, preserving order. -/
def parallelMap (jobs : Nat) (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.replicate xs.size (none : Option β))
  let worker : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < xs.size then
        let r ← f xs[i]
        results.modify (·.set! i (some r))
      else break
  let tasks ← (List.range (max jobs 1)).mapM fun _ => IO.asTask worker (prio := .dedicated)
  for t in tasks do
    let _ ← IO.ofExcept t.get
  pure ((← results.get).filterMap id)

def parseArgs (cfg : Config) : List String → Except String Config
  | [] => .ok cfg
  | "--update" :: rest => parseArgs { cfg with update := true } rest
  | "-j" :: n :: rest =>
      match n.toNat? with
      | some n => parseArgs { cfg with jobs := n } rest
      | none => .error s!"-j expects a number, got `{n}`"
  | arg :: rest =>
      if arg.startsWith "-" then .error s!"unknown option `{arg}`"
      else parseArgs { cfg with filters := cfg.filters ++ [arg] } rest

def buildCompiler : IO (Option FilePath) := do
  if let some path ← IO.getEnv "C0VC" then
    return some path
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let out ← run lake #["build", "c0vc"]
  if out.code != 0 then
    IO.eprintln s!"building c0vc failed:\n{out.stdout}{out.stderr}"
    return none
  return some ((← IO.currentDir) / ".lake" / "build" / "bin" / "c0vc")

def main (args : List String) : IO UInt32 := do
  let some c0vc ← buildCompiler | return 1
  let c0vc ← IO.FS.realPath c0vc
  let nproc ← try run "nproc" #[] catch _ => pure { stdout := "", stderr := "", code := 1 }
  let jobs := nproc.stdout.trimAscii.toString.toNat?.getD 4
  let cfg ← match parseArgs { c0vc, update := false, jobs, filters := [] } args with
    | .ok cfg => pure cfg
    | .error e => IO.eprintln s!"c0vc_test: {e}"; return 2
  let tests := (← collect).filter fun t =>
    cfg.filters.isEmpty || cfg.filters.any fun f => (t.name.splitOn f).length > 1
  let results ← parallelMap cfg.jobs tests fun t => do
    let r ← try check cfg t catch e => pure (some s!"harness error: {e}")
    match r with
    | none => pure ()
    | some why => IO.println s!"FAIL {t.name}\n{why}\n"
    pure (t, r)
  if cfg.update then
    IO.println s!"updated expected output for {tests.size} tests"
    return 0
  let mut failed := 0
  for suite in suites.map (·.1) do
    let mine := results.filter (·.1.suite == suite)
    if mine.isEmpty then continue
    let bad := (mine.filter (·.2.isSome)).size
    failed := failed + bad
    IO.println s!"{suite}: {mine.size - bad} of {mine.size} passed"
  return if failed == 0 then 0 else 1

end Harness

def main (args : List String) : IO UInt32 := Harness.main args
