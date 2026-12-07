import StrataBoole
import C0VC.StrataBoole.DDM

/-!
StrataBoole.Verify

Runs the Strata Boole verifier on a lowered program and reports each proof
obligation at the C0 source location that produced it.
-/

namespace C0VC.StrataBoole.Verify

open C0VC.StrataBoole

inductive Status where
  | proved
  /-- The solver found a counterexample. -/
  | failed
  | unknown
  | timeout
  | error (msg : String)
deriving Inhabited, BEq

structure Outcome where
  obligation : String
  status : Status
  info : Option LabelInfo
deriving Inhabited

private def containsInfix (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Find the C0 label an obligation was generated from. Strata prefixes and suffixes labels. -/
def findLabel (labels : Array LabelInfo) (obligation : String) : Option LabelInfo :=
  let padded := "_" ++ obligation ++ "_"
  labels.foldl
    (fun best info =>
      if containsInfix padded ("_" ++ info.label ++ "_") then
        match best with
        | some b => if info.label.length > b.label.length then some info else best
        | none => some info
      else best)
    none

private def describe (obligation : String) (info? : Option LabelInfo) : String :=
  if containsInfix obligation "entry_invariant" then
    "loop invariant may not hold on loop entry"
  else if containsInfix obligation "maintain_invariant" then
    "loop invariant may not be preserved by the loop body"
  else match info? with
    | some info => info.message
    | none => s!"generated obligation `{obligation}` may not hold"

def location (fileName : String) (info? : Option LabelInfo) : String :=
  match info? >>= (·.span) with
  | some span => s!"{span.fileName}:{span.startLoc.line}:{span.startLoc.col}"
  | none =>
      match info? with
      | some info => s!"{fileName}: in {info.procedure}"
      | none => fileName

def Outcome.render (fileName : String) (o : Outcome) : Option String :=
  let loc := location fileName o.info
  let what := describe o.obligation o.info
  match o.status with
  | .proved => none
  | .failed => some s!"{loc}: error: {what}"
  | .unknown => some s!"{loc}: error: {what} (solver returned unknown)"
  | .timeout => some s!"{loc}: error: {what} (solver timed out)"
  | .error msg => some s!"{loc}: error: {what} (solver error: {msg.trimAscii})"

/--
Whether the solver found a counterexample to the obligation's validity. Strata
reports a counterexample as unknown when the obligation went through a step it
cannot yet check models against (loop and call elimination), so look at the
raw solver result: a counterexample to the abstracted obligation means the
contracts and invariants are not enough to prove it, which is a failure.
-/
private def foundCounterexample (o : Core.VCOutcome) : Bool :=
  o.solverLog.any fun path => path.any fun entry =>
    entry.phase == "solver.val" && match entry.result with
      | .sat _ => true
      | _ => false

/-- Verify a lowered program with the given SMT solver executable. -/
def run (fileName : String) (program : Program) (solver : String) (timeout : Nat := 10) :
    IO (Array Outcome) := do
  let source := Codegen.run program
  let ddm ← DDM.booleTextToDDMProgram s!"{fileName}.boole.st" source
  -- Native SMT arrays decide read-over-write chains that the default
  -- axiomatized map encoding leaves unknown. Boole drops quantifier triggers,
  -- so z3 needs model-based instantiation to use quantified facts such as
  -- heap well-formedness and spec-function bodies.
  --
  -- The timeout is passed to the solver as a soft limit, so a slow obligation
  -- comes back as unknown instead of the solver being killed (which Strata
  -- reports with a debug trace). The hard limit is a backstop.
  let isZ3 := (solver.splitOn "/").getLast!.startsWith "z3"
  let softLimit := toString (timeout * 1000)
  let options : Core.VerifyOptions :=
    { Core.VerifyOptions.quiet with
      solverTimeout := 2 * timeout + 5
      useArrayTheory := true
      solverOptions :=
        if isZ3 then #[("smt.mbqi", "true"), ("timeout", softLimit)]
        else #[("tlimit-per", softLimit)] }
  let results ← Strata.Boole.verify solver ddm (options := options)
  pure <| results.map fun r =>
    let status :=
      if r.isSuccess then Status.proved
      else if r.isFailure then .failed
      else match r.outcome with
        | .error (.solverTimeout _) => .timeout
        | .error e => .error (toString e)
        | .ok o =>
            if foundCounterexample o then .failed else .unknown
    { obligation := r.obligation.label, status, info := findLabel program.labels r.obligation.label }

end C0VC.StrataBoole.Verify
