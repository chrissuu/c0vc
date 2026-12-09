import C0VC.Ast.ParsedAst
import C0VC.LLVM.IR
import C0VC.LLVM.Runtime
open C0VC
open C0VC.Ast
open C0VC.LLVM.IR
open C0VC.LLVM.Runtime

namespace C0VC.LLVM.EmitLlvm

def emitTau : IR.Tau → String
  | .i1 => "i1"
  | .i8 => "i8"
  | .i32 => "i32"
  | .void => "void"
  | .ptr => "ptr"
  | .struct name => s!"%struct.{name}"

def emitBinOp : IR.BinOp → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .sdiv => "sdiv"
  | .srem => "srem"
  | .and => "and"
  | .xor => "xor"
  | .or => "or"
  | .shl => "shl"
  | .ashr => "ashr"
  | .slt => "slt"
  | .sgt => "sgt"
  | .sle => "sle"
  | .sge => "sge"
  | .eq => "eq"
  | .ne => "ne"

def isCmpOp : IR.BinOp → Bool
  | .add
  | .sub
  | .mul
  | .sdiv
  | .srem
  | .and
  | .xor
  | .or
  | .shl
  | .ashr => false
  | .slt
  | .sgt
  | .sle
  | .sge
  | .eq
  | .ne => true

def emitArgs (args : List IR.Arg) : String :=
  ", ".intercalate (List.map (λ (tau, varName) => s!"{emitTau tau} %{varName}") args)

def emitSourceFunctionName (fname : String) : String :=
  "_c0_" ++ fname

def emitCalleeName : IR.Callee → String
  | .source fname => emitSourceFunctionName fname
  | .external fname => fname
  | .runtime fname => fname

mutual
def emitFEvals (args : List (IR.Tau × IR.Val)) : String :=
  ", ".intercalate (List.map
  (λ (tau, arg) => s!"{emitTau tau} {emitVal arg}") args)


/-- The global holding a constant string. Equal strings share one global. -/
def strGlobalName (s : String) : String :=
  s!"@__c0vc_str_{hash s}"

/-- A string as an LLVM constant byte array, with a terminating NUL. -/
def emitStrConstant (s : String) : String :=
  let bytes := s.toUTF8.toList ++ [0]
  let body := bytes.foldl (fun acc b =>
    let c := Char.ofNat b.toNat
    if b.toNat ≥ 32 && b.toNat < 127 && c != '"' && c != '\\' then acc.push c
    else
      let hex := Nat.toDigits 16 b.toNat
      let hex := if hex.length < 2 then '0' :: hex else hex
      acc ++ "\\" ++ String.ofList (hex.map Char.toUpper)) ""
  s!"{strGlobalName s} = private unnamed_addr constant [{bytes.length} x i8] c\"{body}\""

def emitVal : IR.Val → String
  | .void => ""
  | .str s => strGlobalName s
  | .var t => s!"%{t.name}"
  | .ptr t => s!"%{t.name}"
  | .null => "null"
  | .bitVec bv => toString (Int32.ofInt (bv.toInt))
end

def emitExpr : IR.Expr → String
  | .binop op tau lhs rhs =>
    s!"{if isCmpOp op then "icmp " else ""}{emitBinOp op} {emitTau tau} {emitVal lhs}, {emitVal rhs}"
  | .call tau callee args =>
    s!"call {emitTau tau} @{emitCalleeName callee}({emitFEvals args})"

def emitStm (retTau : IR.Tau) : IR.Stm → String
  | .assign dest src  => s!"{emitVal dest} = {emitExpr src}"

  | .callVoid callee args =>
    s!"call void @{emitCalleeName callee}({emitFEvals args})"

  | .label l =>
    s!"{l.name}:"

  | .brJump l =>
    s!"br label %{l.name}"

  | .brIte val thenBranch elseBranch =>
    s!"br i1 {emitVal val}, label %{thenBranch.name}, label %{elseBranch.name}"

  | .ret val =>
    match retTau with
    | .void => s!"ret void"
    | _ => s!"ret {emitTau retTau} {emitVal val}"

  | .alloca ptr tau =>
    s!"{emitVal ptr} = alloca {emitTau tau}"

  | .store tau val ptr =>
    s!"store {emitTau tau} {emitVal val}, ptr {emitVal ptr}"

  | .load dest tau ptr =>
    s!"{emitVal dest} = load {emitTau tau}, ptr {emitVal ptr}"

  | .gep dest sourceType base indices =>
    s!"{emitVal dest} = getelementptr inbounds {emitTau sourceType}, ptr {emitVal base}, {emitFEvals indices}"

def emitStructDecl (decl : String × List IR.Tau) : String :=
  let (name, fields) := decl
  s!"%struct.{name} = type \{ {String.intercalate ", " (fields.map emitTau)} }"

def emitFdefn (fdefn : IR.FunctionDef) : String :=
  let emitStms := fdefn.stms.map (emitStm fdefn.tau)
  let markIndent := fdefn.stms.map (fun stm => match stm with | .label _ => false | _ => true)

  let formattedEmitStm :=
    (List.zip markIndent emitStms)
      |> List.map (fun (indent, rawEmitStm) =>
        if indent then "\t" ++ rawEmitStm else rawEmitStm)
      |> String.intercalate "\n"

  let fname' := emitSourceFunctionName fdefn.fname

  s!"define {emitTau fdefn.tau} "
  ++ s!"@{fname'}({emitArgs fdefn.args}) "
  ++ "{"
  ++ "\n"
  ++ formattedEmitStm
  ++ "\n"
  ++ "}"

/--
Parameter types of a function implemented in C. C passes `bool` zero-extended,
so `i1` parameters need `zeroext`; without it the callee may read garbage in
the upper bits.
-/
def emitParamTaus (taus : List IR.Tau) : String :=
  ", ".intercalate (taus.map fun
    | .i1 => "i1 zeroext"
    | tau => emitTau tau)

def emitRuntimeDecl (fn : Runtime.Fn) : String :=
  s!"declare {emitTau (Runtime.retTau fn)} @{Runtime.name fn}({emitParamTaus (Runtime.argsTau fn)})"

def runtimeDecls : String :=
  String.intercalate "\n" (Runtime.all.map emitRuntimeDecl)

def emitExternalDecl (decl : IR.FunctionDef) : String :=
  s!"declare {emitTau decl.tau} @{decl.fname}({emitParamTaus (decl.args.map (fun (tau, _) => tau))})"

def dedupStrings : List String → List String :=
  let rec go (seen acc rest : List String) :=
    match rest with
    | [] => acc.reverse
    | s :: ss =>
      if seen.contains s then
        go seen acc ss
      else
        go (s :: seen) (s :: acc) ss
  go [] []

def externalDecls (program : IR.Program) : String :=
  String.intercalate "\n" (dedupStrings ((program.filter (fun fdefn => fdefn.external)).map emitExternalDecl))

private def stmVals : IR.Stm → List IR.Val
  | .assign _ (.call _ _ args) | .callVoid _ args => args.map (·.2)
  | .assign _ (.binop _ _ lhs rhs) => [lhs, rhs]
  | .brIte val _ _ | .ret val => [val]
  | .store _ val ptr => [val, ptr]
  | .load _ _ ptr => [ptr]
  | .gep _ _ base indices => base :: indices.map (·.2)
  | _ => []

private def stmStrings (stm : IR.Stm) : List String :=
  (stmVals stm).filterMap fun
    | .str s => some s
    | _ => none

def run (program : IR.Program) (fileName : String): IO Unit :=
  let rawProgram := "\n\n".intercalate ((program.filter (fun fdefn => not fdefn.external)).map emitFdefn)
  let structDecls :=
    program.foldl (fun acc fdefn => acc ++ fdefn.structs.map emitStructDecl) []
    |> dedupStrings
    |> String.intercalate "\n"
  let decls := [runtimeDecls, externalDecls program].filter (fun s => not s.isEmpty)
  let strings :=
    program.foldl (fun acc fdefn => acc ++ fdefn.stms.flatMap stmStrings) []
    |> dedupStrings
    |>.map emitStrConstant
    |> String.intercalate "\n"
  let sections := [structDecls, strings, String.intercalate "\n" decls, rawProgram].filter (fun s => not s.isEmpty)
  IO.FS.writeFile fileName (String.intercalate "\n\n" sections)

end C0VC.LLVM.EmitLlvm
