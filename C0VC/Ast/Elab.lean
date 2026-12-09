/-
Elaboration

Desugars the any syntactic sugar of C0 and makes some conveniences as to
allow for better proof automation by Boole and relevant backends.

Currently, the following are elaborated:
1. Assignment ops
2. Unary ops (!, ~, -)
3. For loops
4. Typedefs
5. &&, || operators

Depending on whether we want to allow a "do-faithful-translation" functionality,
we may want to have a flag that turns the elaborator on and off.

Since typechecker (mostly) works on the elaborated AST, we can still resume
typechecking on the elaborated AST, but lowering to Boole happens on the original
AST.

The elaborator also resolves typedefs that may have been defined throughout
the source file.
-/

import C0VC.Lib
import C0VC.Ast.ParsedAst
import C0VC.Ast.Trans
import C0VC.Utils.SrcSpan
import C0VC.Utils.Temp
import Std.Data.HashMap

open C0VC.Ast
open C0VC.Utils.SrcSpan
open C0VC.Utils.Temp
open Std.HashMap

abbrev Env := Std.HashMap String Tau

namespace C0VC.Elab

structure FnInfo where
  retType : Tau
  paramTypes : List Tau
  defined : Bool
  external : Bool

abbrev FnEnv := Std.HashMap String FnInfo

def mkElabExpr (node : Expr) (span : Option SrcSpan) : MarkedExpr :=
  MarkedExpr.mk node span

instance : Inhabited MarkedExpr where
  default := mkElabExpr .trueLit none

def mkElabStm (node : Stm) (span : Option SrcSpan) : MarkedStm :=
  MarkedStm.mk node span

def mkElabAnno (node : Anno) (span : Option SrcSpan) : MarkedAnno :=
  MarkedAnno.mk node span

/--
Expand typedef names. Each expansion adds a new name to `seen`, so a chain has
at most `env.size` steps; the fuel only makes that bound visible to Lean.
-/
def resolveTypeName (env : Env) (seen : Std.HashSet String) (tau : Tau) : Except String Tau :=
  go (env.size + 1) seen tau
where
  go : Nat → Std.HashSet String → Tau → Except String Tau
    | fuel, seen, .typeName name =>
        if seen.contains name then
          .error s!"type `{name}` is defined in terms of itself"
        else
          match env.get? name, fuel with
          | some tau, fuel + 1 => go fuel (seen.insert name) tau
          | some _, 0 => .error s!"type `{name}` is defined in terms of itself"
          | none, _ => .error s!"unknown type `{name}`"
    | fuel, seen, .ptr tau => do .ok (.ptr (← go fuel seen tau))
    | fuel, seen, .array tau => do .ok (.array (← go fuel seen tau))
    | _, _, tau => .ok tau

def elabTypeName (env : Env) (tau : Tau) : Except String Tau :=
  resolveTypeName env {} tau

def elabMExpr (env : Env) (mexp : MarkedExpr) : Except String MarkedExpr := do
  match h : mexp.node with
  | .binop op lhs rhs =>
    match op with
    | .land =>
      let lhs' ← elabMExpr env lhs
      let rhs' ← elabMExpr env rhs
      .ok <| mkElabExpr (.ternary lhs' rhs' (mkElabExpr .falseLit mexp.span)) mexp.span
    | .lor =>
      let lhs' ← elabMExpr env lhs
      let rhs' ← elabMExpr env rhs
      .ok <| mkElabExpr (.ternary lhs' (mkElabExpr .trueLit mexp.span) rhs') mexp.span
    | _ =>
      let lhs' ← elabMExpr env lhs
      let rhs' ← elabMExpr env rhs
      .ok <| mkElabExpr (.binop op lhs' rhs') mexp.span
  | .unop op mexp' =>
    match op with
    -- Each operator is elaborated separately, even when they cancel, so the
    -- typechecker still sees that the operand of `!` is a bool and of `~` an int.
    | .bang =>
      let operand ← elabMExpr env mexp'
      .ok <| mkElabExpr
        (.ternary operand (mkElabExpr .falseLit mexp.span) (mkElabExpr .trueLit mexp.span))
        mexp.span
    | .bitNot =>
      let operand ← elabMExpr env mexp'
      .ok <| mkElabExpr (.binop .xor operand (mkElabExpr (.intLit (-1)) mexp.span)) mexp.span
    | .negative =>
      match mexp'.node with
      | .intLit n => .ok <| mkElabExpr (.intLit (-n)) mexp.span
      | _ =>
        let mexp'' ← elabMExpr env mexp'
        .ok <| mkElabExpr (.binop .sub (mkElabExpr (.intLit 0) mexp.span) mexp'') mexp.span

  | .ternary test thenBranch elseBranch =>
    let test' ← elabMExpr env test
    let thenBranch' ← elabMExpr env thenBranch
    let elseBranch' ← elabMExpr env elseBranch
    .ok <| mkElabExpr (.ternary test' thenBranch' elseBranch') mexp.span
  | .call fname args =>
    let args' ← args.attach.mapM fun ⟨arg, _⟩ => elabMExpr env arg
    .ok <| mkElabExpr (.call fname args') mexp.span
  | .length arrayLike =>
    let arrayLike' ← elabMExpr env arrayLike
    .ok <| mkElabExpr (.length arrayLike') mexp.span
  | .dot struct field =>
    let struct' ← elabMExpr env struct
    .ok <| mkElabExpr (.dot struct' field) mexp.span
  | .arrow structPtr field =>
    let structPtr' ← elabMExpr env structPtr
    .ok <| mkElabExpr (.arrow structPtr' field) mexp.span
  | .alloc type =>
    let type' ← elabTypeName env type
    .ok <| mkElabExpr (.alloc type') mexp.span
  | .allocArray type size =>
    let type' ← elabTypeName env type
    let size' ← elabMExpr env size
    .ok <| mkElabExpr (.allocArray type' size') mexp.span
  | .deref ptr =>
    let ptr' ← elabMExpr env ptr
    .ok <| mkElabExpr (.deref ptr') mexp.span
  | .arrAccess arr index =>
    let arr' ← elabMExpr env arr
    let index' ← elabMExpr env index
    .ok <| mkElabExpr (.arrAccess arr' index') mexp.span
  | _ => .ok mexp
termination_by sizeOf mexp
decreasing_by
  all_goals
    have h1 := MarkedExpr.sizeOf_node_lt mexp
    have h2 := congrArg sizeOf h
    simp at h2
    first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)

mutual
def elabMLValue (env : Env) : MarkedLValue → Except String MarkedLValue
  | ⟨node, span⟩ => do .ok { node := ← elabLValue env node, span }

def elabLValue (env : Env) : LValue → Except String LValue
  | .var name => .ok (.var name)
  | .deref ptr => do
      let ptr' ← elabMLValue env ptr
      .ok (.deref ptr')
  | .dot struct field => do
      let struct' ← elabMLValue env struct
      .ok (.dot struct' field)
  | .arrow structPtr field => do
      let structPtr' ← elabMLValue env structPtr
      .ok (.arrow structPtr' field)
  | .arrAccess arr index => do
      let arr' ← elabMLValue env arr
      let index' ← elabMExpr env index
      .ok (.arrAccess arr' index')
end

def assignOpToBinOp : AssignOp → Option BinOp
  | .assign => none
  | .plusEq => some .plus
  | .subEq => some .sub
  | .mulEq => some .mul
  | .divEq => some .div
  | .modEq => some .mod
  | .bitAndEq => some .bitAnd
  | .xorEq => some .xor
  | .bitOrEq => some .bitOr
  | .shlEq => some .shl
  | .shrEq => some .shr

def elabMAnno (env : Env) (a : MarkedAnno) : Except String MarkedAnno := do
  match a.node with
  | .requires precondition =>
    let precondition' ← elabMExpr env precondition
    .ok <| mkElabAnno (.requires precondition') a.span
  | .ensures postcondition =>
    let postcondition' ← elabMExpr env postcondition
    .ok <| mkElabAnno (.ensures postcondition') a.span
  | .asserts e =>
    let e' ← elabMExpr env e
    .ok <| mkElabAnno (.asserts e') a.span
  | .loopInvariant e =>
    let e' ← elabMExpr env e
    .ok <| mkElabAnno (.loopInvariant e') a.span


def elabMStm (env : Env) (tc : TempCounter) (mstm : MarkedStm) : Except String (TempCounter × MarkedStm) := do
  match h : mstm.node with
  | .assign lhs val => do
    let lhs' ← elabMLValue env lhs
    let val' ← elabMExpr env val
    .ok (tc, mkElabStm (.assign lhs' val') mstm.span)
  | .ifLit test thenBranch elseBranch =>
    let test' ← elabMExpr env test
    let (tc', thenBranch') ← elabMStm env tc thenBranch
    let (tc'', elseBranch') ← elabMStm env tc' elseBranch
    .ok (tc'', mkElabStm (.ifLit test' thenBranch' elseBranch') mstm.span)
  | .whileLit test body =>
    let test' ← elabMExpr env test
    let (tc', body') ← elabMStm env tc body
    .ok (tc', mkElabStm (.whileLit test' body') mstm.span)
  | .ret valOpt =>
    match valOpt with
    | some val =>
      let val' ← elabMExpr env val
      .ok (tc, mkElabStm (.ret (some val')) mstm.span)
    | none => .ok (tc, mkElabStm (.ret none) mstm.span)
  | .seq first rest =>
    let (tc', first') ← elabMStm env tc first
    let (tc'', rest') ← elabMStm env tc' rest
    let span := spanCoverOpt first.span rest.span
    .ok (tc'', mkElabStm (.seq first' rest') span)
  | .declare varName tau init value =>
    if env.contains varName then
      throw s!"variable `{varName}` has the same name as a type"
    let t ← elabTypeName env tau
    let init' ← init.mapM (elabMExpr env)
    let (tc', value') ← elabMStm env tc value
    .ok (tc', mkElabStm (.declare varName t init' value') mstm.span)
  | .asop lhs op value =>
    let lhs' ← elabMLValue env lhs
    match assignOpToBinOp op with
    | none =>
      let value' ← elabMExpr env value
      .ok (tc, mkElabStm (.assign lhs' value') mstm.span)
    | some _ =>
      let value' ← elabMExpr env value
      .ok (tc, mkElabStm (.asop lhs' op value') mstm.span)
  | .forLit init test update body =>
    -- `for (init; test; update) body` is `init; while (test) { body update }`,
    -- where a declaration in `init` scopes over the loop. The parts are
    -- elaborated in the order the desugared statement would be, and get the
    -- spans it would get.
    let bodySpan := spanCoverOpt body.span update.span
    let whileSpan := spanCoverOpt test.span bodySpan
    let forSpan := spanCoverOpt init.span whileSpan
    let elabLoop (tc : TempCounter) : Except String (TempCounter × MarkedStm) := do
      let test' ← elabMExpr env test
      let (tc, body') ← elabMStm env tc body
      let (tc, update') ← elabMStm env tc update
      .ok (tc, mkElabStm (.whileLit test' (mkElabStm (.seq body' update') bodySpan)) whileSpan)
    match h' : init.node with
    | .declare varName tau initVal initBody =>
      if env.contains varName then
        throw s!"variable `{varName}` has the same name as a type"
      let t ← elabTypeName env tau
      let initVal' ← initVal.mapM (elabMExpr env)
      let (tc, initBody') ← elabMStm env tc initBody
      let (tc, loop) ← elabLoop tc
      .ok (tc, mkElabStm
        (.declare varName t initVal' (mkElabStm (.seq initBody' loop) (spanCoverOpt initBody.span whileSpan)))
        forSpan)
    | _ =>
      let (tc, init') ← elabMStm env tc init
      let (tc, loop) ← elabLoop tc
      .ok (tc, mkElabStm (.seq init' loop) (spanCoverOpt init.span whileSpan))
  | .expr e => do
    let e' ← elabMExpr env e
    .ok (tc, mkElabStm (.expr e') mstm.span)
  | .assert test => do
    let test' ← elabMExpr env test
    .ok (tc, mkElabStm (.assert test') mstm.span)
  | .error e => do
    let e' ← elabMExpr env e
    .ok (tc, mkElabStm (.error e') mstm.span)
  | .incr lhs =>
    let lhs' ← elabMLValue env lhs
    let one := mkElabExpr (.intLit 1) mstm.span
    .ok (tc, mkElabStm (.asop lhs' .plusEq one) mstm.span)
  | .decr lhs =>
    let lhs' ← elabMLValue env lhs
    let one := mkElabExpr (.intLit 1) mstm.span
    .ok (tc, mkElabStm (.asop lhs' .subEq one) mstm.span)
  | .annotation a => do
    let a' ← elabMAnno env a
    .ok (tc, mkElabStm (.annotation a') mstm.span)
  | .nop =>
    .ok (tc, mstm)
termination_by sizeOf mstm
decreasing_by
  all_goals
    have h1 := MarkedStm.sizeOf_node_lt mstm
    have h2 := congrArg sizeOf h
    simp at h2
    first
      | omega
      | (have h3 := MarkedStm.sizeOf_node_lt init
         have h4 := congrArg sizeOf h'
         simp at h4
         omega)

def elabParams (params : List Param) (env : Env) : Except String (List Param) :=
  List.mapM (λ (tau, paramName) => do
    let tau' ← elabTypeName env tau
    .ok (tau', paramName))
  params

def tauEq (lhs rhs : Tau) : Bool := lhs == rhs

def fnSigEq (retType : Tau) (paramTypes : List Tau) (info : FnInfo) : Bool :=
  tauEq retType info.retType
    && paramTypes.length == info.paramTypes.length
    && (List.zip paramTypes info.paramTypes).all (fun (lhs, rhs) => tauEq lhs rhs)

def paramTypes (params : List Param) : List Tau :=
  params.map (fun (tau, _) => tau)

def registerFn
    (fenv : FnEnv) (fname : String) (retType : Tau) (params : List Param)
    (defined external : Bool) : Except String FnEnv := do
  let paramTypes := paramTypes params
  match fenv.get? fname with
  | none =>
      .ok (fenv.insert fname { retType, paramTypes, defined, external })
  | some info =>
      if not (fnSigEq retType paramTypes info) then
        if fname == "main" && !paramTypes.isEmpty then .error "`main` must not take parameters"
        else if fname == "main" then .error "`main` must return `int`"
        else .error s!"function `{fname}` is declared with different types"
      else if defined && info.external && not external then
        .error s!"function `{fname}` is declared in a library header and cannot be defined"
      else if defined && info.defined then
        .error s!"function `{fname}` is defined more than once"
      else
        .ok (fenv.insert fname { info with defined := info.defined || defined, external := info.external || external })

mutual
def collectCallsMExpr (mexpr : MarkedExpr) : Std.HashSet String :=
  match h : mexpr.node with
  | .var _ | .intLit _ | .trueLit | .falseLit | .null | .charLit _ | .stringLit _ | .result | .hastag | .alloc _ => {}
  | .binop _ lhs rhs =>
      (collectCallsMExpr lhs).fold (fun acc fname => acc.insert fname) (collectCallsMExpr rhs)
  | .unop _ operand =>
      collectCallsMExpr operand
  | .ternary test thenVal elseVal =>
      let calls := collectCallsMExpr test
      let calls := (collectCallsMExpr thenVal).fold (fun acc fname => acc.insert fname) calls
      (collectCallsMExpr elseVal).fold (fun acc fname => acc.insert fname) calls
  | .call fname args =>
      args.attach.foldl
        (fun calls ⟨arg, _⟩ => (collectCallsMExpr arg).fold (fun acc called => acc.insert called) calls)
        (({} : Std.HashSet String).insert fname)
  | .length arrayLike =>
      collectCallsMExpr arrayLike
  | .dot struct _ =>
      collectCallsMExpr struct
  | .arrow structPtr _ =>
      collectCallsMExpr structPtr
  | .allocArray _ size =>
      collectCallsMExpr size
  | .deref ptr =>
      collectCallsMExpr ptr
  | .arrAccess arr index =>
      (collectCallsMExpr arr).fold (fun acc fname => acc.insert fname) (collectCallsMExpr index)
termination_by sizeOf mexpr
decreasing_by
  all_goals
    have h1 := MarkedExpr.sizeOf_node_lt mexpr
    have h2 := congrArg sizeOf h
    simp at h2
    first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
      | (have := MarkedAnno.sizeOf_node_lt a; omega)

def collectCallsMLValue (mlv : MarkedLValue) : Std.HashSet String :=
  match h : mlv.node with
  | .var _ => {}
  | .deref ptr => collectCallsMLValue ptr
  | .dot struct _ => collectCallsMLValue struct
  | .arrow structPtr _ => collectCallsMLValue structPtr
  | .arrAccess arr index =>
      (collectCallsMLValue arr).fold (fun acc fname => acc.insert fname) (collectCallsMExpr index)
termination_by sizeOf mlv
decreasing_by
  all_goals
    have h1 := MarkedLValue.sizeOf_node_lt mlv
    have h2 := congrArg sizeOf h
    simp at h2
    first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
      | (have := MarkedAnno.sizeOf_node_lt a; omega)

def collectCallsMAnno (manno : MarkedAnno) : Std.HashSet String :=
  match h : manno.node with
  | .requires e | .ensures e | .asserts e | .loopInvariant e => collectCallsMExpr e
termination_by sizeOf manno
decreasing_by
  all_goals
    have h1 := MarkedAnno.sizeOf_node_lt manno
    have h2 := congrArg sizeOf h
    simp at h2
    first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
      | (have := MarkedAnno.sizeOf_node_lt a; omega)

def collectCallsMStm (mstm : MarkedStm) : Std.HashSet String :=
  match h : mstm.node with
  | .assert val | .error val | .expr val =>
      collectCallsMExpr val
  | .assign lhs val | .asop lhs _ val =>
      (collectCallsMLValue lhs).fold (fun acc fname => acc.insert fname) (collectCallsMExpr val)
  | .ifLit test thenBranch elseBranch =>
      let calls := collectCallsMExpr test
      let calls := (collectCallsMStm thenBranch).fold (fun acc fname => acc.insert fname) calls
      (collectCallsMStm elseBranch).fold (fun acc fname => acc.insert fname) calls
  | .whileLit test body =>
      (collectCallsMStm body).fold (fun acc fname => acc.insert fname) (collectCallsMExpr test)
  | .ret (some val) =>
      collectCallsMExpr val
  | .ret none | .nop =>
      {}
  | .incr lhs | .decr lhs =>
      collectCallsMLValue lhs
  | .seq first rest =>
      (collectCallsMStm first).fold (fun acc fname => acc.insert fname) (collectCallsMStm rest)
  | .declare _ _ init value =>
      let calls := match init with | some e => collectCallsMExpr e | none => {}
      (collectCallsMStm value).fold (fun acc fname => acc.insert fname) calls
  | .forLit init test update body =>
      let calls := collectCallsMStm init
      let calls := (collectCallsMExpr test).fold (fun acc fname => acc.insert fname) calls
      let calls := (collectCallsMStm update).fold (fun acc fname => acc.insert fname) calls
      (collectCallsMStm body).fold (fun acc fname => acc.insert fname) calls
  | .annotation a =>
      collectCallsMAnno a
termination_by sizeOf mstm
decreasing_by
  all_goals
    have h1 := MarkedStm.sizeOf_node_lt mstm
    have h2 := congrArg sizeOf h
    simp at h2
    first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
      | (have := MarkedAnno.sizeOf_node_lt a; omega)
end

def collectCallsGDecl : GDecl → Std.HashSet String
  | .fdecl _ _ _ annotations =>
      annotations.foldl (fun calls anno => (collectCallsMAnno anno).fold (fun acc fname => acc.insert fname) calls) {}
  | .fdefn _ _ _ body annotations =>
      let calls := body.foldl (fun calls stm => (collectCallsMStm stm).fold (fun acc fname => acc.insert fname) calls) {}
      annotations.foldl (fun calls anno => (collectCallsMAnno anno).fold (fun acc fname => acc.insert fname) calls) calls
  | .typedef .. => {}
  | .sdecl .. | .sdefn .. => {}

def checkReferencedFnsDefined (fenv : FnEnv) (referenced : Std.HashSet String) : Except String Unit :=
  referenced.fold
    (fun result fname => do
      let _ ← result
      match fenv.get? fname with
      | none => .ok ()
      | some info =>
          if info.defined || info.external then
            .ok ()
          else
            .error s!"function `{fname}` is used but never defined")
    (.ok ())

def checkFnNameNotTypedef (fname : String) (env : Env) : Except String Unit := do
  if env.contains fname then
    .error s!"function `{fname}` has the same name as a type"
  else
    .ok ()

def checkTypedefNameNotFunction (alias : String) (fenv : FnEnv) : Except String Unit := do
  if fenv.contains alias then
    .error s!"type `{alias}` has the same name as a function"
  else
    .ok ()

def checkFnParamNamesNotTypedef (params : List Param) (env : Env) : Except String Unit := do
  params.forM (λ (_, paramName) =>
    if env.contains paramName then
      .error s!"parameter `{paramName}` has the same name as a type"
    else
      .ok ())

def checkParamNamesUnique (params : List Param) : Except String Unit := do
  let _ ← List.foldlM
    (λ (seenParams : Std.HashSet String) (_, param) =>
      if seenParams.contains param then
        .error s!"parameter `{param}` is declared more than once"
      else
        .ok (seenParams.insert param))
    {}
    params
  .ok ()

def checkParamTypesNotVoid (params : List Param) : Except String Unit := do
  params.forM (λ (tau, _) =>
    if tauEq tau .void then
      .error "parameters cannot have type `void`"
    else
      .ok ())

def elabFields (fields : List Field) (env : Env) : Except String (List Field) :=
  List.mapM (λ (tau, fieldName) => do
    let tau' ← elabTypeName env tau
    .ok (tau', fieldName))
  fields

def checkFieldNamesUnique (fields : List Field) : Except String Unit := do
  let _ ← List.foldlM
    (λ (seenFields : Std.HashSet String) (_, field) =>
      if seenFields.contains field then
        .error s!"field `{field}` is declared more than once"
      else
        .ok (seenFields.insert field))
    {}
    fields
  .ok ()

def checkFieldTypesNotVoid (fields : List Field) : Except String Unit := do
  fields.forM (λ (tau, _) =>
    if tauEq tau .void then
      .error "struct fields cannot have type `void`"
    else
      .ok ())

def elabMStms (env : Env) (tc : TempCounter) (stms : List MarkedStm) :
    Except String (TempCounter × List MarkedStm) := do
  let (tc', stmsRev) ← stms.foldlM
    (fun (tcAcc, acc) stm => do
      let (tcNext, stm') ← elabMStm env tcAcc stm
      .ok (tcNext, stm' :: acc))
    (tc, [])
  .ok (tc', stmsRev.reverse)

def elabMAnnos (env : Env) (annos : List MarkedAnno) :
    Except String (List MarkedAnno) :=
  annos.mapM (elabMAnno env)

def elabGDecl (gdecl : GDecl) (env : Env) : Except String (GDecl × Env) := do
  match gdecl with
  | .fdefn retType fname params body annotations =>
    let _ ← checkFnNameNotTypedef fname env
    let _ ← checkFnParamNamesNotTypedef params env
    let _ ← checkParamNamesUnique params
    let _ ← checkParamTypesNotVoid params
    let retType' ← elabTypeName env retType
    let params' ← elabParams params env
    let (_, body') ← elabMStms env 0 body
    let annotations' ← elabMAnnos env annotations
    .ok
      ( .fdefn retType' fname params' body' annotations'
      , env
      )
  | .fdecl retType fname params annotations =>
    let _ ← checkFnNameNotTypedef fname env
    let _ ← checkFnParamNamesNotTypedef params env
    let _ ← checkParamNamesUnique params
    let _ ← checkParamTypesNotVoid params
    let retType' ← elabTypeName env retType
    let params' ← elabParams params env
    let annotations' ← elabMAnnos env annotations
    .ok
      ( .fdecl retType' fname params' annotations'
      , env
      )

  | .typedef tau alias =>
    let t ← elabTypeName env tau
    let _ ← if env.contains alias then
      .error s!"type `{alias}` is defined more than once"
    if tauEq t .void then
      .error s!"type `{alias}` cannot be an alias for `void`"
    else
      .ok (.typedef t alias, env.insert alias t)
  | .sdecl name =>
    .ok (.sdecl name, env)
  | .sdefn name fields =>
    let _ ← checkFieldNamesUnique fields
    let _ ← checkFieldTypesNotVoid fields
    let fields' ← elabFields fields env
    .ok (.sdefn name fields', env)

def checkCallsDeclared (fenv : FnEnv) (calledFns : Std.HashSet String) : Except String Unit :=
  calledFns.fold
    (fun result fname => do
      let _ ← result
      if fenv.contains fname then
        .ok ()
      else
        let hint := match C0VC.Lib.declaring? fname with
          | some lib => s!" (it is in <{lib.name}>; add `#use <{lib.name}>`)"
          | none => ""
        .error s!"function `{fname}` is used before it is declared{hint}")
    (.ok ())

private def registerHeaderGDecl (fenv : FnEnv) : GDecl → Except String FnEnv
  | .fdecl retType fname params _ =>
      if fname == "main" then
        .error "library headers cannot declare `main`"
      else
        registerFn fenv fname retType params false true
  | .fdefn .. =>
      .error "library headers cannot define functions"
  | .typedef .. => .ok fenv
  | .sdecl .. | .sdefn .. => .ok fenv

private def registerSourceGDecl (fenv : FnEnv) : GDecl → Except String FnEnv
  | .fdecl retType fname params _ =>
      registerFn fenv fname retType params false false
  | .fdefn retType fname params _ _ =>
      registerFn fenv fname retType params true false
  | .typedef .. => .ok fenv
  | .sdecl .. | .sdefn .. => .ok fenv

private def keepHeaderGDecl : GDecl → Bool
  | .fdecl .. => true
  | .fdefn .. => true
  | .sdecl .. | .sdefn .. => true
  | .typedef .. => false

private def keepSourceGDecl : GDecl → Bool
  | .fdefn .. => true
  | .fdecl .. => true
  | .sdecl .. | .sdefn .. => true
  | _ => false

private def seedMainFn (fenv : FnEnv) : Except String FnEnv :=
  match fenv.get? "main" with
  | some _ => .ok fenv
  | none => registerFn fenv "main" .int [] false false

private def elabHeader (program : Ast.Program) : Except String (Ast.Program × Env × FnEnv) :=
  match program.foldlM
    (λ (progAcc, envAcc, fenvAcc) gdecl => do
      match gdecl with
      | .typedef _ alias => checkTypedefNameNotFunction alias fenvAcc
      | _ => .ok ()
      let (elabbedGDecl, envAcc') ← elabGDecl gdecl envAcc
      let fenvAcc' ← registerHeaderGDecl fenvAcc elabbedGDecl
      .ok
        ( if keepHeaderGDecl elabbedGDecl then elabbedGDecl :: progAcc else progAcc
        , envAcc'
        , fenvAcc' ))
    ([], {}, {})
    with
  | .ok (elabbedHeader, env, fenv) => .ok (List.reverse elabbedHeader, env, fenv)
  | .error err => .error err

private def elabSourceWithHeaderEnv
    (initEnv : Env) (initFnEnv : FnEnv) (program : Ast.Program) : Except String Ast.Program :=
  match program.foldlM
    (λ (progAcc, envAcc, fenvAcc, referencedAcc) gdecl => do
      match gdecl with
      | .typedef _ alias => checkTypedefNameNotFunction alias fenvAcc
      | _ => .ok ()
      let (elabbedGDecl, envAcc') ← elabGDecl gdecl envAcc
      let fenvAcc' ← registerSourceGDecl fenvAcc elabbedGDecl
      let calledFns := collectCallsGDecl elabbedGDecl
      let _ ← checkCallsDeclared fenvAcc' calledFns
      let referencedAcc' :=
        calledFns.fold (λ (acc : Std.HashSet String) fname => acc.insert fname) referencedAcc
      .ok
        ( if keepSourceGDecl elabbedGDecl then elabbedGDecl :: progAcc else progAcc
        , envAcc'
        , fenvAcc'
        , referencedAcc' ))
    ([], initEnv, initFnEnv, {})
    with
  | .ok (elabbedSource, _, fenv, referenced) => do
      let _ ← checkReferencedFnsDefined fenv referenced
      .ok (List.reverse elabbedSource)
  | .error err => .error err

def run (header : Ast.Program) (source : Ast.Program) :
    Except String C0VC.ElabbedAst.Program := do
  let (elabbedHeader, headerEnv, headerFnEnv) ← elabHeader header
  let sourceFnEnv ← seedMainFn headerFnEnv
  let elabbedSourceParsed ← elabSourceWithHeaderEnv headerEnv sourceFnEnv source
  C0VC.ElabbedAst.Trans.run (elabbedHeader ++ elabbedSourceParsed)

end C0VC.Elab
