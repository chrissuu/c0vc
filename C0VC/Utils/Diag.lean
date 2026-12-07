import C0VC.Utils.SrcSpan

/-!
Utils.Diag

Every diagnostic c0vc prints has one of these forms:

    FILE:LINE:COL: error: MESSAGE
    FILE: error: MESSAGE          (no position known)
    c0vc: error: MESSAGE          (command-line problems)

Messages start in lowercase, have no trailing period, and quote source names
and types in backticks.
-/

namespace C0VC.Utils.Diag

open C0VC.Utils.SrcSpan

def errorAt (file : String) (line col : Nat) (msg : String) : String :=
  s!"{file}:{line}:{col}: error: {msg}"

def errorAtSpan (span : SrcSpan) (msg : String) : String :=
  errorAt span.fileName span.startLoc.line span.startLoc.col msg

/-- Whether `msg` is already a complete diagnostic. -/
def isDiagnostic (msg : String) : Bool :=
  (msg.splitOn ": error: ").length > 1

/-- Attach a position to a message, unless it already has one. -/
def locate (span? : Option SrcSpan) (msg : String) : String :=
  match span? with
  | some span => if isDiagnostic msg then msg else errorAtSpan span msg
  | none => msg

/-- Make `msg` a diagnostic about `file`, unless it already is one. -/
def inFile (file msg : String) : String :=
  if isDiagnostic msg then msg else s!"{file}: error: {msg}"

/-- A command-line diagnostic. -/
def cli (msg : String) : String :=
  s!"c0vc: error: {msg}"

end C0VC.Utils.Diag
