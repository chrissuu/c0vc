/-!
The C0 standard libraries that `#use <name>` provides. Each is a header of
function prototypes, with contracts, implemented in C in `rt/c0vc.c`.
-/

namespace C0VC.Lib

/-- What a library function may do, for the verifier. -/
inductive Effect where
  /-- A mathematical function of its arguments. -/
  | pure
  /-- A function of its arguments and of memory, which it does not write. -/
  | readsMemory
  /-- Allocates memory and may return different results for the same arguments. -/
  | allocates
  /-- Input or output: leaves C0 memory unchanged, but may return different results. -/
  | io
deriving BEq, Inhabited, Repr

structure Library where
  name : String
  header : String
  effects : List (String × Effect)

def string : Library where
  name := "string"
  header := include_str "Lib" / "string.h0"
  effects :=
    [ ("string_length", .pure), ("string_charat", .pure), ("string_join", .pure)
    , ("string_sub", .pure), ("string_equal", .pure), ("string_compare", .pure)
    , ("string_fromint", .pure), ("string_frombool", .pure), ("string_fromchar", .pure)
    , ("string_tolower", .pure), ("string_terminated", .readsMemory)
    , ("string_to_chararray", .allocates), ("string_from_chararray", .readsMemory)
    , ("char_ord", .pure), ("char_chr", .pure) ]

def conio : Library where
  name := "conio"
  header := include_str "Lib" / "conio.h0"
  effects :=
    [ ("print", .io), ("println", .io), ("printint", .io), ("printbool", .io)
    , ("printchar", .io), ("flush", .io), ("eof", .io), ("readline", .io) ]

def all : List Library := [string, conio]

def find? (name : String) : Option Library :=
  all.find? (·.name == name)

/-- The library that declares a function. -/
def declaring? (fname : String) : Option Library :=
  all.find? fun lib => (lib.effects.lookup fname).isSome

end C0VC.Lib
