# C0/C1 Language Reference (Abridged)

This document notes the main quirks of the C0 language. Some parts are quoted explicitly from the original C0/C1 reference. We will also note the intentional design branches from the original C0/C1 languages here.

1.  "Structures are allocated in memory. Unlike the elements of other types, structures cannot be assigned to variables or passed as function arguments because they can have arbitrary size. Instead, we pass pointers to structs or arrays of structs."

2.  "The body of a function may not assign to any variable that occurs in an @ensures clause. This means that the function contract can be correctly interpreted without knowing the body of the function." (C0 reference, section 13.1.) The typechecker enforces this, including for `@ensures` clauses on prototypes.

3.  `\length` may only appear in contracts, as in C0.

4.  "In annotations, the @ character is treated as whitespace." (C0 reference, section 14.) Multi-line annotations can start continuation lines with `@`.

5.  Strings are immutable values: they can be stored in variables, fields and arrays, passed and returned, but not compared with `==`; use `string_equal` or `string_compare` from `<string>`. The default value of a string field or array element is `""`. Characters can be compared with `==`, `!=`, `<`, `<=`, `>` and `>=` (by ASCII code), but not used in arithmetic; use `char_ord` and `char_chr`.

6.  `#use <lib>` and `#use "file.c0"` directives must come before all declarations. A file is included at most once, however often it is used. c0vc provides `<string>` and `<conio>`.

7.  The library functions check their own preconditions at run time, with or without `-d`: for example, `string_charat` with an index out of bounds aborts with `error: string_charat: index out of bounds`.
