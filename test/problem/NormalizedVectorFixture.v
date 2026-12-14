(** Exact printer text for transport integration. This is no pass admission. *)
From Kcert.Tests Require Import NormalizedVectorRegression.
Set Printing Width 1000000.
Set Printing Depth 1000000.
Redirect "outputs/vectorize-pass/native/floating-printer.txt" Eval vm_compute in vector_test_floating_emission.
Redirect "outputs/vectorize-pass/native/integer-printer.txt" Eval vm_compute in vector_test_integer_emission.
