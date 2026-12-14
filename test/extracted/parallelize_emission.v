(** Emit unaccepted test prototypes from the actual normalized AST rewrite. *)
From Stdlib Require Extraction.
From Kcert.Extract Require Import Extraction.
From Kcert.Tests Require Import ParallelizeRegression.
Extraction Language OCaml.
Extraction "outputs/relu-parallel-agent/formal-regression/parallelize_probe.ml"
  parallel_integer_emission parallel_floating_emission.
