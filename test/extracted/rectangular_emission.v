(** Emit the actual normalized two-loop rewrite fixtures. *)
From Stdlib Require Extraction.
From Stdlib Require Import ZArith.ZArith.
Open Scope Z_scope.
From Kcert.Extract Require Import Extraction.
From Kcert.Tests Require Import RectangularRewriteRegression.
From Kcert.Forms.loop_rectangular Require Import Rewrite.
From Kcert.Emit Require Import NormalizedPrinter.
Definition rectangular_test_emission floating := match rectangular_rewrite_source (rewrite_test_request 3%nat 2 2) (rewrite_test_module floating) with
  | Some next=>print_normalized_module_checked next | None=>None end.
Definition rectangular_integer_emission := rectangular_test_emission false.
Definition rectangular_fp32_emission := rectangular_test_emission true.
Extraction Language OCaml.
Extraction "outputs/nested-mapping/formal-regression/rectangular_probe.ml"
  rectangular_integer_emission rectangular_fp32_emission.
