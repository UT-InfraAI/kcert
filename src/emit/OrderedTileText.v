(** * Non-synchronizing text helpers for ordered tiled GEMM and epilogues. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition gt_dec (n:nat) := normalized_decimal (tc_fast_z n).
Definition gt_line text : gt_text := ["      " ++ text ++ normalized_newline].
Definition gt_name text := "%kgt_" ++ text.
Definition gt_c_type (plan:gt_print_plan) := "memref<" ++ normalized_decimal (gtp_c_extent plan) ++ "xf32>".
Definition gt_vc (plan:gt_print_plan) := normalized_ssa (gtp_c plan).
