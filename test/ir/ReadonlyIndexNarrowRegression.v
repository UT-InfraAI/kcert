(** The checked consumer admits only exact nonwrapping source-derived work. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import memory.BoundedIndexArithmetic memory.BoundedIndexNarrowing readonly.ReadonlyIndexNarrowing.
Import ListNotations.
Open Scope Z_scope.

Definition narrow_test_facts : admission_facts :=
  [(0%nat,AdmissionIndex 0 261121);(1%nat,AdmissionIndex 511 512)].
Definition narrow_test_source := RegionDo
  (ScalarInstruction 2 (unsigned_index_binary_operation DivU) [0%nat;1%nat]) (RegionEnd YieldExit [2%nat]).
Definition narrow_test_candidate := fold_right RegionDo (RegionEnd YieldExit [2%nat])
  (narrow_index_binary_prefix W32 DivU 2 0 1 10).
Example exact_quotient_prefix_certifies :
  match certify_readonly_index_narrow Index64 10 10 narrow_test_facts W32 narrow_test_source narrow_test_candidate with
  | Some checked=>readonly_narrow_extra _ _ _ _ _ _ checked=3%nat | None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example mismatched_fresh_ids_refuse :
  certify_readonly_index_narrow Index64 10 10 narrow_test_facts W32 narrow_test_source
    (fold_right RegionDo (RegionEnd YieldExit [2%nat]) (narrow_index_binary_prefix W32 DivU 2 0 1 11))=None.
Proof. vm_compute;reflexivity. Qed.
Example mismatched_opcode_refuses :
  certify_readonly_index_narrow Index64 10 10 narrow_test_facts W32 narrow_test_source
    (fold_right RegionDo (RegionEnd YieldExit [2%nat]) (narrow_index_binary_prefix W32 RemU 2 0 1 10))=None.
Proof. vm_compute;reflexivity. Qed.
(** A candidate may leave an eligible instruction unchanged (the [wide_sums] request keeps
    additions wide); the narrowed instructions it does contain must still be exact. *)
Definition narrow_partial_source := RegionDo
  (ScalarInstruction 2 (unsigned_index_binary_operation DivU) [0%nat;1%nat])
  (RegionDo (ScalarInstruction 3 (unsigned_index_binary_operation Add) [2%nat;1%nat]) (RegionEnd YieldExit [3%nat])).
Definition narrow_partial_tail :=
  RegionDo (ScalarInstruction 3 (unsigned_index_binary_operation Add) [2%nat;1%nat]) (RegionEnd YieldExit [3%nat]).
Example partial_narrowing_retains_unchanged_addition :
  match certify_readonly_index_narrow Index64 10 10 narrow_test_facts W32 narrow_partial_source
    (fold_right RegionDo narrow_partial_tail (narrow_index_binary_prefix W32 DivU 2 0 1 10)) with
  | Some checked=>readonly_narrow_extra _ _ _ _ _ _ checked=3%nat | None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example partial_narrowing_still_checks_exact_prefixes :
  certify_readonly_index_narrow Index64 10 10 narrow_test_facts W32 narrow_partial_source
    (fold_right RegionDo narrow_partial_tail (narrow_index_binary_prefix W32 DivU 2 0 1 11))=None.
Proof. vm_compute;reflexivity. Qed.
Example narrow_width_overflow_refuses :
  derive_index_binary_narrow Index64
    [(0%nat,AdmissionIndex 4294967295 4294967296);(1%nat,AdmissionIndex 1 2)] W32 Add 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example unknown_source_bounds_refuse :
  derive_index_binary_narrow Index64 [(0%nat,AdmissionScalar Index);(1%nat,AdmissionIndex 1 2)] W32 Add 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example zero_source_divisor_refuses :
  derive_index_binary_narrow Index64 [(0%nat,AdmissionIndex 0 8);(1%nat,AdmissionIndex 0 1)] W32 DivU 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_source_operand_type_refuses :
  derive_index_binary_narrow Index64 [(0%nat,AdmissionIntegerRange W32 0 8);(1%nat,AdmissionIndex 1 2)] W32 DivU 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example unsigned_index32_limit_refuses :
  derive_index_binary_narrow Index32 [(0%nat,AdmissionIndex 2147483647 2147483648);(1%nat,AdmissionIndex 1 2)] W32 Add 0 1=None.
Proof. vm_compute;reflexivity. Qed.
