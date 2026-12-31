(** Regression for PR 2 generic proved loop passes:
    - [loop.specialize_aligned] (modes 0..5, true/false branches, scalar/float select, enclosing For/If paths)
    - [loop.interchange] (carried GEMM, nested enclosing loop with [na_bases], If inside body, Cast alias refusal)
    - [loop.hoist_invariant] (separated readonly load, pure hoist, k > 0, carried loop, SSA/Cast alias refusals)
    - [loop.unroll_and_jam] (aligned/general, carried & void inner loops, M = 0 / M = 1, pre with load, refusals)
    Verifies decidable certification via [vm_compute] (both accepted cases and
    fail-closed refusals), catalog identity agreement, and axiom-free assumptions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes FloatingCompute FloatingOps StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.LaunchAdmission base.ContractArguments
  reindex.InterchangeNest reindex.NestedInterchangeFootprint.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_specialize_aligned Require Import Rewrite Checked Extension.
From Kcert.Forms.loop_interchange Require Import Checked Extension.
From Kcert.Forms.loop_hoist_invariant Require Import Checked Extension.
From Kcert.Forms.loop_unroll_and_jam Require Import Rewrite Checked Extension.
From Kcert.Core Require Import PassRecord StrictPassCatalog.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Catalog registration and identity agreement. *)
Example strict_catalog_identities_ok : exact_identities_agree kdsl_strict_passes.
Proof. exact kdsl_strict_identities. Qed.

(** ** 2. [loop.specialize_aligned]: modes 0..5 positive (true & false), FloatSelect, enclosing paths, and refusals. *)
Definition spec_facts : admission_facts :=
  [(0%nat, AdmissionIndex 0 1);
   (1%nat, AdmissionIndex 1 2);
   (2%nat, AdmissionIndex 4 5);
   (3%nat, AdmissionIndex 0 1);
   (4%nat, AdmissionIndex 2 3);
   (5%nat, AdmissionIntegerConstant W1 1);
   (6%nat, AdmissionIntegerConstant W1 0);
   (7%nat, AdmissionIndex 10 11);
   (8%nat, AdmissionIndex 20 21);
   (9%nat, AdmissionFloating Binary32);
   (10%nat, AdmissionFloating Binary32)].

Definition spec_empty_src : structured_region :=
  RegionDo (ForInstruction 2%nat 2%nat 1%nat 20%nat [] [] [] [] (RegionEnd YieldExit []))
    (RegionEnd ReturnExit []).
Definition spec_empty_cand : structured_region := RegionEnd ReturnExit [].
Definition spec_nonempty_src : structured_region :=
  RegionDo (ForInstruction 0%nat 2%nat 1%nat 20%nat [] [] [] [] (RegionEnd YieldExit []))
    (RegionEnd ReturnExit []).

Example specialize_accepts_empty_loop :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    SpecializeDropEmptyLoop ReturnExit spec_facts [] [0%nat] spec_empty_src spec_empty_cand with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

Example specialize_refuses_nonempty_loop :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    SpecializeDropEmptyLoop ReturnExit spec_facts [] [0%nat] spec_nonempty_src spec_empty_cand with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

Definition spec_unit_body : structured_region :=
  RegionDo (ScalarInstruction 21%nat (index_arithmetic_operation IndexSum) [20%nat; 1%nat])
    (RegionEnd YieldExit []).
Definition spec_unit_src : structured_region :=
  RegionDo (ForInstruction 0%nat 1%nat 1%nat 20%nat [] [] [] [] spec_unit_body)
    (RegionEnd ReturnExit []).
Definition spec_unit_cand : structured_region :=
  RegionDo (ScalarInstruction 21%nat (index_arithmetic_operation IndexSum) [0%nat; 1%nat])
    (RegionEnd ReturnExit []).

Example specialize_accepts_unit_loop :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    SpecializeFoldUnitLoop ReturnExit spec_facts [] [0%nat] spec_unit_src spec_unit_cand with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

Example specialize_refuses_two_trip_unit_fold :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    SpecializeFoldUnitLoop ReturnExit spec_facts [] [0%nat]
    (RegionDo (ForInstruction 0%nat 4%nat 1%nat 20%nat [] [] [] [] spec_unit_body) (RegionEnd ReturnExit []))
    spec_unit_cand with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(* Mode 2: SpecializeIf true & false branches, plus enclosing For and If descent *)
Definition spec_if_yes : structured_region :=
  RegionDo (ScalarInstruction 25%nat (index_arithmetic_operation IndexSum) [7%nat; 1%nat])
    (RegionEnd YieldExit []).
Definition spec_if_no : structured_region :=
  RegionDo (ScalarInstruction 26%nat (index_arithmetic_operation IndexSum) [8%nat; 1%nat])
    (RegionEnd YieldExit []).
Definition spec_if_src (cond : nat) : structured_region :=
  RegionDo (IfInstruction cond [] [] spec_if_yes spec_if_no) (RegionEnd ReturnExit []).
Definition spec_if_cand_yes : structured_region :=
  RegionDo (ScalarInstruction 25%nat (index_arithmetic_operation IndexSum) [7%nat; 1%nat])
    (RegionEnd ReturnExit []).
Definition spec_if_cand_no : structured_region :=
  RegionDo (ScalarInstruction 26%nat (index_arithmetic_operation IndexSum) [8%nat; 1%nat])
    (RegionEnd ReturnExit []).

Example specialize_accepts_if_true_and_false :
  [match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeIf true) ReturnExit spec_facts [] [0%nat] (spec_if_src 5%nat) spec_if_cand_yes with
   | Some _ => true | None => false end;
   match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeIf false) ReturnExit spec_facts [] [0%nat] (spec_if_src 6%nat) spec_if_cand_no with
   | Some _ => true | None => false end] = [true; true].
Proof. vm_compute; reflexivity. Qed.

Example specialize_refuses_if_wrong_branch :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    (SpecializeIf false) ReturnExit spec_facts [] [0%nat] (spec_if_src 5%nat) spec_if_cand_no with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(* Enclosing For and If path descent *)
Definition spec_nested_for_src : structured_region :=
  RegionDo (ForInstruction 0%nat 2%nat 1%nat 40%nat [] [] [] []
    (RegionDo (IfInstruction 5%nat [] []
      (RegionDo (ForInstruction 2%nat 2%nat 1%nat 41%nat [] [] [] [] (RegionEnd YieldExit []))
        (RegionEnd YieldExit []))
      (RegionEnd YieldExit []))
    (RegionEnd YieldExit [])))
  (RegionEnd ReturnExit []).
Definition spec_nested_for_cand : structured_region :=
  RegionDo (ForInstruction 0%nat 2%nat 1%nat 40%nat [] [] [] []
    (RegionDo (IfInstruction 5%nat [] []
      (RegionEnd YieldExit [])
      (RegionEnd YieldExit []))
    (RegionEnd YieldExit [])))
  (RegionEnd ReturnExit []).

Example specialize_accepts_enclosing_for_and_if_path :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    SpecializeDropEmptyLoop ReturnExit spec_facts [] [0%nat; 0%nat; 0%nat; 0%nat]
    spec_nested_for_src spec_nested_for_cand with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

(* Mode 3: FoldCompare true & false *)
Definition spec_cmp_op : scalar_operation :=
  {| scalar_instruction := Compare ULt;
     scalar_operands := [Index; Index];
     scalar_result := Integer W1;
     scalar_properties := [] |}.
Definition spec_cmp_src (a b : nat) : structured_region :=
  RegionDo (ScalarInstruction 30%nat spec_cmp_op [a; b]) (RegionEnd ReturnExit []).

Example specialize_accepts_fold_compare_true_and_false :
  [match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldCompare true) ReturnExit spec_facts [] [0%nat] (spec_cmp_src 7%nat 8%nat)
     (RegionDo (ScalarInstruction 30%nat (fold_compare_const_op true) []) (RegionEnd ReturnExit [])) with
   | Some _ => true | None => false end;
   match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldCompare false) ReturnExit spec_facts [] [0%nat] (spec_cmp_src 8%nat 7%nat)
     (RegionDo (ScalarInstruction 30%nat (fold_compare_const_op false) []) (RegionEnd ReturnExit [])) with
   | Some _ => true | None => false end] = [true; true].
Proof. vm_compute; reflexivity. Qed.

Example specialize_refuses_wrong_fold_compare :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    (SpecializeFoldCompare false) ReturnExit spec_facts [] [0%nat] (spec_cmp_src 7%nat 8%nat)
    (RegionDo (ScalarInstruction 30%nat (fold_compare_const_op false) []) (RegionEnd ReturnExit [])) with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(* Mode 4: FoldSelect scalar & FloatSelect, true & false *)
Definition spec_sel_op : scalar_operation :=
  {| scalar_instruction := Select;
     scalar_operands := [Integer W1; Index; Index];
     scalar_result := Index;
     scalar_properties := [] |}.
Definition spec_scalar_sel_src (cond : nat) : structured_region :=
  RegionDo (ScalarInstruction 31%nat spec_sel_op [cond; 7%nat; 8%nat])
  (RegionDo (ScalarInstruction 32%nat (index_arithmetic_operation IndexSum) [31%nat; 1%nat])
  (RegionEnd ReturnExit [])).
Definition spec_float_sel_src (cond : nat) : structured_region :=
  RegionDo (FloatingInstruction 31%nat (FloatSelect Binary32) [cond; 9%nat; 10%nat])
  (RegionDo (FloatingInstruction 32%nat (FloatFMA Binary32 NearestEven) [31%nat; 9%nat; 10%nat])
  (RegionEnd ReturnExit [])).

Example specialize_accepts_fold_select_scalar_and_float :
  [match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldSelect true) ReturnExit spec_facts [] [0%nat] (spec_scalar_sel_src 5%nat)
     (RegionDo (ScalarInstruction 32%nat (index_arithmetic_operation IndexSum) [7%nat; 1%nat]) (RegionEnd ReturnExit [])) with
   | Some _ => true | None => false end;
   match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldSelect false) ReturnExit spec_facts [] [0%nat] (spec_scalar_sel_src 6%nat)
     (RegionDo (ScalarInstruction 32%nat (index_arithmetic_operation IndexSum) [8%nat; 1%nat]) (RegionEnd ReturnExit [])) with
   | Some _ => true | None => false end;
   match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldSelect true) ReturnExit spec_facts [] [0%nat] (spec_float_sel_src 5%nat)
     (RegionDo (FloatingInstruction 32%nat (FloatFMA Binary32 NearestEven) [9%nat; 9%nat; 10%nat]) (RegionEnd ReturnExit [])) with
   | Some _ => true | None => false end;
   match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldSelect false) ReturnExit spec_facts [] [0%nat] (spec_float_sel_src 6%nat)
     (RegionDo (FloatingInstruction 32%nat (FloatFMA Binary32 NearestEven) [10%nat; 9%nat; 10%nat]) (RegionEnd ReturnExit [])) with
   | Some _ => true | None => false end] = [true; true; true; true].
Proof. vm_compute; reflexivity. Qed.

(* Mode 5: FoldCompareSelect scalar & FloatSelect, true & false *)
Definition spec_cmp_sel_src (a b : nat) : structured_region :=
  RegionDo (ScalarInstruction 30%nat spec_cmp_op [a; b])
  (RegionDo (ScalarInstruction 31%nat spec_sel_op [30%nat; 7%nat; 8%nat])
  (RegionDo (ScalarInstruction 32%nat (index_arithmetic_operation IndexSum) [31%nat; 1%nat])
  (RegionEnd ReturnExit []))).
Definition spec_cmp_fsel_src (a b : nat) : structured_region :=
  RegionDo (ScalarInstruction 30%nat spec_cmp_op [a; b])
  (RegionDo (FloatingInstruction 31%nat (FloatSelect Binary32) [30%nat; 9%nat; 10%nat])
  (RegionDo (FloatingInstruction 32%nat (FloatFMA Binary32 NearestEven) [31%nat; 9%nat; 10%nat])
  (RegionEnd ReturnExit []))).

Example specialize_accepts_fold_compare_select_scalar_and_float :
  [match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldCompareSelect true) ReturnExit spec_facts [] [0%nat] (spec_cmp_sel_src 7%nat 8%nat)
     (RegionDo (ScalarInstruction 30%nat (fold_compare_const_op true) [])
      (RegionDo (ScalarInstruction 32%nat (index_arithmetic_operation IndexSum) [7%nat; 1%nat]) (RegionEnd ReturnExit []))) with
   | Some _ => true | None => false end;
   match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldCompareSelect false) ReturnExit spec_facts [] [0%nat] (spec_cmp_sel_src 8%nat 7%nat)
     (RegionDo (ScalarInstruction 30%nat (fold_compare_const_op false) [])
      (RegionDo (ScalarInstruction 32%nat (index_arithmetic_operation IndexSum) [8%nat; 1%nat]) (RegionEnd ReturnExit []))) with
   | Some _ => true | None => false end;
   match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
     (SpecializeFoldCompareSelect false) ReturnExit spec_facts [] [0%nat] (spec_cmp_fsel_src 8%nat 7%nat)
     (RegionDo (ScalarInstruction 30%nat (fold_compare_const_op false) [])
      (RegionDo (FloatingInstruction 32%nat (FloatFMA Binary32 NearestEven) [10%nat; 9%nat; 10%nat]) (RegionEnd ReturnExit []))) with
   | Some _ => true | None => false end] = [true; true; true].
Proof. vm_compute; reflexivity. Qed.

Example specialize_refuses_wrong_fold_compare_select :
  match certify_specialize_path Index64 (fun _ => True) (serial_tile_primitive_checker Index64)
    (SpecializeFoldCompareSelect false) ReturnExit spec_facts [] [0%nat] (spec_cmp_sel_src 7%nat 8%nat)
    (RegionDo (ScalarInstruction 30%nat (fold_compare_const_op false) [])
     (RegionDo (ScalarInstruction 32%nat (index_arithmetic_operation IndexSum) [8%nat; 1%nat])
     (RegionEnd ReturnExit []))) with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(** ** 3. [loop.interchange]: carried GEMM, enclosing batch loop with [na_bases], If inside body, and refusals. *)
Definition gemm_params : list (nat * runtime_type) :=
  [(0%nat, FloatingMemrefType Binary32 (rank_one_constraints Store32 16));
   (1%nat, FloatingMemrefType Binary32 (rank_one_constraints Store32 16));
   (2%nat, FloatingMemrefType Binary32 (rank_one_constraints Store32 16))].
Definition gemm_facts : admission_facts :=
  [(0%nat, AdmissionFloatingView Binary32 16 true false);
   (1%nat, AdmissionFloatingView Binary32 16 true false);
   (2%nat, AdmissionFloatingView Binary32 16 false true);
   (3%nat, AdmissionIndex 0 1);
   (4%nat, AdmissionIndex 1 2);
   (5%nat, AdmissionIndex 4 5);
   (6%nat, AdmissionFloating Binary32);
   (7%nat, AdmissionIntegerConstant W1 1)].
Definition gemm_schema (seps : list (nat * nat)) : input_contract_schema :=
  {| contract_scalars := []; contract_buffers := []; contract_separations := seps |}.

Definition gemm_k_body : structured_region :=
  RegionDo (ScalarInstruction 13%nat (index_arithmetic_operation IndexProduct) [10%nat; 5%nat])
  (RegionDo (ScalarInstruction 14%nat (index_arithmetic_operation IndexSum) [13%nat; 12%nat])
  (RegionDo (LoadInstruction 15%nat 0%nat [14%nat])
  (RegionDo (ScalarInstruction 16%nat (index_arithmetic_operation IndexProduct) [12%nat; 5%nat])
  (RegionDo (ScalarInstruction 17%nat (index_arithmetic_operation IndexSum) [16%nat; 11%nat])
  (RegionDo (LoadInstruction 18%nat 1%nat [17%nat])
  (RegionDo (FloatingInstruction 19%nat (FloatFMA Binary32 NearestEven) [15%nat; 18%nat; 20%nat])
  (RegionEnd YieldExit [19%nat]))))))).

Definition gemm_mn_body (store_idx : nat) : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 4%nat 12%nat [20%nat] [6%nat] [21%nat] [FloatingType Binary32] gemm_k_body)
  (RegionDo (ScalarInstruction 22%nat (index_arithmetic_operation IndexProduct) [10%nat; 5%nat])
  (RegionDo (ScalarInstruction 23%nat (index_arithmetic_operation IndexSum) [22%nat; 11%nat])
  (RegionDo (StoreInstruction 2%nat 21%nat [store_idx])
  (RegionEnd YieldExit [])))).

Definition gemm_nest (store_idx : nat) : structured_instruction :=
  ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
    (RegionDo (ForInstruction 3%nat 5%nat 4%nat 11%nat [] [] [] [] (gemm_mn_body store_idx))
      (RegionEnd YieldExit [])).

Example interchange_accepts_carried_gemm :
  match interchange_runtime_instruction (gemm_nest 23%nat) with
  | Some cand =>
      match loop_interchange_local_checker Index64 gemm_params (gemm_schema [(0%nat, 2%nat); (1%nat, 2%nat)])
              gemm_facts (gemm_nest 23%nat) cand with
      | Some _ => true | None => false end
  | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

Example interchange_refuses_unseparated_gemm :
  match interchange_runtime_instruction (gemm_nest 23%nat) with
  | Some cand =>
      match loop_interchange_local_checker Index64 gemm_params (gemm_schema [(0%nat, 2%nat)])
              gemm_facts (gemm_nest 23%nat) cand with
      | Some _ => true | None => false end
  | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

Example interchange_refuses_noninjective_gemm_store :
  match interchange_runtime_instruction (gemm_nest 11%nat) with
  | Some cand =>
      match loop_interchange_local_checker Index64 gemm_params (gemm_schema [(0%nat, 2%nat); (1%nat, 2%nat)])
              gemm_facts (gemm_nest 11%nat) cand with
      | Some _ => true | None => false end
  | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(* Interchange with IfInstruction inside body *)
Definition gemm_if_body : structured_region :=
  RegionDo (ScalarInstruction 22%nat (index_arithmetic_operation IndexProduct) [10%nat; 5%nat])
  (RegionDo (ScalarInstruction 23%nat (index_arithmetic_operation IndexSum) [22%nat; 11%nat])
  (RegionDo (IfInstruction 7%nat [] []
    (RegionDo (LoadInstruction 24%nat 0%nat [23%nat])
    (RegionDo (StoreInstruction 2%nat 24%nat [23%nat])
    (RegionEnd YieldExit [])))
    (RegionEnd YieldExit []))
  (RegionEnd YieldExit []))).
Definition gemm_if_nest : structured_instruction :=
  ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
    (RegionDo (ForInstruction 3%nat 5%nat 4%nat 11%nat [] [] [] [] gemm_if_body)
      (RegionEnd YieldExit [])).

Example interchange_accepts_if_inside_body :
  match interchange_runtime_instruction gemm_if_nest with
  | Some cand =>
      match loop_interchange_local_checker Index64 gemm_params (gemm_schema [(0%nat, 2%nat)])
              gemm_facts gemm_if_nest cand with
      | Some _ => true | None => false end
  | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

(* Interchange refuses store through CastInstruction alias *)
Definition gemm_cast_alias_body : structured_region :=
  RegionDo (CastInstruction 25%nat 2%nat (rank_one_constraints Store32 16))
  (RegionDo (ScalarInstruction 22%nat (index_arithmetic_operation IndexProduct) [10%nat; 5%nat])
  (RegionDo (ScalarInstruction 23%nat (index_arithmetic_operation IndexSum) [22%nat; 11%nat])
  (RegionDo (LoadInstruction 24%nat 0%nat [23%nat])
  (RegionDo (StoreInstruction 25%nat 24%nat [23%nat])
  (RegionEnd YieldExit []))))).
Definition gemm_cast_alias_nest : structured_instruction :=
  ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
    (RegionDo (ForInstruction 3%nat 5%nat 4%nat 11%nat [] [] [] [] gemm_cast_alias_body)
      (RegionEnd YieldExit [])).

Example interchange_refuses_cast_alias_store :
  match interchange_runtime_instruction gemm_cast_alias_nest with
  | Some cand =>
      match loop_interchange_local_checker Index64 gemm_params (gemm_schema [(0%nat, 2%nat)])
              gemm_facts gemm_cast_alias_nest cand with
      | Some _ => true | None => false end
  | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(* Nested enclosing batch loop via certify_nested_equiv_replacement_path + na_bases *)
Definition batch_params : list (nat * runtime_type) :=
  [(0%nat, FloatingMemrefType Binary32 (rank_one_constraints Store32 32));
   (1%nat, FloatingMemrefType Binary32 (rank_one_constraints Store32 32))].
Definition batch_facts : admission_facts :=
  [(0%nat, AdmissionFloatingView Binary32 32 true false);
   (1%nat, AdmissionFloatingView Binary32 32 false true);
   (2%nat, AdmissionIndex 0 1);
   (3%nat, AdmissionIndex 1 2);
   (4%nat, AdmissionIndex 2 3);
   (5%nat, AdmissionIndex 4 5);
   (6%nat, AdmissionIndex 16 17)].
Definition batch_inner_body : structured_region :=
  RegionDo (ScalarInstruction 13%nat (index_arithmetic_operation IndexProduct) [11%nat; 5%nat])
  (RegionDo (ScalarInstruction 14%nat (index_arithmetic_operation IndexSum) [13%nat; 12%nat])
  (RegionDo (ScalarInstruction 15%nat (index_arithmetic_operation IndexSum) [20%nat; 14%nat])
  (RegionDo (LoadInstruction 16%nat 0%nat [15%nat])
  (RegionDo (StoreInstruction 1%nat 16%nat [15%nat])
  (RegionEnd YieldExit []))))).
Definition batch_mn_nest : structured_instruction :=
  ForInstruction 2%nat 5%nat 3%nat 11%nat [] [] [] []
    (RegionDo (ForInstruction 2%nat 5%nat 3%nat 12%nat [] [] [] [] batch_inner_body)
      (RegionEnd YieldExit [])).
Definition batch_src : structured_region :=
  RegionDo (ForInstruction 2%nat 4%nat 3%nat 10%nat [] [] [] []
    (RegionDo (ScalarInstruction 20%nat (index_arithmetic_operation IndexProduct) [10%nat; 6%nat])
    (RegionDo batch_mn_nest (RegionEnd YieldExit []))))
  (RegionEnd ReturnExit []).
Definition batch_cand : structured_region :=
  match interchange_runtime_instruction batch_mn_nest with
  | Some swapped =>
      RegionDo (ForInstruction 2%nat 4%nat 3%nat 10%nat [] [] [] []
        (RegionDo (ScalarInstruction 20%nat (index_arithmetic_operation IndexProduct) [10%nat; 6%nat])
        (RegionDo swapped (RegionEnd YieldExit []))))
      (RegionEnd ReturnExit [])
  | None => batch_src
  end.

Example interchange_accepts_nested_batch_path_with_na_bases :
  match certify_nested_equiv_replacement_path Index64 (fun _ => True) batch_params (gemm_schema [(0%nat, 1%nat)])
          (serial_tile_primitive_checker Index64)
          (loop_interchange_local_checker Index64 batch_params (gemm_schema [(0%nat, 1%nat)]))
          ReturnExit batch_facts [] [0%nat; 1%nat] batch_src batch_cand with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

(** ** 4. [loop.hoist_invariant]: separated readonly load, pure hoist, k > 0, carried loop, and refusals. *)
Definition hoist_src : structured_region :=
  RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
      (RegionDo (LoadInstruction 11%nat 0%nat [3%nat])
      (RegionDo (StoreInstruction 2%nat 11%nat [10%nat])
      (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit []).
Definition hoist_cand : structured_region :=
  RegionDo (LoadInstruction 11%nat 0%nat [3%nat])
  (RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
      (RegionDo (StoreInstruction 2%nat 11%nat [10%nat])
      (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit [])).

Example hoist_accepts_separated_load :
  match certify_hoist_path Index64 (fun _ => True) gemm_params (gemm_schema [(0%nat, 2%nat)])
    (serial_tile_primitive_checker Index64) ReturnExit gemm_facts [] [0%nat] 0%nat hoist_src hoist_cand with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

Example hoist_refuses_unseparated_load :
  match certify_hoist_path Index64 (fun _ => True) gemm_params (gemm_schema [])
    (serial_tile_primitive_checker Index64) ReturnExit gemm_facts [] [0%nat] 0%nat hoist_src hoist_cand with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(* Pure op hoist at k = 1 out of a carried reduction loop *)
Definition hoist_carried_src : structured_region :=
  RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [20%nat] [6%nat] [21%nat] [FloatingType Binary32]
      (RegionDo (LoadInstruction 11%nat 0%nat [10%nat])
      (RegionDo (ScalarInstruction 12%nat (index_arithmetic_operation IndexSum) [3%nat; 4%nat])
      (RegionDo (LoadInstruction 13%nat 1%nat [12%nat])
      (RegionDo (FloatingInstruction 14%nat (FloatFMA Binary32 NearestEven) [11%nat; 13%nat; 20%nat])
      (RegionEnd YieldExit [14%nat]))))))
    (RegionEnd ReturnExit []).
Definition hoist_carried_cand : structured_region :=
  RegionDo (ScalarInstruction 12%nat (index_arithmetic_operation IndexSum) [3%nat; 4%nat])
  (RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [20%nat] [6%nat] [21%nat] [FloatingType Binary32]
      (RegionDo (LoadInstruction 11%nat 0%nat [10%nat])
      (RegionDo (LoadInstruction 13%nat 1%nat [12%nat])
      (RegionDo (FloatingInstruction 14%nat (FloatFMA Binary32 NearestEven) [11%nat; 13%nat; 20%nat])
      (RegionEnd YieldExit [14%nat])))))
    (RegionEnd ReturnExit [])).

Example hoist_accepts_pure_at_k1_in_carried_loop :
  match certify_hoist_path Index64 (fun _ => True) gemm_params (gemm_schema [])
    (serial_tile_primitive_checker Index64) ReturnExit gemm_facts [] [0%nat] 1%nat
    hoist_carried_src hoist_carried_cand with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

(* Hoist refuses res colliding in following *)
Definition hoist_collision_src : structured_region :=
  RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
      (RegionDo (ScalarInstruction 11%nat (index_arithmetic_operation IndexSum) [3%nat; 4%nat])
      (RegionEnd YieldExit [])))
  (RegionDo (ScalarInstruction 11%nat (index_arithmetic_operation IndexSum) [3%nat; 4%nat])
  (RegionEnd ReturnExit [])).
Definition hoist_collision_cand : structured_region :=
  RegionDo (ScalarInstruction 11%nat (index_arithmetic_operation IndexSum) [3%nat; 4%nat])
  (RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] [] (RegionEnd YieldExit []))
  (RegionDo (ScalarInstruction 11%nat (index_arithmetic_operation IndexSum) [3%nat; 4%nat])
  (RegionEnd ReturnExit []))).

Example hoist_refuses_res_collision_in_following :
  match certify_hoist_path Index64 (fun _ => True) gemm_params (gemm_schema [])
    (serial_tile_primitive_checker Index64) ReturnExit gemm_facts [] [0%nat] 0%nat
    hoist_collision_src hoist_collision_cand with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(* Hoist refuses readonly load when loop body stores through CastInstruction alias *)
Definition hoist_cast_store_src : structured_region :=
  RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
      (RegionDo (LoadInstruction 11%nat 0%nat [3%nat])
      (RegionDo (CastInstruction 12%nat 2%nat (rank_one_constraints Store32 16))
      (RegionDo (StoreInstruction 12%nat 11%nat [10%nat])
      (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit []).
Definition hoist_cast_store_cand : structured_region :=
  RegionDo (LoadInstruction 11%nat 0%nat [3%nat])
  (RegionDo
    (ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
      (RegionDo (CastInstruction 12%nat 2%nat (rank_one_constraints Store32 16))
      (RegionDo (StoreInstruction 12%nat 11%nat [10%nat])
      (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit [])).

Example hoist_refuses_cast_alias_store :
  match certify_hoist_path Index64 (fun _ => True) gemm_params (gemm_schema [(0%nat, 2%nat)])
    (serial_tile_primitive_checker Index64) ReturnExit gemm_facts [] [0%nat] 0%nat
    hoist_cast_store_src hoist_cast_store_cand with
  | Some _ => true | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(** ** 5. [loop.unroll_and_jam]: carried & void inner loops, M = 0 / M = 1, pre with load, and refusals. *)
Definition uj_gemm_outer : structured_region :=
  RegionDo (gemm_nest 23%nat) (RegionEnd ReturnExit []).

Definition uj_run_case (seps : list (nat * nat)) (u : nat) (aligned : bool) : bool :=
  match unroll_and_jam_runtime_tail 100%nat u aligned
          (ForInstruction 3%nat 5%nat 4%nat 11%nat [] [] [] [] (gemm_mn_body 23%nat))
          (RegionEnd YieldExit []) with
  | Some inner_cand =>
      let cand := RegionDo (ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] [] inner_cand)
                    (RegionEnd ReturnExit []) in
      match certify_unroll_and_jam_path Index64 (fun _ => True) gemm_params (gemm_schema seps)
              100%nat u aligned (serial_tile_primitive_checker Index64)
              ReturnExit gemm_facts [] [0%nat; 0%nat] uj_gemm_outer cand with
      | Some _ => true | None => false end
  | None => false end.

Example unroll_and_jam_accepts_gemm_aligned_and_general :
  [uj_run_case [(0%nat, 2%nat); (1%nat, 2%nat)] 2%nat true;
   uj_run_case [(0%nat, 2%nat); (1%nat, 2%nat)] 2%nat false;
   uj_run_case [(0%nat, 2%nat); (1%nat, 2%nat)] 3%nat false] = [true; true; true].
Proof. vm_compute; reflexivity. Qed.

Example unroll_and_jam_refuses_nondivisible_aligned_and_unseparated :
  [uj_run_case [(0%nat, 2%nat); (1%nat, 2%nat)] 3%nat true;
   uj_run_case [(0%nat, 2%nat)] 2%nat true] = [false; false].
Proof. vm_compute; reflexivity. Qed.

(* Void inner loop + pre containing a readonly load + M = 0 and M = 1 *)
Definition uj_void_pre_load_loop (upper_id : nat) : structured_instruction :=
  ForInstruction 3%nat upper_id 4%nat 10%nat [] [] [] []
    (RegionDo (LoadInstruction 11%nat 0%nat [10%nat])
    (RegionDo (ForInstruction 3%nat 5%nat 4%nat 12%nat [] [] [] []
      (RegionDo (LoadInstruction 13%nat 1%nat [12%nat])
      (RegionEnd YieldExit [])))
    (RegionDo (StoreInstruction 2%nat 11%nat [10%nat])
    (RegionEnd YieldExit [])))).

Definition uj_void_case (upper_id : nat) (u : nat) (aligned : bool) : bool :=
  let src := RegionDo (uj_void_pre_load_loop upper_id) (RegionEnd ReturnExit []) in
  match unroll_and_jam_runtime_tail 100%nat u aligned (uj_void_pre_load_loop upper_id) (RegionEnd ReturnExit []) with
  | Some cand =>
      match certify_unroll_and_jam_path Index64 (fun _ => True) gemm_params
              (gemm_schema [(0%nat, 2%nat); (1%nat, 2%nat)])
              100%nat u aligned (serial_tile_primitive_checker Index64)
              ReturnExit gemm_facts [] [0%nat] src cand with
      | Some _ => true | None => false end
  | None => false end.

Example unroll_and_jam_accepts_void_inner_pre_load_and_small_M :
  [uj_void_case 5%nat 2%nat true;
   uj_void_case 5%nat 2%nat false;
   uj_void_case 3%nat 2%nat true;   (* M = 0, divisible by 2 *)
   uj_void_case 3%nat 2%nat false;  (* M = 0, general *)
   uj_void_case 4%nat 2%nat false;  (* M = 1 < u, general *)
   uj_void_case 4%nat 2%nat true]   (* M = 1, aligned refused *)
  = [true; true; true; true; true; false].
Proof. vm_compute; reflexivity. Qed.

(* Negative control: inner loop writing to memory is intentionally rejected fail-closed *)
Definition uj_inner_store_loop : structured_instruction :=
  ForInstruction 3%nat 5%nat 4%nat 10%nat [] [] [] []
    (RegionDo (ForInstruction 3%nat 5%nat 4%nat 12%nat [] [] [] []
      (RegionDo (LoadInstruction 13%nat 0%nat [12%nat])
      (RegionDo (StoreInstruction 2%nat 13%nat [12%nat])
      (RegionEnd YieldExit []))))
    (RegionEnd YieldExit [])).

Example unroll_and_jam_refuses_inner_loop_store :
  match unroll_and_jam_runtime_tail 100%nat 2%nat true uj_inner_store_loop (RegionEnd ReturnExit []) with
  | Some cand =>
      match certify_unroll_and_jam_path Index64 (fun _ => True) gemm_params
              (gemm_schema [(0%nat, 2%nat); (1%nat, 2%nat)])
              100%nat 2%nat true (serial_tile_primitive_checker Index64)
              ReturnExit gemm_facts [] [0%nat]
              (RegionDo uj_inner_store_loop (RegionEnd ReturnExit [])) cand with
      | Some _ => true | None => false end
  | None => false end = false.
Proof. vm_compute; reflexivity. Qed.

(** ** 6. Axiom-free audit checks. *)
Print Assumptions specialize_aligned_extension.
Print Assumptions loop_interchange_extension.
Print Assumptions loop_hoist_invariant_extension.
Print Assumptions loop_unroll_and_jam_extension.
Print Assumptions kdsl_strict_identities.
