(** Typed branch admission checks every branch, including void publication.
    This supplies local completion, separately from physical independence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmissionTree admission.ConditionalAdmission admission.AdmissionRegistry.
Import ListNotations.
Definition conditional_scope_alias condition arguments types operands:=
 IfInstruction condition arguments types(RegionEnd YieldExit operands)(RegionEnd YieldExit operands).
Definition conditional_shape:launch_shape:={|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition conditional_facts:admission_facts:=[(0%nat,AdmissionIntegerConstant W1 1);(1%nat,AdmissionIndex 0 1);(2%nat,AdmissionFloating Binary32);(3%nat,AdmissionFloatingView Binary32 1 true true)].
Definition conditional_multi:=RegionDo(conditional_scope_alias 0 [4;5]%nat [ScalarType Index;FloatingType Binary32][1;2]%nat)(RegionEnd ReturnExit[]).
Definition conditional_store:=RegionDo(IfInstruction 0[][](RegionDo(StoreInstruction 3 2[1]%nat)(RegionEnd YieldExit[]))(RegionEnd YieldExit[]))(RegionEnd ReturnExit[]).
Definition conditional_admits region:=match certify_contextual_mapped_value_tree Index64 conditional_shape ReturnExit conditional_facts[]region with Some _=>true|None=>false end.
Example multiple_typed_results_admit:conditional_admits conditional_multi=true.
Proof. vm_compute;reflexivity. Qed.
Example void_publication_admits:conditional_admits conditional_store=true.
Proof. vm_compute;reflexivity. Qed.
Definition conditional_bad_condition:=
 RegionDo(IfInstruction 1[][](RegionEnd YieldExit[])(RegionEnd YieldExit[]))(RegionEnd ReturnExit[]).
Example non_boolean_condition_refuses:conditional_admits conditional_bad_condition=false.
Proof. vm_compute;reflexivity. Qed.
Definition conditional_capture:=RegionDo(conditional_scope_alias 0[1;5]%nat[ScalarType Index;FloatingType Binary32][1;2]%nat)(RegionEnd ReturnExit[]).
Example captured_parent_result_refuses:conditional_admits conditional_capture=false.
Proof. vm_compute;reflexivity. Qed.
Definition conditional_bad_yield:=RegionDo(IfInstruction 0[4;5]%nat[ScalarType Index;FloatingType Binary32]
 (RegionEnd YieldExit[1;2]%nat)(RegionEnd YieldExit[2;1]%nat))(RegionEnd ReturnExit[]).
Example unselected_ill_typed_branch_refuses:conditional_admits conditional_bad_yield=false.
Proof. vm_compute;reflexivity. Qed.
Definition conditional_bad_store:=RegionDo(IfInstruction 0[][]
 (RegionDo(StoreInstruction 3 2[2]%nat)(RegionEnd YieldExit[]))(RegionEnd YieldExit[]))(RegionEnd ReturnExit[]).
Example unproved_store_index_refuses:conditional_admits conditional_bad_store=false.
Proof. vm_compute;reflexivity. Qed.
Example readonly_policy_still_refuses_writes:
 readonly_typed_ifb[](RegionDo(StoreInstruction 3 2[1]%nat)(RegionEnd YieldExit[]))(RegionEnd YieldExit[])=false.
Proof. reflexivity. Qed.

Definition conditional_alias_range_use:=RegionDo(conditional_scope_alias 0[4;5]%nat
 [ScalarType Index;FloatingType Binary32][1;2]%nat)
 (RegionDo(StoreInstruction 3 5[4]%nat)(RegionEnd ReturnExit[])).
Example exact_alias_keeps_source_index_range_for_actual_store:
 conditional_admits conditional_alias_range_use=true.
Proof. vm_compute;reflexivity. Qed.
Definition conditional_bad_alias_arity:=RegionDo(conditional_scope_alias 0[4]%nat
 [ScalarType Index;FloatingType Binary32][1;2]%nat)(RegionEnd ReturnExit[]).
Example alias_result_arity_mismatch_refuses:conditional_admits conditional_bad_alias_arity=false.
Proof. vm_compute;reflexivity. Qed.
Definition conditional_duplicate_alias:=RegionDo(conditional_scope_alias 0[4;4]%nat
 [ScalarType Index;FloatingType Binary32][1;2]%nat)(RegionEnd ReturnExit[]).
Example duplicate_alias_results_refuse:conditional_admits conditional_duplicate_alias=false.
Proof. vm_compute;reflexivity. Qed.

(** The initial ordinary source registry reaches the same semantic routes. *)
Definition serial_conditional_admits region:=
 match source_region_admission Index64 ReturnExit conditional_facts region with
 |AdmissionAccepted _=>true|AdmissionRejected _=>false end.
Example serial_multi_result_alias_keeps_index_range:
 serial_conditional_admits conditional_alias_range_use=true.
Proof. vm_compute;reflexivity. Qed.
Example serial_guarded_void_store_admits:
 serial_conditional_admits conditional_store=true.
Proof. vm_compute;reflexivity. Qed.
Example serial_malformed_unselected_branch_refuses:
 serial_conditional_admits conditional_bad_yield=false.
Proof. vm_compute;reflexivity. Qed.
