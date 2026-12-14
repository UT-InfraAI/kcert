(** Shared iteration analyses for integer copy, in-place updates, and FP32 ReLU. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute FloatingConversions ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Ordering.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.AnalysisInterface base.ContractArguments execution.IterationFootprints execution.IterationIndependence.
Import ListNotations.
Open Scope Z_scope.

Definition iteration_test_schema separations : input_contract_schema :=
  {|contract_scalars:=[];contract_buffers:=[];contract_separations:=separations|}.
Definition integer_parameters := [(0%nat,MemrefType (rank_one_constraints Store32 4));
  (1%nat,MemrefType (rank_one_constraints Store32 4));(2%nat,ScalarType Index)].
Definition floating_parameters := [(0%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 4));
  (1%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 4));(2%nat,ScalarType Index)].
Definition copy_iteration input output index :=
  RegionDo (LoadInstruction 8 input [index])
    (RegionDo (StoreInstruction output 8 [index]) (RegionEnd YieldExit [])).
Definition relu_iteration := RegionDo (LoadInstruction 8 0 [7%nat])
  (RegionDo (FloatingInstruction 9 (FloatCompare Binary32 FloatOrderedLessEqual) [8%nat;6%nat])
    (RegionDo (FloatingInstruction 10 (FloatSelect Binary32) [9%nat;6%nat;8%nat])
      (RegionDo (StoreInstruction 1 10 [7%nat]) (RegionEnd YieldExit [])))).
Definition iteration_test_subject parameters separations body :=
  {|iteration_parameters:=parameters;iteration_schema:=iteration_test_schema separations;
    iteration_instruction:=ForInstruction 3 2 4 7 [] [] [] [] body|}.
Definition iteration_test_verdict parameters separations body :=
  analysis_check _ iteration_independence_analysis (iteration_test_subject parameters separations body) tt tt.
Definition read_input := {|iteration_argument:=0;iteration_width:=Store32;iteration_extent:=4;iteration_mode:=ReadAccess;iteration_indexed:=true|}.
Definition write_output := {|iteration_argument:=1;iteration_width:=Store32;iteration_extent:=4;iteration_mode:=WriteAccess;iteration_indexed:=true|}.

Example footprints_come_from_the_actual_signature_and_ast :
  region_iteration_footprints integer_parameters 7 (copy_iteration 0 1 7)=Some [read_input;write_output].
Proof. reflexivity. Qed.
Example integer_copy_iterations_are_independent_with_separation :
  iteration_test_verdict integer_parameters [(0%nat,1%nat)] (copy_iteration 0 1 7)=WitnessProved.
Proof. reflexivity. Qed.
Example caller_separation_orientation_does_not_matter :
  iteration_test_verdict integer_parameters [(1%nat,0%nat)] (copy_iteration 0 1 7)=WitnessProved.
Proof. reflexivity. Qed.
Example fp32_relu_uses_the_same_analysis :
  iteration_test_verdict floating_parameters [(0%nat,1%nat)] relu_iteration=WitnessProved.
Proof. reflexivity. Qed.
Example an_in_place_iteration_needs_no_allocation_separation :
  iteration_test_verdict integer_parameters [] (copy_iteration 0 0 7)=WitnessProved.
Proof. reflexivity. Qed.
Example different_views_without_separation_remain_unproved :
  iteration_test_verdict integer_parameters [] (copy_iteration 0 1 7)=WitnessUnproved.
Proof. reflexivity. Qed.
Example unrelated_separation_cannot_supply_the_premise :
  iteration_test_verdict integer_parameters [(0%nat,2%nat)] (copy_iteration 0 1 7)=WitnessUnproved.
Proof. reflexivity. Qed.
Example read_only_iterations_do_not_need_separation :
  iteration_test_verdict integer_parameters []
    (RegionDo (LoadInstruction 8 0 [7%nat]) (RegionDo (LoadInstruction 9 1 [7%nat]) (RegionEnd YieldExit [])))=WitnessProved.
Proof. reflexivity. Qed.
Example a_constant_or_neighbor_index_is_outside_this_fragment :
  iteration_test_verdict integer_parameters [(0%nat,1%nat)] (copy_iteration 0 1 6)=WitnessUnproved.
Proof. reflexivity. Qed.
Example an_unknown_view_cannot_supply_a_footprint :
  iteration_test_verdict integer_parameters [(0%nat,1%nat)] (copy_iteration 5 1 7)=WitnessUnproved.
Proof. reflexivity. Qed.
Definition strided_parameters := [(0%nat,MemrefType
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[Some 4];constraint_strides:=[Some 2];constraint_identity:=false|});
  (1%nat,MemrefType (rank_one_constraints Store32 4))].
Example strided_views_need_a_later_shared_layout_rule :
  iteration_test_verdict strided_parameters [(0%nat,1%nat)] (copy_iteration 0 1 7)=WitnessUnproved.
Proof. reflexivity. Qed.
Example carried_results_are_outside_the_initial_fragment :
  iteration_independence_check {|iteration_parameters:=integer_parameters;iteration_schema:=iteration_test_schema [(0%nat,1%nat)];
    iteration_instruction:=ForInstruction 3 2 4 7 [11%nat] [12%nat] [13%nat] [ScalarType Index] (copy_iteration 0 1 7)|} tt tt=WitnessUnproved.
Proof. reflexivity. Qed.
Example nested_control_needs_a_later_shared_rule :
  iteration_test_verdict integer_parameters [(0%nat,1%nat)]
    (RegionDo (ForInstruction 3 2 4 11 [] [] [] [] (copy_iteration 0 1 11)) (RegionEnd YieldExit []))=WitnessUnproved.
Proof. reflexivity. Qed.
Example a_return_is_not_a_loop_yield :
  iteration_test_verdict integer_parameters [] (RegionEnd ReturnExit [])=WitnessUnproved.
Proof. reflexivity. Qed.
Example a_primitive_site_is_not_a_loop_subject :
  iteration_independence_check {|iteration_parameters:=integer_parameters;iteration_schema:=iteration_test_schema [];
    iteration_instruction:=LoadInstruction 8 0 [7%nat]|} tt tt=WitnessUnproved.
Proof. reflexivity. Qed.
Example different_widths_cannot_use_the_same_slot_rule :
  iteration_pair_check (iteration_test_schema []) read_input
    {|iteration_argument:=0;iteration_width:=Store64;iteration_extent:=4;iteration_mode:=WriteAccess;iteration_indexed:=true|}=false.
Proof. reflexivity. Qed.

Definition iteration_test_event index := {|event_owner:={|context_block:=0;context_thread:=0|};
  event_mode:=WriteAccess;event_allocation:=0;event_domain:=GlobalDomain;event_base:=256;
  event_offset:=4*index;event_width:=Store32;event_value:=Bits (Integer W32) 0;event_bytes:=[0;0;0;0]|}.
Example adjacent_slots_have_disjoint_byte_intervals :
  ~byte_conflict (iteration_test_event 0) (iteration_test_event 1).
Proof. intros H;apply byte_conflictb_spec in H;vm_compute in H;discriminate. Qed.
Example accesses_in_one_iteration_can_conflict :
  byte_conflict (iteration_test_event 0) (iteration_test_event 0).
Proof. apply byte_conflictb_spec;reflexivity. Qed.
Example checked_independence_is_a_semantic_contract_fact :
  iteration_independence_predicate (iteration_test_subject floating_parameters [(0%nat,1%nat)] relu_iteration) tt tt.
Proof. apply (analysis_check_sound _ iteration_independence_analysis);reflexivity. Qed.

(** Readonly non-owner indices retain allocation provenance but cannot justify
    a conflicting same-argument write. Direct in-place behavior above remains. *)
Definition broadcast_iteration operation read_index :=
  RegionDo (LoadInstruction 8 0 [7%nat])
    (RegionDo (LoadInstruction 9 1 [read_index])
      (RegionDo (FloatingInstruction 10 operation [8%nat;9%nat])
        (RegionDo (StoreInstruction 2 10 [7%nat]) (RegionEnd YieldExit [])))).
Definition broadcast_parameters := firstn 2 floating_parameters ++
  [(2%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 4))].
Example readonly_broadcast_multiply_has_independent_iterations :
  iteration_test_verdict broadcast_parameters [(0%nat,2%nat);(1%nat,2%nat)]
    (broadcast_iteration (FloatBinary Binary32 NearestEven ComputeMultiply) 3)=WitnessProved.
Proof. reflexivity. Qed.
Example readonly_broadcast_add_uses_the_same_analysis :
  iteration_test_verdict broadcast_parameters [(0%nat,2%nat);(1%nat,2%nat)]
    (broadcast_iteration (FloatBinary Binary32 NearestEven ComputeAdd) 3)=WitnessProved.
Proof. reflexivity. Qed.
Example admitted_computed_read_indices_use_the_same_provenance :
  iteration_test_verdict integer_parameters [(0%nat,1%nat)]
    (RegionDo (ScalarInstruction 9 {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [7%nat;4%nat])
      (RegionDo (LoadInstruction 8 0 [9%nat])
        (RegionDo (StoreInstruction 1 8 [7%nat]) (RegionEnd YieldExit []))))=WitnessProved.
Proof. reflexivity. Qed.
Example missing_broadcast_write_separation_is_unproved :
  iteration_test_verdict broadcast_parameters [(0%nat,2%nat)]
    (broadcast_iteration (FloatBinary Binary32 NearestEven ComputeMultiply) 3)=WitnessUnproved.
Proof. reflexivity. Qed.
Example a_broadcast_read_cannot_share_its_view_with_a_write :
  iteration_test_verdict integer_parameters []
    (RegionDo (LoadInstruction 8 0 [3%nat])
      (RegionDo (StoreInstruction 0 8 [7%nat]) (RegionEnd YieldExit [])))=WitnessUnproved.
Proof. reflexivity. Qed.
Example readonly_broadcasts_can_overlap :
  iteration_test_verdict integer_parameters []
    (RegionDo (LoadInstruction 8 0 [3%nat])
      (RegionDo (LoadInstruction 9 1 [4%nat]) (RegionEnd YieldExit [])))=WitnessProved.
Proof. reflexivity. Qed.
Example a_non_owner_write_is_still_unsupported :
  iteration_test_verdict integer_parameters [(0%nat,1%nat)]
    (RegionDo (LoadInstruction 8 0 [7%nat])
      (RegionDo (StoreInstruction 1 8 [3%nat]) (RegionEnd YieldExit [])))=WitnessUnproved.
Proof. reflexivity. Qed.
