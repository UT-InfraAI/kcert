(** Source-derived fresh lane replay, exact indices, and execution budgets. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR Structured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.PurePrefixFreshness execution.BoundedStructured base.BoundedBindingDomain rewrite.ScalarReplayFacts rewrite.ScalarReplayMemory rewrite.ScalarReplayRewrite execution.ExecutionBudget execution.ControlBudget.
Import ListNotations.
Open Scope nat_scope.
Definition replay_cfg : byte_memory_config :=
  {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
    config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition replay_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition replay_index_constant z : scalar_operation :=
  {|scalar_instruction:=Constant z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition replay_index_add : scalar_operation :=
  {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;
    scalar_properties:=[OverflowFlags false false]|}.
Definition replay_lane_prefix constant_base add_base :=
  map (fun lane=>ScalarInstruction (constant_base+lane) (replay_index_constant (Z.of_nat (S lane))) []) (seq 0 7) ++
  map (fun lane=>ScalarInstruction (add_base+lane) replay_index_add [0;constant_base+lane]) (seq 0 7).
Definition replay_original_prefix := replay_lane_prefix 10 20.
Definition replay_generated_prefix := replay_lane_prefix 100 107.
Definition replay_original_facts := scalar_prefix_execution_facts [] replay_original_prefix.
Definition replay_lane_aliases := match scalar_replay_prefix_check 60 replay_original_facts [] replay_generated_prefix with
  | Some aliases=>aliases | None=>[] end.
Definition replay_lane_memory indices := fold_right RegionDo (RegionEnd ReturnExit [])
  (map (fun pair=>LoadInstruction (40+fst pair) 1 [snd pair]) (combine (seq 0 8) indices)).
Definition replay_original_memory := replay_lane_memory (0::seq 20 7).
Definition replay_generated_memory := replay_lane_memory (0::seq 107 7).
Definition replay_source_program := fold_right RegionDo replay_original_memory replay_original_prefix.
Definition replay_candidate_program := fold_right RegionDo
  (fold_right RegionDo replay_generated_memory replay_generated_prefix) replay_original_prefix.
Definition replay_loop_program body := RegionDo (ForInstruction 53 54 55 56 [] [] [] [] body) (RegionEnd ReturnExit []).
Definition replay_yield_memory indices := fold_right RegionDo (RegionEnd YieldExit [])
  (map (fun pair=>LoadInstruction (40+fst pair) 1 [snd pair]) (combine (seq 0 8) indices)).
Definition replay_source_yield := fold_right RegionDo (replay_yield_memory (0::seq 20 7)) replay_original_prefix.
Definition replay_candidate_yield := fold_right RegionDo
  (fold_right RegionDo (replay_yield_memory (0::seq 107 7)) replay_generated_prefix) replay_original_prefix.
Definition replay_second_loop body := RegionDo (ForInstruction 53 54 55 57 [] [] [] [] body) (RegionEnd YieldExit []).
Example path_replay_take_exact : replay_take_instructions 14
  (fold_right RegionDo replay_generated_memory replay_generated_prefix)=Some (replay_generated_prefix,replay_generated_memory).
Proof. vm_compute;reflexivity. Qed.
Example path_replay_source_bound : structured_identity_bound_check 60 replay_source_program=true.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_prefix_derives_facts : scalar_replay_path_check 14 8 60 [] [14] replay_source_program replay_candidate_program=true.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_nested_loop : scalar_replay_path_check 14 8 60 [] [0;14]
  (replay_loop_program replay_source_yield) (replay_loop_program replay_candidate_yield)=true.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_two_loops : scalar_replay_path_check 14 8 60 [] [0;0;14]
  (replay_loop_program (replay_second_loop replay_source_yield))
  (replay_loop_program (replay_second_loop replay_candidate_yield))=true.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_whole_execution : forall fuel iw cfg context env memory out final,
  environment_absent_above 60 env ->
  eval_region_in_context fuel iw cfg context ReturnExit [] replay_source_program env memory=Returned (out,final) ->
  eval_region_in_context (14+fuel) iw cfg context ReturnExit [] replay_candidate_program env memory=Returned (out,final).
Proof.
  intros;eapply scalar_replay_path_check_complete with (bound:=60) (facts:=[]) (path:=[14]);
    [exact path_replay_prefix_derives_facts|apply scalar_execution_models_empty|exact H|
     apply structured_identity_bound_check_spec;exact path_replay_source_bound|exact H0].
Qed.
Example path_replay_two_loop_execution : forall fuel iw cfg context env memory out final,
  environment_absent_above 60 env ->
  eval_region_in_context fuel iw cfg context ReturnExit []
    (replay_loop_program (replay_second_loop replay_source_yield)) env memory=Returned (out,final) ->
  eval_region_in_context (14+fuel) iw cfg context ReturnExit []
    (replay_loop_program (replay_second_loop replay_candidate_yield)) env memory=Returned (out,final).
Proof.
  intros;eapply scalar_replay_path_check_complete with (bound:=60) (facts:=[]) (path:=[0;0;14]);
    [exact path_replay_two_loops|apply scalar_execution_models_empty|exact H|
     apply structured_identity_bound_check_spec;vm_compute;reflexivity|exact H0].
Qed.
Example path_replay_missing_facts_refused : replay_site_check 14 8 60 [] replay_original_memory
  (fold_right RegionDo replay_generated_memory replay_generated_prefix)=false.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_wrong_width_refused : scalar_replay_path_check 14 9 60 [] [14] replay_source_program replay_candidate_program=false.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_wrong_prefix_length_refused : scalar_replay_path_check 15 8 60 [] [14] replay_source_program replay_candidate_program=false.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_empty_path_refused : scalar_replay_path_check 14 8 60 [] [] replay_source_program replay_candidate_program=false.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_low_identity_refused : scalar_replay_path_check 14 8 101 [] [14] replay_source_program replay_candidate_program=false.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_header_change_refused : scalar_replay_path_check 14 8 60 [] [0;14]
  (replay_loop_program replay_source_yield)
  (RegionDo (ForInstruction 53 54 55 59 [] [] [] [] replay_candidate_yield) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.

(** A completed carried loop can precede a later memory group. Its body,
    initializer, result identities, and all preexisting scalar facts stay fixed. *)
Definition replay_prior_carry := ForInstruction 53 54 55 56 [57] [58] [59] [ScalarType Index]
  (RegionEnd YieldExit [57]).
Definition replay_after_carry_source := fold_right RegionDo
  (RegionDo replay_prior_carry replay_original_memory) replay_original_prefix.
Definition replay_after_carry_candidate := fold_right RegionDo
  (RegionDo replay_prior_carry (fold_right RegionDo replay_generated_memory replay_generated_prefix))
  replay_original_prefix.
Example path_replay_after_carried_prefix : scalar_replay_path_check 14 8 60 [] [15]
  replay_after_carry_source replay_after_carry_candidate=true.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_after_carried_prefix_bound : structured_identity_bound_check 60 replay_after_carry_source=true.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_after_carried_prefix_complete : forall fuel iw cfg context env memory out final,
  environment_absent_above 60 env ->
  eval_region_in_context fuel iw cfg context ReturnExit [] replay_after_carry_source env memory=Returned(out,final) ->
  eval_region_in_context (14+fuel) iw cfg context ReturnExit [] replay_after_carry_candidate env memory=Returned(out,final).
Proof.
  intros;eapply scalar_replay_path_check_complete with(bound:=60)(facts:=[])(path:=[15]);
    [exact path_replay_after_carried_prefix|apply scalar_execution_models_empty|exact H|
     apply structured_identity_bound_check_spec;exact path_replay_after_carried_prefix_bound|exact H0].
Qed.
Example path_replay_changed_carry_initializer_refused : scalar_replay_path_check 14 8 60 [] [15]
  replay_after_carry_source (fold_right RegionDo
    (RegionDo (ForInstruction 53 54 55 56 [57] [0] [59] [ScalarType Index] (RegionEnd YieldExit [57]))
      (fold_right RegionDo replay_generated_memory replay_generated_prefix)) replay_original_prefix)=false.
Proof. vm_compute;reflexivity. Qed.
Example path_replay_changed_carry_body_refused : scalar_replay_path_check 14 8 60 [] [15]
  replay_after_carry_source (fold_right RegionDo
    (RegionDo (ForInstruction 53 54 55 56 [57] [58] [59] [ScalarType Index] (RegionEnd YieldExit [56]))
      (fold_right RegionDo replay_generated_memory replay_generated_prefix)) replay_original_prefix)=false.
Proof. vm_compute;reflexivity. Qed.
