(** Source-derived fresh lane replay, exact indices, and execution budgets. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR Structured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.PurePrefixFreshness execution.BoundedStructured base.BoundedBindingDomain rewrite.ScalarReplayFacts rewrite.ScalarReplayMemory execution.ExecutionBudget execution.ControlBudget.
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
Example replay_source_pure : forallb pure_prefix_instruction replay_original_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example replay_source_bounded : forallb (bounded_scalar_prefix_instructionb 60) replay_original_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example replay_all_seven_lane_definitions : scalar_replay_prefix_check 60 replay_original_facts [] replay_generated_prefix=Some replay_lane_aliases.
Proof. vm_compute;reflexivity. Qed.
Example replay_all_fresh_results : NoDup (replay_result_ids replay_generated_prefix).
Proof. apply scalar_replay_ids_uniqueb_spec;vm_compute;reflexivity. Qed.
Example replay_memory_bounded : structured_identity_bound_check 60 replay_original_memory=true.
Proof. vm_compute;reflexivity. Qed.
Example replay_eight_lane_memory : replay_memory_region_check 8 replay_lane_aliases replay_original_memory replay_generated_memory=true.
Proof. vm_compute;reflexivity. Qed.
Example replay_checked_prefix_complete : forall iw env local,
  environment_absent_above 60 env -> eval_pure_prefix iw replay_context replay_original_prefix env=Returned local ->
  exists after,eval_pure_prefix iw replay_context replay_generated_prefix local=Returned after /\
    live_scalar_aliases replay_lane_aliases after.
Proof.
  intros iw env local Henv E.
  assert (Hfacts:scalar_execution_models iw replay_original_facts local).
  { eapply scalar_prefix_execution_facts_sound;[apply scalar_execution_models_empty|exact E]. }
  destruct (scalar_replay_prefix_complete replay_generated_prefix 60 replay_original_facts [] replay_lane_aliases iw replay_context local
    replay_all_seven_lane_definitions replay_all_fresh_results
    ltac:(intros id Hin;assert (Hid:(60<=id)%nat) by (cbv in Hin;intuition lia);
      rewrite (bounded_scalar_prefix_frames_above _ _ _ _ _ _ _ replay_source_bounded Hid E);apply Henv;exact Hid)
    ltac:(destruct iw;reflexivity) Hfacts (live_scalar_aliases_empty local)) as [after [Ea [_ [Ha _]]]].
  exists after;auto.
Qed.
Example replay_complete_memory_application : forall fuel iw env local memory out final,
  environment_absent_above 60 env -> eval_pure_prefix iw replay_context replay_original_prefix env=Returned local ->
  eval_region_in_context fuel iw replay_cfg replay_context ReturnExit [] replay_original_memory local memory=Returned (out,final) ->
  eval_region_in_context (14+fuel) iw replay_cfg replay_context ReturnExit []
    (fold_right RegionDo replay_generated_memory replay_generated_prefix) local memory=Returned (out,final).
Proof.
  intros fuel iw env local memory out final Henv Eprefix Ebody.
  eapply scalar_replay_memory_complete with (prefix:=replay_generated_prefix) (fuel:=fuel) (bound:=60) (facts:=replay_original_facts) (aliases:=[]) (final_aliases:=replay_lane_aliases) (count:=8) (first:=replay_original_memory).
  - exact replay_all_seven_lane_definitions.
  - exact replay_all_fresh_results.
  - intros id Hin;assert (Hid:(60<=id)%nat) by (cbv in Hin;intuition lia).
    rewrite (bounded_scalar_prefix_frames_above _ _ _ _ _ _ _ replay_source_bounded Hid Eprefix);apply Henv;exact Hid.
  - destruct iw;reflexivity.
  - eapply scalar_prefix_execution_facts_sound;[apply scalar_execution_models_empty|exact Eprefix].
  - apply live_scalar_aliases_empty.
  - apply structured_identity_bound_check_spec;exact replay_memory_bounded.
  - exact replay_eight_lane_memory.
  - exact Ebody.
Qed.
Example replay_poison_is_exact : eval_scalar Index64 replay_index_add [Poison Index;Bits Index 7%Z]=Returned (Poison Index).
Proof. vm_compute;reflexivity. Qed.
Example replay_wrap_32 : eval_scalar Index32 replay_index_add [Bits Index 4294967295%Z;Bits Index 7%Z]=Returned (Bits Index 6%Z).
Proof. vm_compute;reflexivity. Qed.
Example replay_wrap_64 : eval_scalar Index64 replay_index_add [Bits Index 18446744073709551615%Z;Bits Index 7%Z]=Returned (Bits Index 6%Z).
Proof. vm_compute;reflexivity. Qed.
Example replay_missing_source_fact_refused : scalar_replay_prefix_check 60 [] [] replay_generated_prefix=None.
Proof. vm_compute;reflexivity. Qed.
Example replay_wrong_base_refused : scalar_replay_prefix_check 60 replay_original_facts []
  [ScalarInstruction 100 replay_index_add [2;10]]=None.
Proof. vm_compute;reflexivity. Qed.
Example replay_changed_literal_refused : scalar_replay_prefix_check 60 replay_original_facts []
  [ScalarInstruction 100 (replay_index_constant 8%Z) []]=None.
Proof. vm_compute;reflexivity. Qed.
Example replay_low_result_refused : scalar_replay_prefix_check 60 replay_original_facts []
  [ScalarInstruction 59 (replay_index_constant 1%Z) []]=None.
Proof. vm_compute;reflexivity. Qed.
Example replay_changed_flags_refused : scalar_replay_prefix_check 60 replay_original_facts []
  [ScalarInstruction 100 {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;
    scalar_properties:=[OverflowFlags true false]|} [0;10]]=None.
Proof. vm_compute;reflexivity. Qed.
Example replay_absent_bindings_cannot_supply_aliases : ~live_scalar_aliases [(5,6)] (fun _=>None).
Proof. intros H;destruct (H 5 6 ltac:(left;reflexivity)) as [value [Hbad _]];discriminate. Qed.
Example replay_rank_two_memory : replay_memory_instruction_check [(3,7)] (StoreInstruction 1 2 [3;4]) (StoreInstruction 1 2 [7;4])=true.
Proof. vm_compute;reflexivity. Qed.
Example replay_changed_rank_refused : replay_memory_instruction_check [(3,7)] (StoreInstruction 1 2 [3;4]) (StoreInstruction 1 2 [7])=false.
Proof. vm_compute;reflexivity. Qed.
Example replay_changed_result_refused : replay_memory_instruction_check [(3,7)] (LoadInstruction 1 2 [3]) (LoadInstruction 5 2 [7])=false.
Proof. vm_compute;reflexivity. Qed.
Example replay_changed_view_refused : replay_memory_instruction_check [(3,7)] (LoadInstruction 1 2 [3]) (LoadInstruction 1 5 [7])=false.
Proof. vm_compute;reflexivity. Qed.
Example replay_changed_store_value_refused : replay_memory_instruction_check [(3,7)] (StoreInstruction 1 2 [3]) (StoreInstruction 1 5 [7])=false.
Proof. vm_compute;reflexivity. Qed.

(** Symbolic-budget applications avoid reducing a whole interpreter proof. *)
Definition replay_control_body := RegionDo (ForInstruction 1 2 3 10 [11] [0] [12] [FloatingType Binary16]
  (RegionDo (IfInstruction 4 [13] [FloatingType Binary16] (RegionEnd YieldExit [11]) (RegionEnd YieldExit [11]))
    (RegionEnd YieldExit [13]))) (RegionEnd ReturnExit [12]).
Example replay_nested_budget_transport : forall fuel extra iw cfg context env memory out final,
  eval_region_in_context fuel iw cfg context ReturnExit [FloatingType Binary16] replay_control_body env memory=Returned (out,final) ->
  eval_region_in_context (fuel+extra) iw cfg context ReturnExit [FloatingType Binary16] replay_control_body env memory=Returned (out,final).
Proof. intros;eapply region_budget_complete with (fuel:=fuel);[lia|exact H]. Qed.
Example replay_budget_zero_cannot_complete : forall iw cfg context env memory out final,
  eval_region_in_context 0 iw cfg context ReturnExit [] (RegionEnd ReturnExit []) env memory<>Returned (out,final).
Proof. intros;cbn [eval_region_in_context];destruct (check_execution_context iw context) as [[]|reason| |reason|reason];discriminate. Qed.
Example replay_empty_loop_budget_zero : forall iw check (body:typed_loop_body runtime_binding) memory,
  run_typed_for 0 iw check body 3%Z 3%Z 1%Z [] memory=Returned ([],memory).
Proof. reflexivity. Qed.
Example replay_duplicate_results_refused : scalar_replay_ids_uniqueb
  [ScalarInstruction 100 (replay_index_constant 1%Z) [];ScalarInstruction 100 (replay_index_constant 1%Z) []]=false.
Proof. vm_compute;reflexivity. Qed.
Example replay_result_uniqueness_checked : scalar_replay_ids_uniqueb replay_generated_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Definition replay_loop_memory indices := fold_right RegionDo (RegionEnd YieldExit [51])
  (map (fun pair=>LoadInstruction (40+fst pair) 1 [snd pair]) (combine (seq 0 8) indices)).
Definition replay_original_loop_memory := replay_loop_memory (0::seq 20 7).
Definition replay_generated_loop_memory := replay_loop_memory (0::seq 107 7).
Definition replay_for_instruction body := ForInstruction 6 7 8 50 [51] [5] [52] [FloatingType Binary16] body.
Example replay_fourteen_steps_inside_typed_loop : forall fuel iw cfg context env memory local final,
  scalar_execution_models iw replay_original_facts env -> environment_absent_above 60 env ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (replay_for_instruction replay_original_loop_memory) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context (14+fuel) (eval_region_in_context (14+fuel) iw cfg context)
    (replay_for_instruction (fold_right RegionDo replay_generated_loop_memory replay_generated_prefix)) env memory=Returned (local,final).
Proof.
  intros fuel iw cfg context env memory local final Hfacts Habsent E.
  eapply for_bounded_body_budget_complete with (P:=scalar_execution_models iw replay_original_facts) (bound:=60)
    (fuel:=fuel) (first:=eval_region_in_context fuel iw cfg context);[lia|apply scalar_execution_models_frame|exact Hfacts|exact Habsent| | |exact E].
  - repeat constructor;lia.
  - intros body_env state out after Hmodel Hdomain Ebody.
    assert (Hcontext:check_execution_context iw context=Returned tt).
    { destruct fuel;cbn [eval_region_in_context] in Ebody;destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Ectx;
        cbn [bind_execution] in Ebody;try discriminate;reflexivity. }
    eapply scalar_replay_memory_complete with (prefix:=replay_generated_prefix) (fuel:=fuel) (bound:=60) (facts:=replay_original_facts) (aliases:=[])
      (final_aliases:=replay_lane_aliases) (count:=8) (first:=replay_original_loop_memory).
    + exact replay_all_seven_lane_definitions.
    + exact replay_all_fresh_results.
    + intros id Hin;apply Hdomain;cbv in Hin;intuition lia.
    + exact Hcontext.
    + exact Hmodel.
    + apply live_scalar_aliases_empty.
    + apply structured_identity_bound_check_spec;vm_compute;reflexivity.
    + vm_compute;reflexivity.
    + exact Ebody.
Qed.
Definition replay_outer_loop_body body := RegionDo (replay_for_instruction body) (RegionEnd YieldExit [55]).
Definition replay_outer_loop body := ForInstruction 6 7 8 53 [55] [5] [56] [FloatingType Binary16] (replay_outer_loop_body body).
Example replay_fourteen_steps_inside_two_typed_loops : forall fuel iw cfg context env memory local final,
  scalar_execution_models iw replay_original_facts env -> environment_absent_above 60 env ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (replay_outer_loop replay_original_loop_memory) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context (14+fuel) (eval_region_in_context (14+fuel) iw cfg context)
    (replay_outer_loop (fold_right RegionDo replay_generated_loop_memory replay_generated_prefix)) env memory=Returned (local,final).
Proof.
  intros fuel iw cfg context env memory local final Hfacts Habsent E.
  eapply for_bounded_body_budget_complete with (P:=scalar_execution_models iw replay_original_facts) (bound:=60)
    (fuel:=fuel) (first:=eval_region_in_context fuel iw cfg context);[lia|apply scalar_execution_models_frame|exact Hfacts|exact Habsent| | |exact E].
  - repeat constructor;lia.
  - intros body_env state out after Hmodel Hdomain Ebody.
    destruct fuel as [|fuel].
    + cbn [eval_region_in_context] in Ebody;
        destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in Ebody;discriminate.
    + cbn [replay_outer_loop_body eval_region_in_context] in Ebody;
        destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
        cbn [bind_execution] in Ebody;try discriminate.
      destruct (eval_instruction_in_context iw cfg context fuel _ (replay_for_instruction replay_original_loop_memory) body_env state)
        as [[next memory']|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in Ebody;try discriminate.
      remember (14+fuel) as candidate_fuel eqn:Ebudget.
      replace (14+S fuel) with (S candidate_fuel) by lia.
      cbn [replay_outer_loop_body eval_region_in_context];rewrite Econtext;cbn [bind_execution].
      rewrite Ebudget.
      rewrite (replay_fourteen_steps_inside_typed_loop fuel iw cfg context body_env state next memory' Hmodel Hdomain Estep);cbn [bind_execution].
      eapply region_budget_complete with (fuel:=fuel);[lia|exact Ebody].
Qed.
