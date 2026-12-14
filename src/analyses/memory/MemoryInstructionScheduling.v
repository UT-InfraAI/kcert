(** * Exact store movement across reads from another allocation.
    Allocation identities are premises derived from caller contracts.
    Ordinary read aliases remain permitted. Scalar and floating loads share
    the existing runtime memory adapter. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref AccessEvents LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix execution.StructuredBindingFrame memory.StoreScheduling.
Import ListNotations.

Theorem runtime_load_allocation_local : forall iw cfg ctx first second binding descriptor arguments,
  runtime_view_layout binding=Some descriptor ->
  first (view_allocation descriptor)=second (view_allocation descriptor) ->
  eval_runtime_memref_load iw cfg ctx first binding arguments=eval_runtime_memref_load iw cfg ctx second binding arguments.
Proof.
  intros iw cfg ctx first second binding descriptor arguments Hlayout Hsame.
  rewrite !runtime_load_erasure_equation,Hlayout.
  destruct (runtime_view_check binding);[|reflexivity].
  unfold eval_memref_load,admit_descriptor,eval_byte_load.
  rewrite Hsame;reflexivity.
Qed.
Theorem runtime_store_other_allocation : forall iw cfg ctx memory binding descriptor arguments value final other,
  runtime_view_layout binding=Some descriptor ->
  eval_runtime_memref_store iw cfg ctx memory binding arguments value=Returned final ->
  other<>view_allocation descriptor -> final other=memory other.
Proof.
  intros iw cfg ctx memory binding descriptor arguments value final other Hlayout E Hother.
  rewrite runtime_store_erasure_equation,Hlayout in E.
  destruct (runtime_view_check binding);[|discriminate].
  destruct (runtime_store_value binding value) as [container|r| |r|r];cbn [bind_execution] in E;try discriminate.
  destruct (memref_store_success _ _ _ _ _ _ _ _ E) as [offset [Eoffset Ewrite]].
  eapply eval_byte_store_frame_other;eassumption.
Qed.
Theorem store_instruction_other_allocation : forall iw cfg context fuel run view value indices env memory final binding descriptor other,
  lookup_runtime_view env view=Returned binding -> runtime_view_layout binding=Some descriptor ->
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) env memory=Returned (env,final) ->
  other<>view_allocation descriptor -> final other=memory other.
Proof.
  intros iw cfg context fuel run view value indices env memory final binding descriptor other Eview Hlayout E Hother.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  rewrite Eview in E;cbn [bind_execution] in E.
  destruct (lookup_binding env value) as [stored|r| |r|r];cbn [bind_execution] in E;try discriminate.
  destruct (lookup_scalars env indices) as [arguments|r| |r|r];cbn [bind_execution] in E;try discriminate.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory binding arguments stored)
    as [state|r| |r|r] eqn:Estore;cbn [bind_execution] in E;try discriminate.
  inversion E;subst state;eapply runtime_store_other_allocation;eassumption.
Qed.
Theorem load_instruction_allocation_local : forall iw cfg context fuel run result view indices env first second binding descriptor,
  lookup_runtime_view env view=Returned binding -> runtime_view_layout binding=Some descriptor ->
  first (view_allocation descriptor)=second (view_allocation descriptor) ->
  eval_instruction_in_context iw cfg context fuel run (LoadInstruction result view indices) env first=
    match eval_instruction_in_context iw cfg context fuel run (LoadInstruction result view indices) env second with
    | Returned (local,_)=>Returned (local,first)
    | Undefined reason=>Undefined reason
    | Exhausted=>Exhausted
    | Unsupported reason=>Unsupported reason
    | Blocked reason=>Blocked reason end.
Proof.
  intros iw cfg context fuel run result view indices env first second binding descriptor Eview Hlayout Hsame.
  unfold eval_instruction_in_context.
  destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution];try reflexivity.
  rewrite Eview;cbn [bind_execution].
  destruct (lookup_scalars env indices) as [arguments|r| |r|r];cbn [bind_execution];try reflexivity.
  rewrite (runtime_load_allocation_local _ _ _ _ _ _ _ _ Hlayout Hsame).
  destruct (eval_runtime_memref_load iw cfg (execution_access_context context) second binding arguments)
    as [value|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (bind_fresh env result value);reflexivity.
Qed.
Theorem completed_load_memory : forall iw cfg context fuel run result view indices env memory local final,
  eval_instruction_in_context iw cfg context fuel run (LoadInstruction result view indices) env memory=Returned (local,final) -> final=memory.
Proof.
  intros iw cfg context fuel run result view indices env memory local final E.
  unfold eval_instruction_in_context in E.
  repeat match type of E with
    | context [bind_execution ?outcome _]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
      destruct outcome as [payload|reason| |reason|reason];cbn [bind_execution] in E;try discriminate end.
  inversion E;reflexivity.
Qed.
Theorem store_load_instruction_movement : forall iw cfg context fuel run store_view store_value store_indices load_result load_view load_indices
    env memory stored local final store_binding store_descriptor load_binding load_descriptor,
  lookup_runtime_view env store_view=Returned store_binding -> runtime_view_layout store_binding=Some store_descriptor ->
  lookup_runtime_view env load_view=Returned load_binding -> runtime_view_layout load_binding=Some load_descriptor ->
  view_allocation load_descriptor<>view_allocation store_descriptor ->
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction store_view store_value store_indices) env memory=Returned (env,stored) ->
  eval_instruction_in_context iw cfg context fuel run (LoadInstruction load_result load_view load_indices) env stored=Returned (local,final) ->
  final=stored /\
  eval_instruction_in_context iw cfg context fuel run (LoadInstruction load_result load_view load_indices) env memory=Returned (local,memory) /\
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction store_view store_value store_indices) local memory=Returned (local,stored).
Proof.
  intros iw cfg context fuel run store_view store_value store_indices load_result load_view load_indices env memory stored local final
    store_binding store_descriptor load_binding load_descriptor Eview Hlayout Eread Hread Hdistinct Estore Eload.
  pose proof (completed_load_memory _ _ _ _ _ _ _ _ _ _ _ _ Eload) as Efinal;subst final.
  assert (Hsame:memory (view_allocation load_descriptor)=stored (view_allocation load_descriptor)).
  { symmetry;exact (store_instruction_other_allocation iw cfg context fuel run store_view store_value store_indices
      env memory stored store_binding store_descriptor (view_allocation load_descriptor) Eview Hlayout Estore Hdistinct). }
  split;[reflexivity|];split.
  - rewrite (load_instruction_allocation_local _ _ _ _ _ _ _ _ _ _ _ _ _ Eread Hread Hsame),Eload;reflexivity.
  - eapply completed_store_existing_environment;[eapply structured_instruction_preserves_existing;exact Eload|exact Estore].
Qed.
