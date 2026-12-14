(** Shared snapshots transfer between lanes in the same workgroup. Global
    output stores cannot change the published shared allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents.
Import ListNotations.
Lemma ordered_shared_byte_load_context : forall iw cfg first second memory id allocation offset width,
 context_block first=context_block second -> memory id=Some allocation ->
 domain_space(allocation_domain allocation)=WorkgroupSpace ->
 eval_byte_load iw cfg first memory id offset width=eval_byte_load iw cfg second memory id offset width.
Proof.
 intros iw cfg first second memory id allocation offset width Block Alloc Shared.
 unfold eval_byte_load;rewrite Alloc.
 destruct(allocation_domain allocation)as[|owner|owner thread]eqn:Domain;cbn in Shared;try discriminate.
 unfold byte_access_check;rewrite Domain;cbn[domain_visibleb];rewrite Block;reflexivity.
Qed.
Theorem ordered_shared_memref_load_context : forall iw cfg first second memory view args,
 context_block first=context_block second ->view_space view=WorkgroupSpace ->
 eval_memref_load iw cfg first memory view args=eval_memref_load iw cfg second memory view args.
Proof.
 intros iw cfg first second memory view args Block Shared;unfold eval_memref_load.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:Admit;cbn[bind_execution];try reflexivity.
 destruct(admit_descriptor_sound _ _ _ _ Admit)as[_[allocation[Alloc[_[Space _]]]]].
 destruct(resolve_memref_access iw view args)as[offset|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 apply ordered_shared_byte_load_context with(allocation:=allocation);[exact Block|exact Alloc|congruence].
Qed.
Theorem ordered_shared_fp32_load_context : forall iw cfg first second memory view args,
 context_block first=context_block second ->view_space view=WorkgroupSpace ->
 eval_runtime_memref_load iw cfg first memory (FloatingMemrefBinding Binary32 view) args=
 eval_runtime_memref_load iw cfg second memory (FloatingMemrefBinding Binary32 view) args.
Proof.
 intros;rewrite !runtime_load_erasure_equation.
 cbn[runtime_view_layout];destruct(runtime_view_check(FloatingMemrefBinding Binary32 view));[|reflexivity].
 rewrite(ordered_shared_memref_load_context _ _ _ _ _ _ _ H H0);reflexivity.
Qed.
Theorem ordered_global_store_frames_shared : forall iw cfg context memory view args value final id allocation,
 view_space view=GlobalSpace ->memory id=Some allocation ->
 domain_space(allocation_domain allocation)=WorkgroupSpace ->
 eval_memref_store iw cfg context memory view args value=Returned final ->final id=memory id.
Proof.
 intros iw cfg context memory view args value final id allocation Global Shared SharedSpace Store.
 pose proof Store as Original;unfold eval_memref_store in Store.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:Admit;cbn[bind_execution]in Store;try discriminate.
 destruct(admit_descriptor_sound _ _ _ _ Admit)as[_[output[Out[_[Space _]]]]].
 eapply eval_memref_store_frame_other;[exact Original|].
 intro Same;subst id;rewrite Out in Shared;injection Shared as <-;congruence.
Qed.
Print Assumptions ordered_shared_fp32_load_context.
Print Assumptions ordered_global_store_frames_shared.
From Kcert.Spec.ir Require Import StructuredIR FloatingValue.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
Theorem ordered_actual_leaf_transfer : forall iw cfg source_context target_context memory env
 result view_id index view,
 env view_id=Some(FloatingMemrefBinding Binary32 view) ->view_space view=WorkgroupSpace ->
 context_block(execution_access_context source_context)=context_block target_context ->
 instruction_fact iw cfg source_context memory env(LoadInstruction result view_id[index]) ->
 exists args raw,
 lookup_scalars env[index]=Returned args /\floating_raw_valid Binary32 raw /\
 env result=Some(FloatingBinding(FloatBits Binary32 raw)) /\
 eval_runtime_memref_load iw cfg target_context memory(FloatingMemrefBinding Binary32 view)args=
  Returned(FloatingBinding(FloatBits Binary32 raw)).
Proof.
 intros iw cfg source_context target_context memory env result view_id index view View Shared Block Fact.
 destruct Fact as[binding[args[value[Lookup[Indices[Load Bound]]]]]].
 unfold lookup_runtime_view in Lookup;rewrite View in Lookup;injection Lookup as <-.
 destruct(runtime_floating_load_bits _ _ _ _ _ _ _ _ Load)as[raw[Value[Valid _]]];subst value.
 exists args,raw;split;[exact Indices|split;[exact Valid|split;[exact Bound|]]].
 rewrite<-(ordered_shared_fp32_load_context _ _ _ _ _ _ _ Block Shared);exact Load.
Qed.
Print Assumptions ordered_actual_leaf_transfer.
