(** Finite scalar writer tails keep the actual half SSA, execute exactly one
    literal store, and return through the empty outer branch continuation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence execution.RuntimeResultReadFrames vector.VectorExpandedLanePlan.
Import ListNotations.
Definition scalar_writer_instructionb instruction:=match instruction with ScalarInstruction _ _ _=>true|_=>false end.
Definition scalar_store_following prefix half view indices:=
 fold_right RegionDo(RegionDo(StoreInstruction view half indices)(RegionEnd YieldExit[]))prefix.
Record checked_scalar_store_following (prefix:list structured_instruction)(half view:nat)(indices:list nat):={
 scalar_store_prefix_checked:forallb scalar_writer_instructionb prefix=true;
 scalar_store_half_excluded:result_ids_disjointb[half](runtime_prefix_result_ids prefix)=true
}.
Definition certify_scalar_store_following prefix half view indices:option(checked_scalar_store_following prefix half view indices).
Proof.
 destruct(forallb scalar_writer_instructionb prefix)eqn:Scalar;[|exact None].
 destruct(result_ids_disjointb[half](runtime_prefix_result_ids prefix))eqn:Excluded;[|exact None].
 exact(Some{|scalar_store_prefix_checked:=Scalar;scalar_store_half_excluded:=Excluded|}).
Defined.
Theorem checked_scalar_store_prefix_is_pure:forall prefix half view indices,
 checked_scalar_store_following prefix half view indices->Forall(fun instruction=>pure_prefix_instruction instruction=true)prefix.
Proof.
 intros prefix half view indices checked;apply Forall_forall;intros instruction Member.
 pose proof(scalar_store_prefix_checked _ _ _ _ checked)as Scalar.
 apply forallb_forall with(x:=instruction)in Scalar;[|exact Member].
 destruct instruction;cbn[scalar_writer_instructionb]in Scalar;try discriminate;reflexivity.
Qed.
Theorem checked_scalar_store_half_is_not_rebound:forall prefix half view indices,
 checked_scalar_store_following prefix half view indices->~In half(runtime_prefix_result_ids prefix).
Proof.
 intros;exact(result_ids_disjointb_sound _ _(scalar_store_half_excluded _ _ _ _ H)half ltac:(cbn;auto)).
Qed.
Theorem actual_scalar_store_following_reaches_literal_store:forall prefix half view indices
 (checked:checked_scalar_store_following prefix half view indices)iw cfg context fuel env memory final raw,
 check_execution_context iw context=Returned tt->env half=Some(FloatingBinding(FloatBits Binary16 raw))->
 eval_region_in_context fuel iw cfg context YieldExit[](scalar_store_following prefix half view indices)env memory=Returned([],final)->
 exists local remaining,eval_pure_prefix iw context prefix env=Returned local /\
 local half=Some(FloatingBinding(FloatBits Binary16 raw))/\
 eval_region_in_context remaining iw cfg context YieldExit[]
 (RegionDo(StoreInstruction view half indices)(RegionEnd YieldExit[]))local memory=Returned([],final).
Proof.
 intros prefix half view indices checked iw cfg context fuel env memory final raw Context Half Run.
 destruct(vector_pure_prefix_region_origin prefix iw cfg context fuel
 (RegionDo(StoreInstruction view half indices)(RegionEnd YieldExit[]))env memory final
 (checked_scalar_store_prefix_is_pure _ _ _ _ checked)Context Run)as[local[remaining[Pure Store]]].
 exists local,remaining;split;[exact Pure|];split;[eapply pure_prefix_preserves_existing;eassumption|exact Store].
Qed.
Definition terminal_void_branch_parent env:region_resume:=
 {|resume_exit:=ReturnExit;resume_types:=[];resume_results:=[];resume_region:=RegionEnd ReturnExit[];resume_environment:=env|}.
Definition terminal_void_branch_continuation env:=ResumeBranch(terminal_void_branch_parent env)FinishThread.
Theorem actual_terminal_void_branch_finishes:forall iw cfg context env parent memory,
 check_execution_context iw context=Returned tt->
 thread_execution iw cfg context(ThreadRunning YieldExit[](RegionEnd YieldExit[])env(terminal_void_branch_continuation parent))memory ThreadFinished memory.
Proof.
 intros;apply thread_execution_step with(middle:=ThreadRunning ReturnExit[](RegionEnd ReturnExit[])parent FinishThread)(next_memory:=memory).
 - unfold step_thread;rewrite H;reflexivity.
 - apply thread_execution_once;unfold step_thread;rewrite H;reflexivity.
Qed.
Theorem actual_literal_store_then_outer_return_finishes:forall iw cfg context fuel run half view indices env parent memory final,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view half indices)env memory=Returned(env,final)->
 thread_execution iw cfg context
 (ThreadRunning YieldExit[](RegionDo(StoreInstruction view half indices)(RegionEnd YieldExit[]))env(terminal_void_branch_continuation parent))memory
 ThreadFinished final.
Proof.
 intros;apply thread_execution_step with(middle:=ThreadRunning YieldExit[](RegionEnd YieldExit[])env(terminal_void_branch_continuation parent))(next_memory:=final).
 - rewrite(step_thread_primitive_correspondence iw cfg context YieldExit[](StoreInstruction view half indices)(RegionEnd YieldExit[])env
 (terminal_void_branch_continuation parent)memory fuel run ltac:(reflexivity)H),H0;reflexivity.
 - apply actual_terminal_void_branch_finishes;exact H.
Qed.

Theorem actual_scalar_writer_prefix_reaches_half_store_control:forall prefix half view indices
 (checked:checked_scalar_store_following prefix half view indices)iw cfg context first local memory continuation raw,
 check_execution_context iw context=Returned tt->first half=Some(FloatingBinding(FloatBits Binary16 raw))->
 eval_pure_prefix iw context prefix first=Returned local->
 local half=Some(FloatingBinding(FloatBits Binary16 raw))/\
 thread_execution iw cfg context(ThreadRunning YieldExit[](scalar_store_following prefix half view indices)first continuation)memory
 (ThreadRunning YieldExit[](RegionDo(StoreInstruction view half indices)(RegionEnd YieldExit[]))local continuation)memory.
Proof.
 intros;split;[eapply pure_prefix_preserves_existing;eassumption|].
 eapply pure_prefix_thread_execution;[exact H| |exact H1].
 apply forallb_forall;intros instruction Member.
 pose proof(checked_scalar_store_prefix_is_pure _ _ _ _ checked)as Pure.
 apply Forall_forall with(x:=instruction)in Pure;assumption.
Qed.
Theorem actual_literal_half_store_keeps_environment:forall iw cfg context fuel run half view indices env memory local final,
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view half indices)env memory=Returned(local,final)->local=env.
Proof.
 intros;unfold eval_instruction_in_context in H.
 repeat match type of H with
 |context[bind_execution ?outcome _]=>let value:=fresh "value"in let reason:=fresh "reason"in
 destruct outcome as[value|reason| |reason|reason];cbn[bind_execution]in H;try discriminate end.
 inversion H;reflexivity.
Qed.
