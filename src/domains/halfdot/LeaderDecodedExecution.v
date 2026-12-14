(** Successful decoded generated instructions supply the actual published leader step. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeMemory RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution halfdot.GuardedHalfDotTailExecution halfdot.HalfDotExecution.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax.
From Kcert.Domains.halfdot Require Import LeaderReadSequence.
Import ListNotations.
Open Scope Z_scope.
Lemma leader_lookup_index : forall env id index args,
 env id=Some(ScalarBinding(Bits Index index))->lookup_scalars env[id]=Returned args ->args=[Bits Index index].
Proof. intros;cbn[lookup_scalars]in H0;rewrite H in H0;cbn[bind_execution]in H0;inversion H0;reflexivity. Qed.
Theorem leader_decoded_sequence_step : forall iw cfg owner memory ids env local partial_view flag_view extent index partial flag initial valid result next_flag,
 dense_owned_word_access iw cfg owner memory partial_view extent ->dense_owned_word_access iw cfg owner memory flag_view extent ->
 0<=index<extent ->leader_published_slot iw cfg memory partial_view flag_view index partial flag ->
 env(leader_partial_view_id ids)=Some(FloatingMemrefBinding Binary32 partial_view)->
 env(leader_flag_view_id ids)=Some(MemrefBinding flag_view)->
 env(leader_index_id ids)=Some(ScalarBinding(Bits Index index))->
 env(leader_sum_carry_id ids)=Some initial ->env(leader_valid_carry_id ids)=Some(leader_flag_binding valid)->
 actual_read_compute_sequence iw cfg owner memory(leader_region_instructions ids)env local ->
 local(leader_next_sum_id ids)=Some result ->local(leader_next_valid_id ids)=Some next_flag ->
 next_flag=leader_flag_binding(valid&&flag) /\
 published_leader_step iw cfg owner memory partial_view flag_view index initial valid=
 Returned([result;leader_flag_binding(valid&&flag)],memory).
Proof.
 intros iw cfg owner memory ids env local partial_view flag_view extent index partial flag initial valid result next_flag
 PA FA Range Slot PartialView FlagView IndexValue Initial Valid Sequence Result Flag.
 destruct(leader_published_exact_pair_read _ _ _ _ _ _ _ _ _ _ PA FA Range Slot)as(pe&fe&Partial&FlagRead&Fields).
 pose proof(traced_runtime_load_result _ _ _ _ _ _ _ _ Partial)as ErasedPartial.
 pose proof(traced_runtime_load_result _ _ _ _ _ _ _ _ FlagRead)as ErasedFlag.
 unfold leader_region_instructions in Sequence.
 inversion Sequence as[|? ? ? ? ? e1 ? s1 a1 v1 View1 L1 Read1 B1 S1| |];subst.
 inversion S1 as[|? ? ? ? ? e2 ? s2 a2 v2 View2 L2 Read2 B2 S2| |];subst.
 inversion S2 as[| |? ? ? ? ? e3 ? a3 v3 L3 V3 B3 S3|];subst.
 inversion S3 as[| | |? ? ? ? ? e4 ? a4 v4 L4 V4 B4 S4];subst.
 inversion S4;subst.
 unfold lookup_runtime_view in View1;rewrite PartialView in View1;inversion View1;subst s1.
 pose proof(leader_lookup_index _ _ _ _ IndexValue L1)as Args1;subst a1.
 rewrite ErasedPartial in Read1;inversion Read1;subst v1.
 assert(FlagView1:e1(leader_flag_view_id ids)=Some(MemrefBinding flag_view))by guard_known.
 unfold lookup_runtime_view in View2;rewrite FlagView1 in View2;inversion View2;subst s2.
 assert(Index1:e1(leader_index_id ids)=Some(ScalarBinding(Bits Index index)))by guard_known.
 pose proof(leader_lookup_index _ _ _ _ Index1 L2)as Args2;subst a2.
 rewrite ErasedFlag in Read2;inversion Read2;subst v2.
 assert(Valid2:e2(leader_valid_carry_id ids)=Some(leader_flag_binding valid))by guard_known.
 pose proof(bind_fresh_lookup _ _ _ _ B2)as LoadedFlag.
 unfold leader_flag_binding in Valid2,LoadedFlag.
 pose proof(lookup_two_scalars_known _ _ _ _ _ _ Valid2 LoadedFlag L3)as Args3;subst a3.
 rewrite leader_flag_and_exact in V3;inversion V3;subst v3.
 assert(Initial3:e3(leader_sum_carry_id ids)=Some initial)by guard_known.
 assert(Partial3:e3(leader_loaded_partial_id ids)=Some partial)by guard_known.
 pose proof(lookup_two_known _ _ _ _ _ _ Initial3 Partial3 L4)as Args4;subst a4.
 pose proof(bind_fresh_lookup _ _ _ _ B4)as Next;rewrite Next in Result;inversion Result;subst v4.
 assert(FinalFlag:local(leader_next_valid_id ids)=Some(leader_flag_binding(valid&&flag)))by guard_known.
 rewrite FinalFlag in Flag;inversion Flag;subst next_flag;split;[reflexivity|].
 eapply actual_published_leader_step_exact;eassumption.
Qed.
Theorem leader_decoded_region_step : forall iw cfg context fuel memory ids env partial_view flag_view extent index partial flag initial valid values final,
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 0<=index<extent ->leader_published_slot iw cfg memory partial_view flag_view index partial flag ->
 env(leader_partial_view_id ids)=Some(FloatingMemrefBinding Binary32 partial_view)->
 env(leader_flag_view_id ids)=Some(MemrefBinding flag_view)->
 env(leader_index_id ids)=Some(ScalarBinding(Bits Index index))->
 env(leader_sum_carry_id ids)=Some initial ->env(leader_valid_carry_id ids)=Some(leader_flag_binding valid)->
 eval_region_in_context fuel iw cfg context YieldExit leader_region_types(leader_decoded_region ids)env memory=Returned(values,final)->
 exists result,values=[result;leader_flag_binding(valid&&flag)] /\final=memory /\
 published_leader_step iw cfg(execution_access_context context)memory partial_view flag_view index initial valid=
 Returned([result;leader_flag_binding(valid&&flag)],memory).
Proof.
 intros iw cfg context fuel memory ids env partial_view flag_view extent index partial flag initial valid values final
 PA FA Range Slot PartialView FlagView IndexValue Initial Valid Execute.
 unfold leader_decoded_region in Execute.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Execute)as(remaining&local&state&Prefix&Yield).
 destruct(actual_read_compute_prefix_sequence(leader_region_instructions ids)_ _ _ _ _ _ _ _ _ ltac:(reflexivity)Prefix)as[Sequence ->].
 destruct(yield_two_returned _ _ _ _ _ _ _ _ _ _ _ Yield)as(result&flag_value&Result&Flag&Values&Memory).
 destruct(leader_decoded_sequence_step iw cfg(execution_access_context context)memory ids env local partial_view flag_view extent index partial flag initial valid result flag_value
 PA FA Range Slot PartialView FlagView IndexValue Initial Valid Sequence Result Flag)as[FlagValue Step].
 subst flag_value;exists result;repeat split;assumption.
Qed.
