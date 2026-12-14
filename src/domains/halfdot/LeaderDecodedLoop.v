(** Complete generated leader For consumes the exact compiler-owned publication list. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.StructuredBindingFrame execution.RuntimeResultReadFrames halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax.
From Kcert.Domains.halfdot Require Import LeaderDecodedExecution.
Import ListNotations.
Open Scope Z_scope.
Fixpoint leader_slots_from iw cfg memory partial_view flag_view index(published:list(runtime_binding*bool)) :=
 match published with []=>True|(partial,flag)::rest=>
 leader_published_slot iw cfg memory partial_view flag_view index partial flag /\
 leader_slots_from iw cfg memory partial_view flag_view(index+1)rest end.
Lemma leader_checked_result : forall iw outcome values memory,
 check_runtime_region_result iw leader_region_types outcome=Returned(values,memory)->outcome=Returned(values,memory).
Proof.
 intros iw outcome values memory Checked;destruct outcome as[[bindings state]|reason| |reason|reason];
 unfold check_runtime_region_result,check_typed_region_result in Checked;cbn[bind_execution]in Checked;try discriminate.
 destruct(runtime_arguments_check iw leader_region_types bindings);[|discriminate].
 inversion Checked;reflexivity.
Qed.
Definition leader_decoded_loop_body fuel iw cfg context parent ids :=
 fun index carried memory=>bind_execution
 (bind_runtime_values parent[leader_index_id ids;leader_sum_carry_id ids;leader_valid_carry_id ids]
 (ScalarBinding(make_bits iw Index index)::carried))
 (fun local=>eval_region_in_context fuel iw cfg context YieldExit leader_region_types(leader_decoded_region ids)local memory).
Theorem leader_decoded_loop_body_step : forall body_fuel iw cfg context parent ids memory partial_view flag_view extent index partial flag initial valid values final,
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 0<=index<extent ->extent<=scalar_modulus iw Index ->
 leader_published_slot iw cfg memory partial_view flag_view index partial flag ->
 parent(leader_partial_view_id ids)=Some(FloatingMemrefBinding Binary32 partial_view)->
 parent(leader_flag_view_id ids)=Some(MemrefBinding flag_view)->
 leader_decoded_loop_body body_fuel iw cfg context parent ids index[initial;leader_flag_binding valid]memory=Returned(values,final)->
 exists result,values=[result;leader_flag_binding(valid&&flag)] /\final=memory /\
 published_leader_step iw cfg(execution_access_context context)memory partial_view flag_view index initial valid=
 Returned([result;leader_flag_binding(valid&&flag)],memory).
Proof.
 intros body_fuel iw cfg context parent ids memory partial_view flag_view extent index partial flag initial valid values final
 PA FA Range Extent Slot PartialView FlagView Body;unfold leader_decoded_loop_body in Body.
 destruct(bind_runtime_values parent[leader_index_id ids;leader_sum_carry_id ids;leader_valid_carry_id ids]
 [ScalarBinding(make_bits iw Index index);initial;leader_flag_binding valid])as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Body;try discriminate.
 destruct(guarded_half_dot_bound_seeds _ _ _ _ _ _ _ _ _ Bind)as[Carry Valid].
 assert(Index:local(leader_index_id ids)=Some(ScalarBinding(Bits Index index))).
 { pose proof(bind_runtime_head_lookup _ _ _ _ _ _ Bind)as Head.
   unfold make_bits in Head;rewrite normalize_bits_small in Head by lia;exact Head. }
 assert(PV:local(leader_partial_view_id ids)=Some(FloatingMemrefBinding Binary32 partial_view))
 by(eapply bind_runtime_values_preserves_existing;[exact Bind|exact PartialView]).
 assert(FV:local(leader_flag_view_id ids)=Some(MemrefBinding flag_view))
 by(eapply bind_runtime_values_preserves_existing;[exact Bind|exact FlagView]).
 eapply leader_decoded_region_step;eassumption.
Qed.
Theorem actual_runtime_leader_complete_trace : forall published body_fuel loop_fuel iw cfg context parent ids memory partial_view flag_view extent index initial valid values final,
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->
 0<=index ->index+Z.of_nat(length published)<=extent ->extent<=scalar_modulus iw Index ->
 leader_slots_from iw cfg memory partial_view flag_view index published ->
 parent(leader_partial_view_id ids)=Some(FloatingMemrefBinding Binary32 partial_view)->
 parent(leader_flag_view_id ids)=Some(MemrefBinding flag_view)->
 run_runtime_for loop_fuel iw leader_region_types(leader_decoded_loop_body body_fuel iw cfg context parent ids)
 index(index+Z.of_nat(length published))1[initial;leader_flag_binding valid]memory=Returned(values,final)->
 exists result flag,values=[result;leader_flag_binding flag] /\final=memory /\
 published_leader_fold_trace iw cfg(execution_access_context context)memory partial_view flag_view extent index initial valid published result flag.
Proof.
 induction published as[|[partial slot_flag]rest IH];intros body_fuel loop_fuel iw cfg context parent ids memory partial_view flag_view extent index initial valid values final
 PA FA Nonnegative Bounded Extent Slots PV FV Run.
 - cbn[length]in Run;rewrite Z.add_0_r in Run.
   unfold run_runtime_for in Run;destruct loop_fuel;cbn[run_typed_for]in Run;rewrite Z.ltb_irrefl in Run;
   inversion Run;subst;exists initial,valid;repeat split;try reflexivity;constructor.
 - cbn[length]in Run;rewrite Nat2Z.inj_succ in Run.
   replace(Z.succ(Z.of_nat(length rest)))with(Z.of_nat(length rest)+1)in Run by lia.
   assert(Active:index<?index+(Z.of_nat(length rest)+1)=true)by(apply Z.ltb_lt;lia).
   unfold run_runtime_for in Run;destruct loop_fuel as[|fuel];cbn[run_typed_for]in Run;rewrite Active in Run;[discriminate|].
   destruct(signed_index_rangeb iw(index+1));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check iw leader_region_types)
   (leader_decoded_loop_body body_fuel iw cfg context parent ids index[initial;leader_flag_binding valid]memory))
   as[[carried state]|reason| |reason|reason]eqn:Iteration;cbn[bind_execution]in Run;try discriminate.
   pose proof(leader_checked_result _ _ _ _ Iteration)as Body.
   cbn[leader_slots_from]in Slots;destruct Slots as[Slot Remaining].
   assert(Range:0<=index<extent)by(cbn[length]in Bounded;rewrite Nat2Z.inj_succ in Bounded;lia).
   destruct(leader_decoded_loop_body_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA Range Extent Slot PV FV Body)
   as(next&Values&Memory&Step);subst carried state.
   change(run_runtime_for fuel iw leader_region_types(leader_decoded_loop_body body_fuel iw cfg context parent ids)
   (index+1)(index+(Z.of_nat(length rest)+1))1[next;leader_flag_binding(valid&&slot_flag)]memory=Returned(values,final))in Run.
   replace(index+(Z.of_nat(length rest)+1))with(index+1+Z.of_nat(length rest))in Run by ring.
   destruct(IH body_fuel fuel iw cfg context parent ids memory partial_view flag_view extent(index+1)next(valid&&slot_flag)values final
   PA FA ltac:(lia) ltac:(cbn[length]in Bounded;rewrite Nat2Z.inj_succ in Bounded;lia) Extent Remaining PV FV Run)
   as(result&flag&Returned&Final&Following).
   exists result,flag;repeat split;try assumption;econstructor;eassumption.
Qed.
