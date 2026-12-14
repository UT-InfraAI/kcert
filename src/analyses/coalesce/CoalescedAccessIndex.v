(** Exact address macros for interleaved 32-bit scratch slices. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport memory.BoundedIndexArithmetic coalesce.CoalescedBlockLayout coalesce.CoalescedIndexArithmetic coalesce.CoalescedSetup coalesce.CoalescedIdentityTransport coalesce.CoalescedIRRewrite.
Import ListNotations.
Open Scope Z_scope.
Theorem coalesced_access_arithmetic_exact:forall iw groups extent slot index,
 0<groups->0<=slot<groups->0<=index<extent->extent*groups<scalar_half iw Index->
 eval_scalar iw(unsigned_index_binary_operation Mul)[Bits Index index;Bits Index groups]=Returned(Bits Index(index*groups)) /\
 eval_scalar iw(unsigned_index_binary_operation Add)[Bits Index(index*groups);Bits Index slot]=Returned(Bits Index(coalesced_word groups slot index)).
Proof.
 intros iw groups extent slot index Groups Slot Range Headroom;unfold coalesced_word.
 split;apply coalesced_index_binary_exact;try tauto;cbn;try nia.
 intros[Impossible|Impossible];discriminate.
Qed.
Theorem coalesced_access_index_total:forall iw context groups extent slot index setup fresh id observations env,
 check_execution_context iw context=Returned tt->
 0<groups->0<=slot<groups->0<=index<extent->extent*groups<scalar_half iw Index->
 (setup+3<=fresh)%nat->(forall observed,In observed observations->(observed<fresh)%nat)->
 (forall next,(fresh<=next)%nat->env next=None)->
 env id=Some(ScalarBinding(Bits Index index))->env setup=Some(ScalarBinding(Bits Index groups))->
 env(setup+2)%nat=Some(ScalarBinding(Bits Index slot))->
 exists after,eval_pure_prefix iw context(coalesced_index_instructions setup fresh id)env=Returned after /\
 after(fresh+1)%nat=Some(ScalarBinding(Bits Index(coalesced_word groups slot index))) /\
 environments_agree_on observations env after /\(forall next,(fresh+2<=next)%nat->after next=None).
Proof.
 intros iw context groups extent slot index setup fresh id observations env Context Groups Slot Range Headroom
 SetupBelow ObservationsBelow Absent IndexKnown Group SlotValue.
 destruct(coalesced_access_arithmetic_exact _ _ _ _ _ Groups Slot Range Headroom)as[Multiply AddExecute].
 destruct(coalesced_bind_available env fresh(ScalarBinding(Bits Index(index*groups)))(Absent fresh ltac:(lia)))as[first Product].
 assert(Fresh:first(fresh+1)%nat=None).
 { rewrite(bind_fresh_frame _ _ _ _ _ Product)by lia;apply Absent;lia. }
 destruct(coalesced_bind_available first(fresh+1)%nat(ScalarBinding(Bits Index(coalesced_word groups slot index)))Fresh)as[after Word].
 assert(ProductValue:first fresh=Some(ScalarBinding(Bits Index(index*groups)))).
 { eapply bind_fresh_lookup;exact Product. }
 assert(FirstSlot:first(setup+2)%nat=Some(ScalarBinding(Bits Index slot))).
 { rewrite(bind_fresh_frame _ _ _ _ _ Product)by lia;exact SlotValue. }
 exists after;split.
 - cbn[coalesced_index_instructions eval_pure_prefix].
   rewrite(coalesced_known_binary_pure _ _ _ _ _ _ _ _ _ _ Context IndexKnown Group Multiply),Product;cbn[bind_execution eval_pure_prefix].
   rewrite(coalesced_known_binary_pure _ _ _ _ _ _ _ _ _ _ Context ProductValue FirstSlot AddExecute),Word;reflexivity.
 - split;[eapply bind_fresh_lookup;exact Word|];split.
   + intros observed Member;symmetry;rewrite(bind_fresh_frame _ _ _ _ _ Word)by(pose proof(ObservationsBelow observed Member);lia).
     rewrite(bind_fresh_frame _ _ _ _ _ Product)by(pose proof(ObservationsBelow observed Member);lia);reflexivity.
   + intros next Bound;rewrite(bind_fresh_frame _ _ _ _ _ Word)by lia;
     rewrite(bind_fresh_frame _ _ _ _ _ Product)by lia;apply Absent;lia.
Qed.
