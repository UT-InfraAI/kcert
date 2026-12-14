(** The existing rewrite guards establish the reserved-root view discipline. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import FixedViews.
From Kcert.Analyses Require Import coalesce.CoalescedIRRewrite coalesce.CoalescedBarrierSpine collective.SingleBarrierControl.
From Kcert.Analyses Require Import memory.RootViewProvenance.
Import ListNotations.
Lemma coalesced_empty_root_ids:forall ids,coalesced_scalar_ids[]ids=true.
Proof. induction ids;cbn[coalesced_scalar_ids coalesced_scratch_id forallb existsb];assumption||reflexivity. Qed.
Theorem coalesced_fixed_views_root_free:
 (forall region,fixed_views_region region=true->root_fixed_views_region[]region=true) /\
 (forall instruction,fixed_views_instruction instruction=true->root_fixed_views_instruction[]instruction=true).
Proof.
 apply structured_static_ind;intros;cbn[fixed_views_region fixed_views_instruction]in *;
 cbn[root_fixed_views_region root_fixed_views_instruction];try reflexivity;try discriminate.
 - apply coalesced_empty_root_ids.
 - apply andb_true_iff in H1 as[Head Tail];rewrite(H Head),(H0 Tail);reflexivity.
 - apply andb_true_iff in H1 as[Yes No];rewrite(H Yes),(H0 No);reflexivity.
 - rewrite coalesced_empty_root_ids,(H H0);reflexivity.
Qed.
Theorem coalesced_rewrite_root_view_safety:
 (forall region groups original roots setup fresh changed last,
 coalesced_rewrite_region groups original roots setup fresh region=Some(changed,last)->
 root_fixed_views_region[]region=true->root_fixed_views_region roots region=true) /\
 (forall instruction groups original roots setup fresh changed last,
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(changed,last)->
 root_fixed_views_instruction[]instruction=true->root_fixed_views_instruction roots instruction=true).
Proof.
 apply structured_static_ind.
 - intros kind values groups original roots setup fresh changed last Rewrite Free.
   cbn[coalesced_rewrite_region]in Rewrite;destruct(coalesced_scalar_ids roots values)eqn:Safe;[exact Safe|discriminate].
 - intros instruction Instruction following Following groups original roots setup fresh changed last Rewrite Free.
   cbn[coalesced_rewrite_region]in Rewrite.
   destruct(coalesced_rewrite_instruction groups original roots setup fresh instruction)as[[items next]|]eqn:Head;[|discriminate].
   destruct(coalesced_rewrite_region groups original roots setup next following)as[[tail final]|]eqn:Rest;[|discriminate].
   cbn[root_fixed_views_region]in Free|-*;apply andb_true_iff in Free as[HeadFree TailFree].
   rewrite(Instruction _ _ _ _ _ _ _ Head HeadFree),(Following _ _ _ _ _ _ _ Rest TailFree);reflexivity.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros;discriminate.
 - intros;discriminate.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros condition results types yes Yes no No groups original roots setup fresh changed last Rewrite Free.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids roots _);[|discriminate].
   destruct(coalesced_rewrite_region groups original roots setup fresh yes)as[[new_yes next]|]eqn:Left;[|discriminate].
   destruct(coalesced_rewrite_region groups original roots setup next no)as[[new_no final]|]eqn:Right;[|discriminate].
   cbn[root_fixed_views_instruction]in Free|-*;apply andb_true_iff in Free as[LeftFree RightFree].
   rewrite(Yes _ _ _ _ _ _ _ Left LeftFree),(No _ _ _ _ _ _ _ Right RightFree);reflexivity.
 - intros lower upper step induction arguments initial results types body Body groups original roots setup fresh changed last Rewrite Free.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate].
   destruct(coalesced_rewrite_region groups original roots setup fresh body)as[[new_body final]|]eqn:Local;[|discriminate].
   cbn[root_fixed_views_instruction]in Free|-*;apply andb_true_iff in Free as[InitialFree BodyFree].
   rewrite(Body _ _ _ _ _ _ _ Local BodyFree).
   assert(Initial:coalesced_scalar_ids roots initial=true).
   { unfold coalesced_scalar_ids in Safe|-*;rewrite !forallb_app in Safe;repeat rewrite andb_true_iff in Safe;tauto. }
   rewrite Initial;reflexivity.
 - intros;reflexivity.
 - intros;reflexivity.
Qed.
Theorem coalesced_single_barrier_root_view_safety:forall region groups original roots setup fresh changed last,
 coalesced_single_barrier_check region=true->
 coalesced_rewrite_region groups original roots setup fresh region=Some(changed,last)->
 root_fixed_views_region roots region=true.
Proof.
 intros region groups original roots setup fresh changed last Barrier Rewrite.
 destruct(coalesced_single_barrier_check_sound _ Barrier)as[operation[following[Spine Fixed]]].
 apply(proj1 coalesced_rewrite_root_view_safety _ _ _ _ _ _ _ _ Rewrite).
 clear Barrier Rewrite;induction Spine.
 - cbn[root_fixed_views_region root_fixed_views_instruction];apply(proj1 coalesced_fixed_views_root_free);exact Fixed.
 - cbn[root_fixed_views_region];rewrite(proj2 coalesced_fixed_views_root_free _ H),IHSpine;reflexivity.
Qed.
