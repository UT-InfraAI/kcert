(** A single unconditional barrier keeps its control discipline after coalescing. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import FixedViews.
From Kcert.Analyses Require Import collective.SingleBarrierControl coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteProperties.
Import ListNotations.
Lemma coalesced_prepend_single_barrier:forall items operation following tail,
 forallb fixed_views_instruction items=true->single_barrier_prefix operation following tail->
 single_barrier_prefix operation following(coalesced_ir_instructions items tail).
Proof.
 induction items as[|instruction rest IH];intros operation following tail Fixed Spine;[exact Spine|].
 cbn[forallb]in Fixed;apply andb_true_iff in Fixed as[Head Rest].
 change(single_barrier_prefix operation following(RegionDo instruction(coalesced_ir_instructions rest tail))).
 apply SingleBarrierBefore;[exact Head|apply IH;assumption].
Qed.
Theorem coalesced_rewrite_single_barrier:forall operation following region,
 single_barrier_prefix operation following region->fixed_views_region following=true->
 forall groups original scratch setup fresh changed last,
 coalesced_rewrite_region groups original scratch setup fresh region=Some(changed,last)->
 exists next,single_barrier_prefix operation next changed /\fixed_views_region next=true.
Proof.
 intros operation following region Spine;induction Spine as[|instruction region Fixed Before IH];
 intros Following groups original scratch setup fresh changed last Rewrite.
 - cbn[coalesced_rewrite_region coalesced_rewrite_instruction coalesced_scalar_ids forallb]in Rewrite.
   destruct(coalesced_rewrite_region groups original scratch setup fresh following)as[[next final]|]eqn:Tail;[|discriminate].
   inversion Rewrite;subst changed last;exists next;split;[apply SingleBarrierHere|].
   destruct(proj1 coalesced_rewrite_structural_properties _ _ _ _ _ _ _ _ Tail)as[_[_ Preserved]];apply Preserved;exact Following.
 - cbn[coalesced_rewrite_region]in Rewrite.
   destruct(coalesced_rewrite_instruction groups original scratch setup fresh instruction)as[[items next]|]eqn:Head;[|discriminate].
   destruct(coalesced_rewrite_region groups original scratch setup next region)as[[tail final]|]eqn:Tail;[|discriminate].
   inversion Rewrite;subst changed last.
   destruct(IH Following _ _ _ _ _ _ _ Tail)as[after[Spine After]].
   exists after;split;[|exact After];apply coalesced_prepend_single_barrier;[|exact Spine].
   destruct(proj2 coalesced_rewrite_structural_properties _ _ _ _ _ _ _ _ Head)as[_[_ Preserved]];apply Preserved;exact Fixed.
Qed.
Fixpoint coalesced_single_barrier_check region:=match region with
 |RegionEnd _ _=>false
 |RegionDo(BarrierInstruction _[])following=>fixed_views_region following
 |RegionDo instruction following=>fixed_views_instruction instruction&&coalesced_single_barrier_check following
 end.
Theorem coalesced_single_barrier_check_sound:forall region,
 coalesced_single_barrier_check region=true->
 exists operation following,single_barrier_prefix operation following region /\fixed_views_region following=true.
Proof.
 induction region as[kind values|instruction following IH]using structured_region_ind;
 intros Checked;[discriminate|].
 destruct instruction;cbn[coalesced_single_barrier_check]in Checked.
 all:try(solve[apply andb_true_iff in Checked as[Head Tail];destruct(IH Tail)as[barrier[after[Spine Fixed]]];
 exists barrier,after;split;[apply SingleBarrierBefore;assumption|exact Fixed]]).
 destruct operands;cbn[fixed_views_instruction]in Checked;[exists operation,following;split;[apply SingleBarrierHere|exact Checked]|discriminate].
Qed.
