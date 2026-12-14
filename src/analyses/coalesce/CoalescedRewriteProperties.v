(** Syntax construction preserves barrier sites and advances fresh identifiers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import LaunchContext Barrier FixedViews.
From Kcert.Analyses Require Import coalesce.CoalescedIRRewrite.
Import ListNotations.
Lemma coalesced_items_barriers:forall items tail,
 region_barrier_sites(coalesced_ir_instructions items tail)=
 List.concat(map instruction_barrier_sites items)++region_barrier_sites tail.
Proof.
 induction items as[|instruction rest IH];intros;[reflexivity|].
 change(instruction_barrier_sites instruction++region_barrier_sites(coalesced_ir_instructions rest tail)=
 (instruction_barrier_sites instruction++List.concat(map instruction_barrier_sites rest))++region_barrier_sites tail).
 rewrite IH,app_assoc;reflexivity.
Qed.
Lemma coalesced_items_fixed:forall items tail,
 fixed_views_region(coalesced_ir_instructions items tail)=
 forallb fixed_views_instruction items&&fixed_views_region tail.
Proof.
 induction items as[|instruction rest IH];intros;[reflexivity|].
 change(fixed_views_instruction instruction&&fixed_views_region(coalesced_ir_instructions rest tail)=
 (fixed_views_instruction instruction&&forallb fixed_views_instruction rest)&&fixed_views_region tail).
 rewrite IH,andb_assoc;reflexivity.
Qed.
Definition coalesced_region_properties first second fresh last:=
 (fresh<=last)%nat /\region_barrier_sites second=region_barrier_sites first /\
 (fixed_views_region first=true->fixed_views_region second=true).
Definition coalesced_instruction_properties first items fresh last:=
 (fresh<=last)%nat /\List.concat(map instruction_barrier_sites items)=instruction_barrier_sites first /\
 (fixed_views_instruction first=true->forallb fixed_views_instruction items=true).
Theorem coalesced_rewrite_structural_properties:
 (forall region groups original scratch setup fresh changed last,
 coalesced_rewrite_region groups original scratch setup fresh region=Some(changed,last)->
 coalesced_region_properties region changed fresh last) /\
 (forall instruction groups original scratch setup fresh changed last,
 coalesced_rewrite_instruction groups original scratch setup fresh instruction=Some(changed,last)->
 coalesced_instruction_properties instruction changed fresh last).
Proof.
 apply structured_static_ind.
 - intros kind values groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_region]in Rewrite;destruct(coalesced_scalar_ids scratch values);[|discriminate].
   inversion Rewrite;subst;unfold coalesced_region_properties;auto.
 - intros instruction Instruction following Following groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_region]in Rewrite.
   destruct(coalesced_rewrite_instruction groups original scratch setup fresh instruction)as[[items next]|]eqn:Head;[|discriminate].
   destruct(coalesced_rewrite_region groups original scratch setup next following)as[[tail final]|]eqn:Rest;[|discriminate].
   inversion Rewrite;subst changed last.
   destruct(Instruction _ _ _ _ _ _ _ Head)as[First[Barriers Fixed]].
   destruct(Following _ _ _ _ _ _ _ Rest)as[Second[TailBarriers TailFixed]].
   unfold coalesced_region_properties;split;[lia|];split.
   + rewrite coalesced_items_barriers,Barriers,TailBarriers;reflexivity.
   + cbn[fixed_views_region];rewrite coalesced_items_fixed;intros Original.
     apply andb_true_iff in Original as[A B];rewrite(Fixed A),(TailFixed B);reflexivity.
 - intros result operation operands groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros result view indices groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   destruct(coalesced_scratch_id scratch view).
   + destruct indices as[|index[|extra rest]];try discriminate;inversion Rewrite;subst;
     unfold coalesced_instruction_properties;cbn[coalesced_index_instructions map List.concat instruction_barrier_sites forallb fixed_views_instruction];repeat split;auto;lia.
   + inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros view value indices groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   destruct(coalesced_scratch_id scratch view).
   + destruct indices as[|index[|extra rest]];try discriminate;inversion Rewrite;subst;
     unfold coalesced_instruction_properties;cbn[coalesced_index_instructions map List.concat instruction_barrier_sites forallb fixed_views_instruction];repeat split;auto;lia.
   + inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros result view dimension groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros result source ty groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros result source offsets sizes steps ty groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros result operation operands groups original scratch setup fresh changed last Rewrite.
   destruct operands;[|discriminate].
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(identity_declaration_check operation&&coalesced_scalar_ids scratch[result]);[|discriminate].
   destruct(identity_axis operation), (identity_kind operation);inversion Rewrite;subst;
   unfold coalesced_instruction_properties;cbn[map List.concat instruction_barrier_sites forallb fixed_views_instruction];repeat split;auto;lia.
 - intros operation operands groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros condition results types yes Yes no No groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   destruct(coalesced_rewrite_region groups original scratch setup fresh yes)as[[new_yes next]|]eqn:Left;[|discriminate].
   destruct(coalesced_rewrite_region groups original scratch setup next no)as[[new_no final]|]eqn:Right;[|discriminate].
   inversion Rewrite;subst changed last.
   destruct(Yes _ _ _ _ _ _ _ Left)as[First[LeftBarriers LeftFixed]].
   destruct(No _ _ _ _ _ _ _ Right)as[Second[RightBarriers RightFixed]].
   unfold coalesced_instruction_properties;split;[lia|];split.
   + cbn[map List.concat instruction_barrier_sites];rewrite LeftBarriers,RightBarriers,app_nil_r;reflexivity.
   + cbn[fixed_views_instruction forallb];intros Original;apply andb_true_iff in Original as[A B];rewrite(LeftFixed A),(RightFixed B);reflexivity.
 - intros lower upper step induction arguments initial results types body Body groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   destruct(coalesced_rewrite_region groups original scratch setup fresh body)as[[new_body final]|]eqn:Local;[|discriminate].
   inversion Rewrite;subst changed last.
   destruct(Body _ _ _ _ _ _ _ Local)as[Count[Barriers Fixed]].
   unfold coalesced_instruction_properties;split;[exact Count|];split.
   + cbn[map List.concat instruction_barrier_sites];rewrite Barriers,app_nil_r;reflexivity.
   + cbn[fixed_views_instruction forallb];intros Original;rewrite(Fixed Original);reflexivity.
 - intros result operation operands groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;destruct(coalesced_scalar_ids scratch _);[|discriminate].
   inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
 - intros name groups original scratch setup fresh changed last Rewrite.
   cbn[coalesced_rewrite_instruction]in Rewrite;inversion Rewrite;subst;unfold coalesced_instruction_properties;cbn;auto.
Qed.
