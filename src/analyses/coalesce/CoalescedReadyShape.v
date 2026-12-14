(** Checked rewrites retain ordinary heads and exact root-barrier heads. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ScalarOps StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep.
From Kcert.Analyses Require Import coalesce.CoalescedIRRewrite coalesce.CoalescedRewriteInversion coalesce.CoalescedAnnotatedControl coalesce.CoalescedCollectiveOrdinary.
Import ListNotations.
Definition coalesced_ordinary_instruction instruction:=match instruction with BarrierInstruction _ _=>False|_=>True end.
Lemma coalesced_rewrite_ordinary_head:forall groups original roots setup fresh instruction items next,
 coalesced_ordinary_instruction instruction->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->
 exists head tail,items=head::tail /\coalesced_ordinary_instruction head.
Proof.
 intros groups original roots setup fresh instruction items next Ordinary Rewrite;destruct instruction;
 cbn[coalesced_ordinary_instruction]in Ordinary;try contradiction;cbn[coalesced_rewrite_instruction]in Rewrite.
 all:repeat match type of Rewrite with
 |context[if ?test then _ else _]=>destruct test;try discriminate
 |context[match coalesced_rewrite_region ?a ?b ?c ?d ?e ?f with _=>_ end]=>let region:=fresh "region" in let last:=fresh "counter" in destruct(coalesced_rewrite_region a b c d e f)as[[region last]|];[|discriminate]
 end.
 all:try(destruct indices as[|index[|extra rem]];try discriminate).
 all:try(destruct operands;[|discriminate];destruct(identity_axis operation),(identity_kind operation)).
 all:repeat match type of Rewrite with context[if ?test then _ else _]=>destruct test;try discriminate end.
 all:try(destruct(identity_axis operation),(identity_kind operation)).
 all:inversion Rewrite;do 2 eexists;split;[reflexivity|exact I].
Qed.
Theorem coalesced_ready_nonbarrier:forall groups original physical setup roots source_entry parent_entry first second,
 coalesced_ready_controls groups original physical setup roots source_entry parent_entry first second->
 coalesced_nonbarrier_control first->coalesced_nonbarrier_control second.
Proof.
 intros groups original physical setup roots source_entry parent_entry first second Related Ordinary;inversion Related;subst;[exact I|].
 destruct first0 as[kind values|instruction following].
 - destruct H as[last[Rewrite Bound]].
   destruct(coalesced_rewrite_end_shape _ _ _ _ _ _ _ _ _ Rewrite)as[Safe[Changed Last]];subst second0;exact I.
 - destruct H as[last[Rewrite Bound]].
   destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[next_fresh[tail[Head[Tail Changed]]]]].
   destruct(coalesced_rewrite_ordinary_head _ _ _ _ _ _ _ _ Ordinary Head)as[head[remaining[Items Header]]].
   subst items second0;cbn[coalesced_ir_instructions fold_right];destruct head;cbn[coalesced_ordinary_instruction]in Header;try contradiction;exact I.
Qed.

Lemma coalesced_control_head_cases:forall control,
 coalesced_nonbarrier_control control \/exists expected types operation operands following env rest,
 control=ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)env rest.
Proof.
 intros[expected types region env rest|];[destruct region as[kind values|instruction following];[|destruct instruction]|];try(solve[left;exact I]).
 right;do 7 eexists;reflexivity.
Qed.
