(** Exact rewrite shapes for the structured simulation zipper. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence mapping.RectangularPrefixBindings coalesce.CoalescedIRRewrite.
Import ListNotations.
Theorem coalesced_rewrite_end_shape:forall groups original roots setup fresh kind values changed last,
 coalesced_rewrite_region groups original roots setup fresh(RegionEnd kind values)=Some(changed,last)->
 coalesced_scalar_ids roots values=true /\changed=RegionEnd kind values /\last=fresh.
Proof.
 intros groups original roots setup fresh kind values changed last Rewrite;cbn[coalesced_rewrite_region]in Rewrite.
 destruct(coalesced_scalar_ids roots values)eqn:Safe;[inversion Rewrite;auto|discriminate].
Qed.
Theorem coalesced_rewrite_do_shape:forall groups original roots setup fresh instruction following changed last,
 coalesced_rewrite_region groups original roots setup fresh(RegionDo instruction following)=Some(changed,last)->
 exists items next tail,coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next) /\
 coalesced_rewrite_region groups original roots setup next following=Some(tail,last) /\changed=coalesced_ir_instructions items tail.
Proof.
 intros groups original roots setup fresh instruction following changed last Rewrite;cbn[coalesced_rewrite_region]in Rewrite.
 destruct(coalesced_rewrite_instruction groups original roots setup fresh instruction)as[[items next]|]eqn:Head;[|discriminate].
 destruct(coalesced_rewrite_region groups original roots setup next following)as[[tail final]|]eqn:Tail;[|discriminate].
 inversion Rewrite;subst changed last;exists items,next,tail;auto.
Qed.
Theorem coalesced_rewrite_if_shape:forall groups original roots setup fresh condition results types yes no items last,
 coalesced_rewrite_instruction groups original roots setup fresh(IfInstruction condition results types yes no)=Some(items,last)->
 coalesced_scalar_ids roots(condition::results)=true /\exists changed_yes next changed_no,
 coalesced_rewrite_region groups original roots setup fresh yes=Some(changed_yes,next) /\
 coalesced_rewrite_region groups original roots setup next no=Some(changed_no,last) /\
 items=[IfInstruction condition results types changed_yes changed_no].
Proof.
 intros groups original roots setup fresh condition results types yes no items last Rewrite;cbn[coalesced_rewrite_instruction]in Rewrite.
 destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate].
 destruct(coalesced_rewrite_region groups original roots setup fresh yes)as[[changed_yes next]|]eqn:Yes;[|discriminate].
 destruct(coalesced_rewrite_region groups original roots setup next no)as[[changed_no final]|]eqn:No;[|discriminate].
 inversion Rewrite;subst items last;split;[reflexivity|];exists changed_yes,next,changed_no;auto.
Qed.
Theorem coalesced_rewrite_for_shape:forall groups original roots setup fresh lower upper step induction arguments initial results types body items last,
 coalesced_rewrite_instruction groups original roots setup fresh(ForInstruction lower upper step induction arguments initial results types body)=Some(items,last)->
 coalesced_scalar_ids roots([lower;upper;step;induction]++arguments++initial++results)=true /\exists changed,
 coalesced_rewrite_region groups original roots setup fresh body=Some(changed,last) /\
 items=[ForInstruction lower upper step induction arguments initial results types changed].
Proof.
 intros groups original roots setup fresh lower upper step induction arguments initial results types body items last Rewrite;cbn[coalesced_rewrite_instruction]in Rewrite.
 destruct(coalesced_scalar_ids roots _)eqn:Safe;[|discriminate].
 destruct(coalesced_rewrite_region groups original roots setup fresh body)as[[changed final]|]eqn:Body;[|discriminate].
 inversion Rewrite;subst items last;split;[reflexivity|];exists changed;auto.
Qed.
Theorem coalesced_primitive_expansion_shape:forall groups original roots setup fresh instruction items next,
 primitive_instruction instruction=true->coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->
 exists prefix final,items=prefix++[final] /\forallb pure_prefix_instruction prefix=true /\
 primitive_instruction final=true /\forallb(fresh_pure_instructionb fresh)prefix=true /\
 next=(fresh+List.length prefix)%nat /\(fresh<=next<=fresh+2)%nat.
Proof.
 intros groups original roots setup fresh instruction items next Primitive Rewrite.
 destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
 cbn[coalesced_rewrite_instruction]in Rewrite.
 all:repeat match type of Rewrite with
 |context[if ?test then _ else _]=>destruct test eqn:?;[|discriminate]
 end.
 all:try(destruct(coalesced_scratch_id roots view);[destruct indices as[|index[|extra rest]];try discriminate|]).
 all:try(destruct operands as[|operand operands];[|discriminate];
 destruct(identity_axis operation), (identity_kind operation)).
 all:inversion Rewrite;subst items next;cbn[coalesced_index_instructions].
 all:try(solve[exists[];eexists;repeat split;try reflexivity;cbn[length];lia]).
 all:match goal with
 | |-exists prefix final,[?a;?b;?c]=prefix++[final] /\_=>exists[a;b],c;cbn[length forallb fresh_pure_instructionb pure_instruction_result generated_identity_instruction];repeat rewrite andb_true_iff;repeat split;try reflexivity;try(apply Nat.leb_le;lia);lia
 end.
Qed.
