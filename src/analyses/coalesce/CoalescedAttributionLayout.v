(** Checked correspondence of original and enlarged owned word declarations. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding StaticAttributions.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_word_format format:=match format with None|Some Binary32=>true|_=>false end.
Definition coalesced_attribution_proposal groups original:=match attribution_kind_id original,
 attribution_element original,attribution_extents original,attribution_strides original with
 |WorkgroupAttribution,Store32,[extent],[1]=>
 if (attribution_offset original=?0)&&coalesced_word_format(attribution_format original)then
 Some{|attribution_identity:=attribution_identity original;attribution_kind_id:=WorkgroupAttribution;
 attribution_element:=Store32;attribution_format:=attribution_format original;attribution_offset:=0;
 attribution_extents:=[extent*groups];attribution_strides:=[1]|}else None
 |_,_,_,_=>None end.
Definition coalesced_attribution_eq_dec(first second:static_attribution):{first=second}+{first<>second}.
Proof. kdec. Defined.
Definition coalesced_attribution_check groups first second:=match coalesced_attribution_proposal groups first with
 |Some expected=>if coalesced_attribution_eq_dec expected second then true else false|None=>false end.
Fixpoint coalesced_attributions_check groups first second:=match first,second with
 |[],[]=>true|a::rest,b::tail=>coalesced_attribution_check groups a b&&coalesced_attributions_check groups rest tail
 |_,_=>false end.
Theorem coalesced_attribution_check_sound:forall groups first second,
 coalesced_attribution_check groups first second=true->coalesced_attribution_proposal groups first=Some second.
Proof.
 intros groups first second Check;unfold coalesced_attribution_check in Check.
 destruct(coalesced_attribution_proposal groups first)as[expected|]eqn:Proposed;[|discriminate].
 destruct(coalesced_attribution_eq_dec expected second);[subst expected;reflexivity|discriminate].
Qed.
Theorem coalesced_attributions_check_sound:forall groups first second,
 coalesced_attributions_check groups first second=true->
 Forall2(fun original changed=>coalesced_attribution_proposal groups original=Some changed)first second.
Proof.
 intros groups first;induction first as[|head rest IH];intros[|other tail]Check;try discriminate;[constructor|].
 cbn[coalesced_attributions_check]in Check;apply andb_true_iff in Check as[Head Tail].
 constructor;[apply coalesced_attribution_check_sound;exact Head|apply IH;exact Tail].
Qed.
Theorem coalesced_attribution_layout_facts:forall groups original changed,
 coalesced_attribution_proposal groups original=Some changed->exists extent,
 attribution_identity changed=attribution_identity original /\
 attribution_kind_id original=WorkgroupAttribution /\attribution_kind_id changed=WorkgroupAttribution /\
 attribution_element original=Store32 /\attribution_element changed=Store32 /\
 attribution_format changed=attribution_format original /\coalesced_word_format(attribution_format original)=true /\
 attribution_offset original=0 /\attribution_offset changed=0 /\
 attribution_extents original=[extent] /\attribution_extents changed=[extent*groups] /\
 attribution_strides original=[1] /\attribution_strides changed=[1].
Proof.
 intros groups original changed Proposed;unfold coalesced_attribution_proposal in Proposed.
 destruct(attribution_kind_id original)eqn:Kind;[|discriminate].
 destruct(attribution_element original)eqn:Width;try discriminate.
 destruct(attribution_extents original)as[|extent[|extra rest]]eqn:Extents;try discriminate.
 destruct(attribution_strides original)as[|stride tail]eqn:Strides;[discriminate|].
 destruct stride as[|positive|negative];try discriminate.
 destruct positive as[bits|bits|];try discriminate.
 destruct tail;[|discriminate].
 destruct((attribution_offset original=?0)&&coalesced_word_format(attribution_format original))eqn:Checked;[|discriminate].
 apply andb_true_iff in Checked as[Offset Format];apply Z.eqb_eq in Offset.
 inversion Proposed;subst changed;exists extent;repeat split;try reflexivity;assumption.
Qed.
Theorem coalesced_attribution_bytes_scale:forall groups original changed,
 coalesced_attribution_proposal groups original=Some changed->attribution_bytes changed=attribution_bytes original*groups.
Proof.
 intros groups original changed Proposed.
 destruct(coalesced_attribution_layout_facts _ _ _ Proposed)as[extent Facts].
 assert(OldWidth:attribution_element original=Store32)by tauto.
 assert(NewWidth:attribution_element changed=Store32)by tauto.
 assert(OldExtents:attribution_extents original=[extent])by tauto.
 assert(NewExtents:attribution_extents changed=[extent*groups])by tauto.
 unfold attribution_bytes,attribution_elements;rewrite OldWidth,NewWidth,OldExtents,NewExtents;cbn[storage_bytes fold_right];ring.
Qed.
Theorem coalesced_attribution_ids_preserved:forall groups first second,
 coalesced_attributions_check groups first second=true->map attribution_identity first=map attribution_identity second.
Proof.
 intros groups first second Checked;pose proof(coalesced_attributions_check_sound _ _ _ Checked)as Related.
 clear Checked;induction Related;[reflexivity|].
 destruct(coalesced_attribution_layout_facts _ _ _ H)as[extent[Identity Rest]];cbn;rewrite Identity,IHRelated;reflexivity.
Qed.
