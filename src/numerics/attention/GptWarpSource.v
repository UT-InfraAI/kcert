(** Relate the native source machine's actual memory-addressed scalar and
    packet lane folds to the columns used by the 512-key numerical proof. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingValue FloatingOps FloatingSoftware.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection PolicySoftmaxWords.
From Kcert.Analyses.warprow Require Import WarpRowPacketOwnership WarpRowPacketWord WarpRowPacketFold
 WarpRowSingleFold WarpRowTail.
From Kcert.Analyses.warpfold Require Import WarpFoldValues.
From Kcert.Numerics.attention Require Import WarpSoftmax512.
Import ListNotations.
Open Scope nat_scope.

Definition gpt512_packet_offsets p lane :=
 flat_map (fun step=>map (fun c=>(Z.of_nat step*Z.of_nat (32*p)+c)%Z) (wrp_word_columns p lane))
  (seq 0 (16/p)).
Definition gpt512_lane_offsets p l := map (fun i=>Z.of_nat (wrp_column 32 p l i)) (seq 0 16).
Lemma gpt512_packet_offsets_exact : forall p lane,p=1 \/ p=4 -> lane<32 ->
 gpt512_packet_offsets p lane=gpt512_lane_offsets p lane.
Proof.
 intros p l P L.
 let ok:=constr:(fun x y=>if list_eq_dec Z.eq_dec (gpt512_packet_offsets x y) (gpt512_lane_offsets x y)
   then true else false) in
 assert (B:forallb (ok p) (seq 0 32)=true) by (destruct P as [P|P];subst;vm_compute;reflexivity).
 apply forallb_forall with (x:=l) in B;[|apply in_seq;lia].
 destruct (list_eq_dec Z.eq_dec (gpt512_packet_offsets p l) (gpt512_lane_offsets p l));congruence.
Qed.

Lemma gpt512_fold_map : forall (A B C:Type) (f:C->B->C) (g:A->B) xs z,
 fold_left f (map g xs) z=fold_left (fun a i=>f a (g i)) xs z.
Proof. intros A B C f g xs;induction xs;intros;cbn;auto. Qed.
Lemma gpt512_fold_steps : forall (A C:Type) (f g:C->A->C) xs,
 (forall i,In i xs -> forall a,f a i=g a i) -> forall z,fold_left f xs z=fold_left g xs z.
Proof.
 intros A C f g xs;induction xs as [|i tail IH];intros E z;[reflexivity|].
 cbn;rewrite E by (left;reflexivity);apply IH;intros;apply E;right;assumption.
Qed.

Definition gpt512_exponential := FloatSoftwareUnary SoftwareFP32ExpApproxV1.
Definition gpt512_step kind m carry w :=
 match kind with WrsMax=>policy_max_step carry w | WrsSum=>policy_add carry (policy_shifted_exp w m) end.
Lemma gpt512_step_refines : forall kind m carry w,floating_raw_valid Binary32 carry ->
 floating_raw_valid Binary32 w -> floating_raw_valid Binary32 m ->
 wrs_step_word kind gpt512_exponential m carry w=gpt512_step kind m carry w /\
 floating_raw_valid Binary32 (gpt512_step kind m carry w).
Proof.
 intros kind m a w A W M;destruct kind;unfold gpt512_step,wrs_step_word.
 - rewrite gpt512_machine_max by assumption.
   assert (V:floating_raw_valid Binary32 (policy_max_step a w))
     by (unfold policy_max_step;destruct (policy_compare FloatUnordered w w), (policy_compare FloatOrderedGreater w a);assumption).
   split;[unfold wrs_normal;rewrite gpt512_decode_word by assumption;reflexivity|assumption].
 - unfold gpt512_exponential;rewrite gpt512_machine_exp by assumption.
   assert (E:floating_raw_valid Binary32 (policy_shifted_exp w m)).
   { apply (floating_software_valid SoftwareFP32ExpApproxV1 (policy_subtract w m));apply policy_exp_some;apply gpt512_valid_binary;assumption. }
   rewrite gpt512_machine_add by assumption;assert (V:floating_raw_valid Binary32 (policy_add a (policy_shifted_exp w m))) by (apply gpt512_valid_binary;assumption).
   split;[unfold wrs_normal;rewrite gpt512_decode_word by assumption;reflexivity|assumption].
Qed.
Lemma gpt512_flatten_packet : forall kind cfg ctx mem buf (base m:Z) p lane z,
 wrp_lane_words kind gpt512_exponential cfg ctx mem buf base (Z.of_nat (32*p)) m p lane (16/p) z=
 fold_left (fun a offset=>wrs_step_word kind gpt512_exponential m a (wrs_load_word cfg ctx mem buf (base+offset)))
  (gpt512_packet_offsets p lane) z.
Proof.
 intros kind cfg ctx mem buf base m p lane z;unfold wrp_lane_words,gpt512_packet_offsets.
 generalize (seq 0 (16/p)) as steps;intros steps;revert z;induction steps as [|s tail IH];intros z;[reflexivity|].
 cbn [flat_map fold_left];rewrite fold_left_app,IH,gpt512_fold_map.
 unfold wrp_lane_step,wrp_components_word;f_equal;apply gpt512_fold_steps;intros i _ a.
 replace (base+Z.of_nat s*Z.of_nat (32*p)+i)%Z with (base+(Z.of_nat s*Z.of_nat (32*p)+i))%Z by ring;reflexivity.
Qed.

Lemma gpt512_fold_source_read : forall kind m (read:nat->Z) (source:nat->Z) items seed,
 floating_raw_valid Binary32 m -> floating_raw_valid Binary32 seed ->
 (forall i,In i items -> read i=source i /\ floating_raw_valid Binary32 (source i)) ->
 fold_left (fun a i=>wrs_step_word kind gpt512_exponential m a (read i)) items seed=
 fold_left (fun a i=>gpt512_step kind m a (source i)) items seed.
Proof.
 intros kind m read source items;induction items as [|i tail IH];intros z M Z E;[reflexivity|].
 cbn;destruct (E i (or_introl eq_refl)) as [Eq V];rewrite Eq.
 destruct (gpt512_step_refines kind m z (source i) Z V M) as [Step Out];rewrite Step;apply IH;try assumption.
 intros;apply E;right;assumption.
Qed.

Theorem gpt512_packet_source_lane : forall kind cfg ctx mem buf base m p lane seed source,
 p=1 \/ p=4 -> lane<32 -> floating_raw_valid Binary32 seed -> floating_raw_valid Binary32 m ->
 (forall i,i<16 ->
  let j:=wrp_column 32 p lane i in
  wrs_load_word cfg ctx mem buf (base+Z.of_nat j)=source j /\ floating_raw_valid Binary32 (source j)) ->
 wrp_lane_words kind gpt512_exponential cfg ctx mem buf base (Z.of_nat (32*p)) m p lane (16/p) seed=
 fold_left (fun a i=>gpt512_step kind m a (source (wrp_column 32 p lane i))) (seq 0 16) seed.
Proof.
 intros kind cfg ctx mem buf base m p l z s P L Z M E.
 rewrite gpt512_flatten_packet,(gpt512_packet_offsets_exact p l P L).
 unfold gpt512_lane_offsets;rewrite gpt512_fold_map;apply gpt512_fold_source_read;try assumption.
 intros i I;apply E;apply in_seq in I;lia.
Qed.

Theorem gpt512_single_source_lane : forall kind cfg ctx mem buf base m lane seed source,
 lane<32 -> floating_raw_valid Binary32 seed -> floating_raw_valid Binary32 m ->
 (forall i,i<16 ->
  let j:=wrp_column 32 1 lane i in
  wrs_load_word cfg ctx mem buf (base+Z.of_nat j)=source j /\ floating_raw_valid Binary32 (source j)) ->
 wrs_lane_words kind gpt512_exponential cfg ctx mem buf base 32 m lane 16 seed=
 fold_left (fun a i=>gpt512_step kind m a (source (wrp_column 32 1 lane i))) (seq 0 16) seed.
Proof.
 intros kind cfg ctx mem buf base m l z source L Z M E;unfold wrs_lane_words,wrs_lane_step.
 apply gpt512_fold_source_read;try assumption;intros i I;apply in_seq in I.
 specialize (E i ltac:(lia));unfold wrp_column in E;rewrite Nat.div_1_r,Nat.mod_1_r,Nat.add_0_r,Nat.mul_1_l in E.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul in E.
 replace (base+Z.of_nat i*32+Z.of_nat l)%Z with (base+(Z.of_nat 32*Z.of_nat i+Z.of_nat l))%Z by (change (Z.of_nat 32) with 32%Z;ring).
 unfold wrp_column;rewrite Nat.div_1_r,Nat.mod_1_r,Nat.add_0_r,Nat.mul_1_l;exact E.
Qed.
