(** Memory-addressed roots of both source softmax row machines. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingValue FloatingOps FloatingSoftware.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection PolicySoftmaxWords.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Analyses.warprow Require Import WarpRowPacketOwnership WarpRowPacketWord WarpRowPacketFold
 WarpRowSingleFold WarpRowTail WarpRowTree WarpRowSingleEvent WarpRowPacketEvent.
From Kcert.Numerics.attention Require Import WarpSoftmax512 GptWarpSource.
Import ListNotations.
Open Scope nat_scope.

Lemma gpt512_root_ext : forall op (f g:nat->Z),
 (forall l,l<32 -> f l=g l) -> warp_row_root 5 op f=warp_row_root 5 op g.
Proof.
 intros op f g E;unfold warp_row_root.
 assert (Nodes:forall level, level<=5 -> forall j,j<2^(5-level) ->
   warp_row_node_value 5 op f level j=warp_row_node_value 5 op g level j).
 { induction level as [|k IH];intros K j J.
   - apply E;exact J.
   - cbn [warp_row_node_value];assert (Off:j+warp_row_offset 5 k<2^(5-k)).
     { destruct k as [|[|[|[|[|k]]]]];try (exfalso;lia);cbn [warp_row_offset Nat.sub Nat.pow Nat.mul Nat.add] in J |- *;lia. }
     rewrite !IH by lia;reflexivity. }
 apply Nodes;[lia|change (0<1);lia].
Qed.
Definition gpt512_raw_step kind m carry w :=
 match kind with WrsMax=>wr_max_word carry w | WrsSum=>wr_add_word carry (wrs_exp_word gpt512_exponential m w) end.
Lemma gpt512_raw_step_refines : forall kind m a w,floating_raw_valid Binary32 a ->
 floating_raw_valid Binary32 w -> floating_raw_valid Binary32 m ->
 gpt512_raw_step kind m a w=gpt512_step kind m a w.
Proof.
 intros kind m a w A W M;destruct kind;unfold gpt512_raw_step,gpt512_step.
 - apply gpt512_machine_max;assumption.
 - unfold gpt512_exponential;rewrite gpt512_machine_exp by assumption;apply gpt512_machine_add;[assumption|].
   apply (floating_software_valid SoftwareFP32ExpApproxV1 (policy_subtract w m));apply policy_exp_some;apply gpt512_valid_binary;assumption.
Qed.
Lemma gpt512_raw_lane : forall kind m (words:nat->Z) items seed,
 floating_raw_valid Binary32 m -> floating_raw_valid Binary32 seed ->
 (forall i,In i items -> floating_raw_valid Binary32 (words i)) ->
 fold_left (fun a i=>gpt512_raw_step kind m a (words i)) items seed=
 fold_left (fun a i=>gpt512_step kind m a (words i)) items seed.
Proof.
 intros kind m words items;induction items as [|i tail IH];intros seed M Z E;[reflexivity|].
 cbn [fold_left];assert (W:floating_raw_valid Binary32 (words i)) by (apply E;left;reflexivity).
 rewrite gpt512_raw_step_refines by assumption;apply IH;[assumption|apply (proj2 (gpt512_step_refines _ _ _ _ Z W M))|].
 intros;apply E;right;assumption.
Qed.
Lemma gpt512_source_column_bound : forall p l i,p=1 \/ p=4 -> l<32 -> i<16 -> wrp_column 32 p l i<512.
Proof.
 intros p l i [->| ->] L I;unfold wrp_column.
 - rewrite Nat.div_1_r,Nat.mod_1_r;lia.
 - pose proof (Nat.div_mod i 4 ltac:(lia));pose proof (Nat.mod_upper_bound i 4 ltac:(lia));lia.
Qed.
Definition gpt512_raw_reduction p kind m z source :=
 warp_row_root 5 (match kind with WrsMax=>wr_max_word | WrsSum=>wr_add_word end)
 (fun l=>fold_left (fun a i=>gpt512_raw_step kind m a (source (wrp_column 32 p l i))) (seq 0 16) z).

Lemma gpt512_loaded_reduction : forall p kind cfg ctx mem buf base m z source,
 p=1 \/ p=4 -> floating_raw_valid Binary32 m -> floating_raw_valid Binary32 z ->
 (forall j,j<512 -> wrs_load_word cfg ctx mem buf (base+Z.of_nat j)=source j /\ floating_raw_valid Binary32 (source j)) ->
 warp_row_root 5 (match kind with WrsMax=>wr_max_word | WrsSum=>wr_add_word end)
  (fun l=>if p =? 1 then wrs_lane_words kind gpt512_exponential cfg ctx mem buf base 32 m l 16 z
          else wrp_lane_words kind gpt512_exponential cfg ctx mem buf base (Z.of_nat (32*p)) m p l (16/p) z)
 =gpt512_raw_reduction p kind m z source.
Proof.
 intros p kind cfg ctx mem buf base m z source P M Z E;unfold gpt512_raw_reduction;apply gpt512_root_ext;intros l L.
 assert (C:forall i,i<16 -> wrs_load_word cfg ctx mem buf (base+Z.of_nat (wrp_column 32 p l i))=source (wrp_column 32 p l i) /\
   floating_raw_valid Binary32 (source (wrp_column 32 p l i))) by (intros;apply E;apply gpt512_source_column_bound;assumption).
 rewrite (gpt512_raw_lane kind m (fun i=>source (wrp_column 32 p l i)) (seq 0 16) z M Z) by
   (intros i In;apply in_seq in In;apply C;lia).
 destruct P as [->| ->];cbn [Nat.eqb];
  [apply gpt512_single_source_lane|apply gpt512_packet_source_lane];auto.
Qed.

(** The two outputs are exactly those used by the numerical 512-key theorem. *)
Local Opaque warp_row_root wr_max_word wr_add_word wrp_lane_words wrs_lane_words.
Theorem gpt512_memory_row_roots : forall p cfg ctx mem buf base source maximum,
 (p=1 \/ p=4) -> floating_raw_valid Binary32 maximum ->
 (forall j,j<512 -> wrs_load_word cfg ctx mem buf (base+Z.of_nat j)=source j /\ floating_raw_valid Binary32 (source j)) ->
 (if p =? 1 then wrs_row_max 5 gpt512_exponential cfg ctx mem buf base 32 16 policy_negative_infinity
  else wrp_row_max 5 p gpt512_exponential cfg ctx mem buf base (Z.of_nat (32*p)) (16/p) policy_negative_infinity)
 =gpt512_pass_reduce p wr_max_word policy_negative_infinity source /\
 (if p =? 1 then wrs_row_sum 5 gpt512_exponential cfg ctx mem buf base 32 16 0 maximum
  else wrp_row_sum 5 p gpt512_exponential cfg ctx mem buf base (Z.of_nat (32*p)) (16/p) 0 maximum)
 =gpt512_pass_reduce p wr_add_word 0 (fun j=>wrs_exp_word gpt512_exponential maximum (source j)).
Proof.
 intros p cfg ctx mem buf base s m P M E.
 assert (V0:floating_raw_valid Binary32 0) by (change (0<=0<4294967296)%Z;lia).
 assert (VN:floating_raw_valid Binary32 policy_negative_infinity) by (change (0<=4286578688<4294967296)%Z;lia).
 pose proof (gpt512_loaded_reduction p WrsMax cfg ctx mem buf base 0 policy_negative_infinity s P V0 VN E) as X.
 pose proof (gpt512_loaded_reduction p WrsSum cfg ctx mem buf base m 0 s P M V0 E) as Y.
 destruct P as [->| ->];split;[exact X|exact Y|exact X|exact Y].
Qed.

From Kcert.Analyses.warpfold Require Import WarpFoldValues.
From Kcert.Numerics.online Require Import ThreePass.
Open Scope nat_scope.
Local Opaque gpt512_fold gpt512_schedule.
Lemma gpt512_reference_max_valid : forall p source,(forall j,floating_raw_valid Binary32 (source j)) ->
 floating_raw_valid Binary32 (gpt512_pass_reduce p wr_max_word policy_negative_infinity source).
Proof.
 intros p s S.
 assert (MJ:forall a b,floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
  wr_max_word a b=policy_max_step a b /\ floating_raw_valid Binary32 (policy_max_step a b)).
 { intros a b A B;split;[apply gpt512_machine_max;assumption|].
   unfold policy_max_step;destruct (policy_compare FloatUnordered b b),(policy_compare FloatOrderedGreater b a);assumption. }
 destruct (gpt512_replace_op (gpt512_schedule p) _ _ policy_negative_infinity s
  ltac:(change (0<=4286578688<4294967296)%Z;lia) S MJ) as [Same Valid].
 unfold gpt512_pass_reduce;rewrite <-gpt512_machine_tree,Same;exact Valid.
Qed.

Definition gpt512_memory_probability p cfg ctx mem buf base i :=
 let maximum:=if p =? 1 then wrs_row_max 5 gpt512_exponential cfg ctx mem buf base 32 16 policy_negative_infinity
  else wrp_row_max 5 p gpt512_exponential cfg ctx mem buf base (Z.of_nat (32*p)) (16/p) policy_negative_infinity in
 let total:=if p =? 1 then wrs_row_sum 5 gpt512_exponential cfg ctx mem buf base 32 16 0 maximum
  else wrp_row_sum 5 p gpt512_exponential cfg ctx mem buf base (Z.of_nat (32*p)) (16/p) 0 maximum in
 let term:=wrs_exp_word gpt512_exponential maximum (wrs_load_word cfg ctx mem buf (base+Z.of_nat i)) in
 let inverse:=wr_eval (FloatBinary Binary32 NearestEven ComputeDivide) [three_word policy_one;warp_fold_decode total] in
 warp_fold_encode (wr_eval wr_multiply_operation [warp_fold_decode term;inverse]).

Theorem gpt512_memory_probability_word : forall p cfg ctx mem buf base n s i,
 (p=1 \/ p=4) -> n<=512 -> i<512 ->
 (forall j,j<n -> floating_raw_valid Binary32 (s j)) ->
 (forall j,j<512 -> wrs_load_word cfg ctx mem buf (base+Z.of_nat j)=gpt512_masked n s j) ->
 gpt512_memory_probability p cfg ctx mem buf base i=gpt512_probability p n s i.
Proof.
 intros p cfg ctx mem buf base n s i P N I S E;pose (source:=gpt512_masked n s).
 assert (V:forall j,floating_raw_valid Binary32 (source j)).
 { intros j;unfold source,gpt512_masked;destruct (j<?n)%nat eqn:C;[apply S;apply Nat.ltb_lt;exact C|change (0<=4286578688<4294967296)%Z;lia]. }
 pose (maximum:=gpt512_pass_reduce p wr_max_word policy_negative_infinity source).
 pose proof (gpt512_reference_max_valid p source V) as M;fold maximum in M.
 destruct (gpt512_memory_row_roots p cfg ctx mem buf base source maximum P M ltac:(intros;split;[apply E;assumption|apply V])) as [X Y].
 unfold gpt512_memory_probability;rewrite X;fold maximum;rewrite Y,E by assumption.
 rewrite <-gpt512_source_probability_word by assumption;reflexivity.
Qed.
