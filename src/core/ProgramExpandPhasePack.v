(** * [Session.expand(conv, via="pack_phase_weights")]: the exact 1 -> 2 split of a TF32 phase
    convolution into a weight permutation and the packed-weight convolution
    (study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md, "Lane A").

    The source stage is an accepted phase-template source ([tq_source_recipe], Tf32PhaseTemplate.v)
    whose shape [s] is eligible for the block-tap machine ([tb_shape_validb],
    spec/machine/Tf32PhaseBlockTapContraction.v). The expansion replaces it by
    - [pack_weights(weight, packed)]: one serial gather loop [for j < N: packed[j] = weight[pk_unpack s j]]
      over [N = IC*OC*TAPS] words. It is a pure permutation: no rounding. Its decoded body is accepted
      by the verified indexed-gather checker [pg_stage_check] (analyses/transpose/PhaseGatherContract.v)
      with the address [pk_address s], so [phase_krsc_contract_words] gives its execution;
    - [packed_conv(input, packed, output, rows)]: the source with six root constants appended after the
      canonical-NaN constant and the six-instruction weight address replaced by the sixteen-instruction
      packed address [tb_pack s ic channel flipped] ([pk_conv_body]); every other instruction, the
      weight load and its seven tf32-rna/v1 ops included, is unchanged.

    The checker [program_expand_phase_pack_check] rebuilds the expected [packed_conv] body from the
    decoded original and compares it, instruction for instruction, with the decoded candidate; it
    checks the pack candidate with [pg_stage_check] at the shape read from the original; and it checks
    the stage calls: the pack reads the original's weight buffer and writes a fresh internal buffer
    [wp] of [N] words, which [packed_conv] reads in place of the weights.

    Theorems:
    - [phase_pack_bijection]: [tb_pack] (as [pk_pack_index]) and [pk_unpack] are inverse bijections of
      [0, N) for [tb_shape_validb] shapes.
    - [phase_pack_view_inverse]: if [packed j = weight (pk_unpack s j)] on [0, N), then
      [tb_weight_view s packed = weight] on [0, N).
    - [phase_pack_premise_transfer] (and its [value_premise_wordb] / [normal_premise_wordb] instances):
      every word of the packed buffer is a word of the source buffer, so a word predicate that holds on
      every source word holds on every packed word, at the same power (B -> B).
    - [phase_pack_conv_address]: the packed address computed by [packed_conv] reads the source word
      [(ic*OC + oc)*TAPS + u] that the original reads.
    - [phase_pack_stage_words]: an execution of an accepted pack stage stores, at [tb_pack s ic oc u],
      the source word [(ic*OC + oc)*TAPS + u], and leaves every other allocation unchanged.
    - [program_expand_phase_pack_check_sound] and [program_expand_phase_pack_sound]: the facts above
      hold for the candidates accepted by the checker. The packed convolution's own semantics
      ([tq_source_chain s (tb_weight_view s w) x]) is the template theorem of the block-tap recipe. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Arith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes StructuredIR
  FloatingBits NormalizedStructured NormalizedDeclarations PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext Memref
  Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseBlockTapContraction.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses.execution Require Import StructuredEquality IterationControl.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseRecipe.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource PhaseGatherKernel PhaseGatherContract.
From Kcert.Framework Require Import SourceApi SourceLaunch SourcePipeline SourcePipelineFusion.
From Kcert.Core Require Import ProgramCheck ProgramExpandCheck.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. The permutation *)

(** The words of the weight buffer (and of the packed buffer). *)
Definition pk_words s := tq_in_channels s*tq_out_channels s*tq_taps s.

(** The source word stored at packed position [j]: with [e = j mod 2], [lane = (j/2) mod 32],
    [r = (j/2)/32], [nt = r mod NT], [kc = (r/NT) mod KC] and [u = (r/NT)/KC], the channels are
    [ic = 8*kc + lane mod 4 + 4*e] and [oc = 8*nt + lane/4]. *)
Definition pk_unpack s j :=
  let e:=j mod 2 in let q:=j/2 in let lane:=q mod 32 in let r:=q/32 in
  let nt:=r mod tb_nt s in let r2:=r/tb_nt s in let kc:=r2 mod tb_kc s in let u:=r2/tb_kc s in
  ((kc*8+lane mod 4+e*4)*tq_out_channels s+(nt*8+lane/4))*tq_taps s+u.

(** The packed position of source word [i = (ic*OC + oc)*TAPS + u]. *)
Definition pk_pack_index s i :=
  tb_pack s (i/tq_taps s/tq_out_channels s) ((i/tq_taps s) mod tq_out_channels s) (i mod tq_taps s).

(** The shapes the permutation needs: positive extents and channel counts that are multiples of 8. *)
Definition pk_shape_okb s :=
  Nat.ltb 0 (tq_in_channels s) && Nat.ltb 0 (tq_out_channels s) && Nat.ltb 0 (tq_taps s) &&
  Nat.eqb (tq_in_channels s mod 8) 0 && Nat.eqb (tq_out_channels s mod 8) 0.

Lemma tb_shape_pk_ok : forall s, tb_shape_validb s=true -> pk_shape_okb s=true.
Proof.
  intros s V. unfold tb_shape_validb, tq_shape_validb, tq_axis_validb in V.
  repeat rewrite andb_true_iff in V. unfold pk_shape_okb.
  repeat match goal with H:_ /\ _ |- _ => destruct H end.
  repeat match goal with H:Nat.ltb _ _=true |- _ => apply Nat.ltb_lt in H
                       | H:Nat.eqb _ _=true |- _ => apply Nat.eqb_eq in H end.
  assert (M16:forall n, n mod 16=0 -> n mod 8=0).
  { intros n Hn. pose proof (Nat.div_mod_eq n 16) as D. rewrite Hn in D.
    rewrite D. replace (16*(n/16)+0) with ((2*(n/16))*8) by lia. apply Nat.Div0.mod_mul. }
  repeat rewrite andb_true_iff. repeat split; try (apply Nat.ltb_lt); try (apply Nat.eqb_eq);
    first [assumption | apply M16; assumption | unfold tq_taps; apply Nat.mul_pos_pos; [apply Nat.mul_pos_pos|]; assumption].
Qed.

Lemma pk_digit : forall a b d, b<d -> (a*d+b)/d=a /\ (a*d+b) mod d=b.
Proof.
  intros a b d B. split.
  - symmetry. apply Nat.div_unique with b; [exact B|ring].
  - symmetry. apply Nat.mod_unique with a; [exact B|ring].
Qed.

Lemma pk_flat_lt : forall a b d m, a<b -> d<m -> a*m+d<b*m.
Proof. intros a b d m A D. assert (a*m+m<=b*m) by (rewrite <- Nat.mul_succ_l; apply Nat.mul_le_mono_r; lia). lia. Qed.

Section Permutation.
Variable s:tq_shape.
Hypothesis Ok:pk_shape_okb s=true.

Let KC:=tb_kc s.
Let NT:=tb_nt s.
Let T:=tq_taps s.

Lemma pk_facts : tq_in_channels s=8*KC /\ tq_out_channels s=8*NT /\ 0<KC /\ 0<NT /\ 0<T.
Proof.
  unfold pk_shape_okb in Ok. repeat rewrite andb_true_iff in Ok.
  destruct Ok as [[[[I O] P] Mi] Mo].
  apply Nat.ltb_lt in I, O, P. apply Nat.eqb_eq in Mi, Mo.
  pose proof (Nat.div_mod_eq (tq_in_channels s) 8) as Di. pose proof (Nat.div_mod_eq (tq_out_channels s) 8) as Do.
  unfold KC, NT, tb_kc, tb_nt, T. lia.
Qed.

(** Unpacking a position given by its digits. *)
Lemma pk_unpack_digits : forall u kc nt h c e, kc<KC -> nt<NT -> h<8 -> c<4 -> e<2 ->
  pk_unpack s ((((u*KC+kc)*NT+nt)*32+(h*4+c))*2+e) =
    ((kc*8+c+e*4)*tq_out_channels s+(nt*8+h))*T+u.
Proof.
  intros u kc nt h c e K N H C E. unfold pk_unpack. fold KC NT T.
  assert (L:h*4+c<32) by lia.
  destruct (pk_digit (((u*KC+kc)*NT+nt)*32+(h*4+c)) e 2 E) as [Q1 R1]. rewrite Q1, R1.
  destruct (pk_digit ((u*KC+kc)*NT+nt) (h*4+c) 32 L) as [Q2 R2]. rewrite Q2, R2.
  destruct (pk_digit (u*KC+kc) nt NT N) as [Q3 R3]. rewrite Q3, R3.
  destruct (pk_digit u kc KC K) as [Q4 R4]. rewrite Q4, R4.
  destruct (pk_digit h c 4 C) as [Q5 R5]. rewrite Q5, R5. reflexivity.
Qed.

(** Packing channels given by their digits. *)
Lemma pk_pack_digits : forall u kc nt h c e, h<8 -> c<4 -> e<2 ->
  tb_pack s (kc*8+c+e*4) (nt*8+h) u = (((u*KC+kc)*NT+nt)*32+(h*4+c))*2+e.
Proof.
  intros u kc nt h c e H C E. unfold tb_pack. fold KC NT.
  assert (I8:kc*8+c+e*4=kc*8+(e*4+c)) by lia. rewrite I8.
  destruct (pk_digit kc (e*4+c) 8 ltac:(lia)) as [Q1 R1]. rewrite Q1, R1.
  destruct (pk_digit nt h 8 H) as [Q2 R2]. rewrite Q2, R2.
  destruct (pk_digit e c 4 C) as [Q3 R3]. rewrite Q3.
  assert (M4:(kc*8+(e*4+c)) mod 4=c).
  { replace (kc*8+(e*4+c)) with ((kc*2+e)*4+c) by lia. apply (pk_digit _ _ _ C). }
  rewrite M4. lia.
Qed.

(** Every position below [N] has digits. *)
Lemma pk_position_digits : forall j, j<pk_words s ->
  exists u kc nt h c e, u<T /\ kc<KC /\ nt<NT /\ h<8 /\ c<4 /\ e<2 /\
    j=(((u*KC+kc)*NT+nt)*32+(h*4+c))*2+e.
Proof.
  intros j J. destruct pk_facts as [Ic [Oc [Kp [Np Tp]]]].
  unfold pk_words in J. fold T in J. rewrite Ic, Oc in J.
  set (q:=j/2). set (lane:=q mod 32). set (r:=q/32). set (r2:=r/NT).
  exists (r2/KC), (r2 mod KC), (r mod NT), (lane/4), (lane mod 4), (j mod 2).
  pose proof (Nat.mod_upper_bound j 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound q 32 ltac:(lia)).
  pose proof (Nat.mod_upper_bound r NT ltac:(lia)).
  pose proof (Nat.mod_upper_bound r2 KC ltac:(lia)).
  pose proof (Nat.mod_upper_bound lane 4 ltac:(lia)).
  pose proof (Nat.div_mod_eq j 2) as Dj. pose proof (Nat.div_mod_eq q 32) as Dq.
  pose proof (Nat.div_mod_eq r NT) as Dr. pose proof (Nat.div_mod_eq r2 KC) as Dr2.
  pose proof (Nat.div_mod_eq lane 4) as Dl.
  fold q in Dj. fold lane r in Dq. fold r2 in Dr.
  assert (Ub:r2/KC<T).
  { apply Nat.Div0.div_lt_upper_bound. apply Nat.Div0.div_lt_upper_bound.
    apply Nat.Div0.div_lt_upper_bound. apply Nat.Div0.div_lt_upper_bound.
    eapply Nat.lt_le_trans; [exact J|]. apply Nat.eq_le_incl. ring. }
  assert (Hb:lane/4<8) by (apply Nat.Div0.div_lt_upper_bound; lia).
  repeat split; try assumption.
  clearbody q lane r r2.
  rewrite Dj at 1. rewrite Dq at 1. rewrite Dr at 1. rewrite Dr2 at 1. rewrite Dl at 1. ring.
Qed.

(** ** The bijection *)
Theorem pk_bijection :
  (forall i, i<pk_words s -> pk_pack_index s i<pk_words s /\ pk_unpack s (pk_pack_index s i)=i) /\
  (forall j, j<pk_words s -> pk_unpack s j<pk_words s /\ pk_pack_index s (pk_unpack s j)=j).
Proof.
  destruct pk_facts as [Ic [Oc [Kp [Np Tp]]]].
  assert (Wd:pk_words s=((KC*8)*(NT*8))*T) by (unfold pk_words; fold T; rewrite Ic, Oc; ring).
  split.
  - intros i I. rewrite Wd in I.
    set (u:=i mod T). set (oc:=(i/T) mod tq_out_channels s). set (ic:=i/T/tq_out_channels s).
    pose proof (Nat.mod_upper_bound i T ltac:(lia)) as Ub.
    pose proof (Nat.mod_upper_bound (i/T) (tq_out_channels s) ltac:(lia)) as Ob.
    fold u in Ub. fold oc in Ob.
    assert (IcB:ic<KC*8).
    { unfold ic. apply Nat.Div0.div_lt_upper_bound. apply Nat.Div0.div_lt_upper_bound. rewrite Oc.
      eapply Nat.lt_le_trans; [exact I|]. apply Nat.eq_le_incl. ring. }
    pose proof (Nat.div_mod_eq i T) as D1. pose proof (Nat.div_mod_eq (i/T) (tq_out_channels s)) as D2.
    fold u in D1. fold oc ic in D2.
    assert (Ri:i=(ic*tq_out_channels s+oc)*T+u).
    { rewrite D1 at 1. rewrite D2. ring. }
    set (kc:=ic/8). set (e:=(ic mod 8)/4). set (c:=(ic mod 8) mod 4).
    set (nt:=oc/8). set (h:=oc mod 8).
    pose proof (Nat.mod_upper_bound ic 8 ltac:(lia)). pose proof (Nat.mod_upper_bound oc 8 ltac:(lia)) as Hh.
    pose proof (Nat.mod_upper_bound (ic mod 8) 4 ltac:(lia)) as Hc. fold h in Hh. fold c in Hc.
    assert (Eb:e<2) by (apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Kb:kc<KC) by (apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Nb:nt<NT) by (apply Nat.Div0.div_lt_upper_bound; rewrite Oc in Ob; lia).
    pose proof (Nat.div_mod_eq ic 8) as D3. pose proof (Nat.div_mod_eq (ic mod 8) 4) as D4.
    pose proof (Nat.div_mod_eq oc 8) as D5. fold kc in D3. fold e c in D4. fold nt h in D5.
    assert (Ric:ic=kc*8+c+e*4) by lia. assert (Roc:oc=nt*8+h) by lia.
    unfold pk_pack_index. fold T u oc ic.
    rewrite Ric, Roc, (pk_pack_digits u kc nt h c e ltac:(lia) ltac:(lia) Eb).
    split.
    + rewrite Wd. replace (KC*8*(NT*8)*T) with ((((T*KC)*NT)*32)*2) by ring.
      apply pk_flat_lt; [|exact Eb]. apply pk_flat_lt; [|lia]. apply pk_flat_lt; [|exact Nb].
      apply pk_flat_lt; [exact Ub|exact Kb].
    + rewrite (pk_unpack_digits u kc nt h c e Kb Nb ltac:(lia) ltac:(lia) Eb). rewrite Ri, Ric, Roc. reflexivity.
  - intros j J. destruct (pk_position_digits j J) as [u [kc [nt [h [c [e [Ub [Kb [Nb [Hb [Cb [Eb ->]]]]]]]]]]]].
    rewrite (pk_unpack_digits u kc nt h c e Kb Nb Hb Cb Eb).
    assert (Icb:kc*8+c+e*4<tq_in_channels s) by lia.
    assert (Ocb:nt*8+h<tq_out_channels s) by lia.
    split.
    + rewrite Wd, Oc. rewrite Oc in Ocb. apply pk_flat_lt; [|exact Ub].
      replace (KC*8*(NT*8)) with ((KC*8)*(8*NT)) by ring. apply pk_flat_lt; [lia|exact Ocb].
    + unfold pk_pack_index. fold T.
      destruct (pk_digit ((kc*8+c+e*4)*tq_out_channels s+(nt*8+h)) u T Ub) as [Q1 R1]. rewrite Q1, R1.
      destruct (pk_digit (kc*8+c+e*4) (nt*8+h) (tq_out_channels s) Ocb) as [Q2 R2]. rewrite Q2, R2.
      apply pk_pack_digits; assumption.
Qed.

(** [pk_pack_index] is [tb_pack] on the coordinates of a source word. *)
Lemma pk_pack_index_coordinates : forall ic oc u, ic<tq_in_channels s -> oc<tq_out_channels s -> u<T ->
  (ic*tq_out_channels s+oc)*T+u<pk_words s /\
  pk_pack_index s ((ic*tq_out_channels s+oc)*T+u)=tb_pack s ic oc u.
Proof.
  intros ic oc u I O U. destruct pk_facts as [Ic [Oc [Kp [Np Tp]]]]. split.
  - unfold pk_words. fold T. apply pk_flat_lt; [|exact U]. apply pk_flat_lt; assumption.
  - unfold pk_pack_index. fold T.
    destruct (pk_digit (ic*tq_out_channels s+oc) u T U) as [Q1 R1]. rewrite Q1, R1.
    destruct (pk_digit ic oc (tq_out_channels s) O) as [Q2 R2]. rewrite Q2, R2. reflexivity.
Qed.

End Permutation.

(** [phase_pack_bijection]: on an eligible block-tap shape, [tb_pack] (as [pk_pack_index]) and
    [pk_unpack] are inverse bijections of [0, IC*OC*TAPS). *)
Theorem phase_pack_bijection : forall s, tb_shape_validb s=true ->
  (forall i, i<pk_words s -> pk_pack_index s i<pk_words s /\ pk_unpack s (pk_pack_index s i)=i) /\
  (forall j, j<pk_words s -> pk_unpack s j<pk_words s /\ pk_pack_index s (pk_unpack s j)=j).
Proof. intros s V. exact (pk_bijection s (tb_shape_pk_ok s V)). Qed.

(** [phase_pack_view_inverse]: a buffer holding the gathered words is read back, through the
    caller-layout view of the block-tap machine, as the source buffer. *)
Theorem phase_pack_view_inverse : forall s (packed weight:nat->Z), tb_shape_validb s=true ->
  (forall j, j<pk_words s -> packed j=weight (pk_unpack s j)) ->
  forall i, i<pk_words s -> tb_weight_view s packed i=weight i.
Proof.
  intros s packed weight V Gather i I.
  destruct (phase_pack_bijection s V) as [Fwd _]. destruct (Fwd i I) as [Inside Back].
  unfold tb_weight_view. fold (pk_pack_index s i). rewrite (Gather _ Inside), Back. reflexivity.
Qed.

(** [phase_pack_premise_transfer]: every word of the packed buffer is a word of the source buffer, so
    a word predicate that holds on the source words holds on the packed words. *)
Theorem phase_pack_premise_transfer : forall s (packed weight:nat->Z) (P:Z->bool), tb_shape_validb s=true ->
  (forall j, j<pk_words s -> packed j=weight (pk_unpack s j)) ->
  (forall i, i<pk_words s -> P (weight i)=true) ->
  forall j, j<pk_words s -> P (packed j)=true.
Proof.
  intros s packed weight P V Gather Source j J.
  destruct (phase_pack_bijection s V) as [_ Bwd]. destruct (Bwd j J) as [Inside _].
  rewrite (Gather j J). apply Source, Inside.
Qed.

(** The two premise kinds of the block-tap theorems, at the same power. *)
Corollary phase_pack_value_premise_transfer : forall s (packed weight:nat->Z) power, tb_shape_validb s=true ->
  (forall j, j<pk_words s -> packed j=weight (pk_unpack s j)) ->
  (forall i, i<pk_words s -> value_premise_wordb power (weight i)=true) ->
  forall j, j<pk_words s -> value_premise_wordb power (packed j)=true.
Proof. intros s packed weight power. apply phase_pack_premise_transfer. Qed.

Corollary phase_pack_normal_premise_transfer : forall s (packed weight:nat->Z), tb_shape_validb s=true ->
  (forall j, j<pk_words s -> packed j=weight (pk_unpack s j)) ->
  (forall i, i<pk_words s -> normal_premise_wordb (weight i)=true) ->
  forall j, j<pk_words s -> normal_premise_wordb (packed j)=true.
Proof. intros s packed weight. apply phase_pack_premise_transfer. Qed.

(** The address [packed_conv] computes, in the order of its sixteen instructions. *)
Definition pk_conv_index s ic channel flipped :=
  ((((flipped*tb_kc s+ic/8)*tb_nt s+channel/8)*32+channel mod 8*4+(ic mod 8) mod 4)*2+(ic mod 8)/4).
(** The address the original computes: [weight_base + (ic*weight_stride + flipped)]. *)
Definition pk_source_index s ic channel flipped :=
  channel*tq_taps s+(ic*(tq_out_channels s*tq_taps s)+flipped).

Lemma pk_conv_index_tb_pack : forall s ic channel flipped, pk_conv_index s ic channel flipped=tb_pack s ic channel flipped.
Proof.
  intros s ic channel flipped. unfold pk_conv_index, tb_pack.
  pose proof (Nat.div_mod_eq ic 8) as D. pose proof (Nat.mod_upper_bound ic 8 ltac:(lia)).
  assert (M:(ic mod 8) mod 4=ic mod 4).
  { rewrite D at 2. replace (8*(ic/8)+ic mod 8) with (ic mod 8+(ic/8*2)*4) by lia.
    rewrite Nat.Div0.mod_add. reflexivity. }
  rewrite M. lia.
Qed.

(** [phase_pack_conv_address]: through a gathered buffer, the packed address of [packed_conv] reads the
    source word that the original stage reads at the same [ic], [channel] and [flipped]. *)
Theorem phase_pack_conv_address : forall s (packed weight:nat->Z) ic channel flipped, tb_shape_validb s=true ->
  (forall j, j<pk_words s -> packed j=weight (pk_unpack s j)) ->
  ic<tq_in_channels s -> channel<tq_out_channels s -> flipped<tq_taps s ->
  packed (pk_conv_index s ic channel flipped)=weight (pk_source_index s ic channel flipped).
Proof.
  intros s packed weight ic channel flipped V Gather I O F.
  pose proof (tb_shape_pk_ok s V) as Ok.
  destruct (pk_pack_index_coordinates s Ok ic channel flipped I O F) as [Inside Pack].
  destruct (pk_bijection s Ok) as [Fwd _]. destruct (Fwd _ Inside) as [Pin Back].
  rewrite pk_conv_index_tb_pack, <- Pack, (Gather _ Pin), Back.
  f_equal. unfold pk_source_index. ring.
Qed.

(** ** 2. The pack stage: a checked indexed gather *)

(** The gather address of the pack stage, over the loop index [j], in the order of its twenty index
    instructions: [e = j % 2], [q = j / 2], [lane = q % 32], [r = q / 32], [nt = r % NT], [r2 = r / NT],
    [kc = r2 % KC], [u = r2 / KC], [lo = lane % 4], [hi = lane / 4], [kc*8], [+ lo], [e*4], [ic = .. + ..],
    [nt*8], [oc = .. + hi], [ic*OC], [+ oc], [*TAPS], [+ u]. *)
Definition pk_address_z (kc nt oc taps:Z) : pg_expr :=
  let e:=PgRem PgIndex 2 in let q:=PgDiv PgIndex 2 in
  let lane:=PgRem q 32 in let r:=PgDiv q 32 in
  let ntv:=PgRem r nt in let r2:=PgDiv r nt in
  let kcv:=PgRem r2 kc in let u:=PgDiv r2 kc in
  let lo:=PgRem lane 4 in let hi:=PgDiv lane 4 in
  let ic:=PgAdd (PgAdd (PgMul kcv (PgConst 8)) lo) (PgMul e (PgConst 4)) in
  let ocv:=PgAdd (PgMul ntv (PgConst 8)) hi in
  PgAdd (PgMul (PgAdd (PgMul ic (PgConst oc)) ocv) (PgConst taps)) u.
Definition pk_index_ops := 20.
Definition pk_address s :=
  pk_address_z (tc_fast_z (tb_kc s)) (tc_fast_z (tb_nt s)) (tc_fast_z (tq_out_channels s)) (tc_fast_z (tq_taps s)).
Definition pk_geometry_z (words:Z) := PgIndexed words words false None.
Definition pk_geometry s := pk_geometry_z (tc_fast_z (pk_words s)).
Definition pk_phase s := PgIndexedAddress pk_index_ops (pk_address s).

Lemma pk_address_eval : forall s j, pg_eval (Z.of_nat j) (pk_address s)=Z.of_nat (pk_unpack s j).
Proof.
  intros s j. unfold pk_address, pk_address_z, pk_unpack. cbn [pg_eval]. rewrite !tc_fast_z_spec.
  repeat (rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul, ?Nat2Z.inj_div, ?Nat2Z.inj_mod). reflexivity.
Qed.

Lemma pk_gather_source : forall s j, pg_source_index (pk_geometry s) (pk_phase s) (Z.of_nat j)=Z.of_nat (pk_unpack s j).
Proof. intros s j. exact (pk_address_eval s j). Qed.

(** [phase_pack_stage_words]: an execution of a pack stage accepted by [pg_stage_check] at the shape
    [s] stores at packed position [j] the source word [pk_unpack s j], hence at [tb_pack s ic oc u] the
    source word [(ic*OC + oc)*TAPS + u], and leaves every other allocation unchanged. *)
Theorem phase_pack_stage_words : forall cfg context parameters schema s input output kernel
    values entries env fuel returned final,
  let memory:=listed_memory entries in
  tb_shape_validb s=true ->
  pg_stage_check parameters schema (pk_geometry s) input [(output,pk_phase s)] kernel=true ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env ->
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env memory=Returned (returned,final) ->
  exists src dst, env input=Some (FloatingMemrefBinding Binary32 src) /\
    env output=Some (FloatingMemrefBinding Binary32 dst) /\ returned=[] /\
    (forall j, j<pk_words s -> pk_unpack s j<pk_words s /\
      pg_at_word cfg final (view_allocation dst) (Z.of_nat j) (tc_load_word cfg context memory src (Z.of_nat (pk_unpack s j)))) /\
    (forall ic oc u, ic<tq_in_channels s -> oc<tq_out_channels s -> u<tq_taps s ->
      pg_at_word cfg final (view_allocation dst) (Z.of_nat (tb_pack s ic oc u))
        (tc_load_word cfg context memory src (Z.of_nat ((ic*tq_out_channels s+oc)*tq_taps s+u)))) /\
    (forall alloc, alloc<>view_allocation dst -> final alloc=memory alloc).
Proof.
  intros cfg context parameters schema s input output kernel values entries env fuel returned final memory
    V Checked Contract Parameters C Run.
  destruct (phase_krsc_contract_words cfg context parameters schema (pk_geometry s)
    input output (pk_phase s) [] kernel values entries env fuel returned final
    Checked Contract Parameters ltac:(intros ? E; discriminate) C Run)
    as [views [Input [Outputs [_ [Return [Written Frame]]]]]].
  assert (Member:In (output,pk_phase s) [(output,pk_phase s)]) by (left; reflexivity).
  pose proof (tb_shape_pk_ok s V) as Ok. destruct (pk_bijection s Ok) as [Fwd Bwd].
  assert (Words:forall j, j<pk_words s -> pk_unpack s j<pk_words s /\
      pg_at_word cfg final (view_allocation (views output)) (Z.of_nat j)
        (tc_load_word cfg context memory (views input) (Z.of_nat (pk_unpack s j)))).
  { intros j J. split; [exact (proj1 (Bwd j J))|].
    assert (R:(0<=Z.of_nat j<pg_count (pk_geometry s) (pk_phase s))%Z).
    { unfold pg_count, pk_geometry, pk_geometry_z. rewrite tc_fast_z_spec. lia. }
    destruct (Written _ _ Member _ R) as [_ Word]. rewrite pk_gather_source in Word.
    unfold pg_transform in Word. cbn [pg_rounded pk_geometry pk_geometry_z] in Word. exact Word. }
  exists (views input),(views output). split; [exact Input|]. split; [exact (proj1 (Outputs _ _ Member))|].
  split; [exact Return|]. split; [exact Words|]. split.
  - intros ic oc u I O U.
    destruct (pk_pack_index_coordinates s Ok ic oc u I O U) as [Inside Pack].
    destruct (Fwd _ Inside) as [Pin Back].
    destruct (Words _ Pin) as [_ Word]. rewrite Back in Word. rewrite Pack in Word. exact Word.
  - intros alloc Apart. apply Frame. cbn. intros [E|[]]. apply Apart. symmetry. exact E.
Qed.

(** ** 3. The packed convolution *)

Definition pk_const id (v:Z) := ScalarInstruction id (tc_op (Constant v) [] Index) [].
Definition pk_bin id opcode a b := ScalarInstruction id (tc_index_op opcode) [a;b].

(** The six root constants appended after [%canonical]: 8, 4, 2, 32, [KC] and [NT], with identities
    [m+1 .. m+6] above every identity [m] of the source. *)
Definition pk_root_constants s m :=
  [pk_const (m+1) 8; pk_const (m+2) 4; pk_const (m+3) 2; pk_const (m+4) 32;
   pk_const (m+5) (tc_fast_z (tb_kc s)); pk_const (m+6) (tc_fast_z (tb_nt s))].
(** The packed address [tb_pack s ic channel flipped] (CONTRACT_blocktap.md), results [m+7 .. m+21]
    and the original [%weight_index]. *)
Definition pk_address_instructions m ic channel flip widx :=
  [pk_bin (m+7) DivU ic (m+1); pk_bin (m+8) DivU channel (m+1); pk_bin (m+9) RemU channel (m+1);
   pk_bin (m+10) RemU ic (m+1); pk_bin (m+11) RemU (m+10) (m+2); pk_bin (m+12) DivU (m+10) (m+2);
   pk_bin (m+13) Mul flip (m+5); pk_bin (m+14) Add (m+13) (m+7); pk_bin (m+15) Mul (m+14) (m+6);
   pk_bin (m+16) Add (m+15) (m+8); pk_bin (m+17) Mul (m+16) (m+4); pk_bin (m+18) Mul (m+9) (m+2);
   pk_bin (m+19) Add (m+17) (m+18); pk_bin (m+20) Add (m+19) (m+11); pk_bin (m+21) Mul (m+20) (m+3);
   pk_bin widx Add (m+21) (m+12)].

Definition pk_prepend (instructions:list structured_instruction) (rest:structured_region) :=
  fold_right RegionDo rest instructions.

(** The six-instruction weight address of the source, by its result identities
    [%weight_row, %tap_next, %flip_product, %flipped, %weight_local, %weight_index]; the three kept
    instructions are returned as they are. *)
Definition pk_match_address (ids:tq_ids) (r:structured_region)
    : option (structured_instruction*structured_instruction*structured_instruction*structured_region) :=
  match r with
  | RegionDo (ScalarInstruction a _ _) (RegionDo (ScalarInstruction b _ _ as i2) (RegionDo (ScalarInstruction c _ _ as i3)
      (RegionDo (ScalarInstruction d _ _ as i4) (RegionDo (ScalarInstruction e _ _) (RegionDo (ScalarInstruction f _ _) rest))))) =>
    if Nat.eqb a (tqi_wrow ids) && Nat.eqb b (tqi_tnext ids) && Nat.eqb c (tqi_fprod ids) &&
       Nat.eqb d (tqi_flip ids) && Nat.eqb e (tqi_wlocal ids) && Nat.eqb f (tid_widx (tqi_base ids))
    then Some (i2,i3,i4,rest) else None
  | _ => None end.

(** Replace every occurrence of the weight address (there is one) and count the replacements. *)
Fixpoint pk_rewrite_region (ids:tq_ids) m (r:structured_region) {struct r} : structured_region*nat :=
  match pk_match_address ids r with
  | Some (i2,i3,i4,rest) =>
    (pk_prepend ([i2;i3;i4]++pk_address_instructions m (tid_ic (tqi_base ids)) (tid_channel (tqi_base ids))
        (tqi_flip ids) (tid_widx (tqi_base ids))) rest,1)
  | None =>
    match r with
    | RegionEnd kind values => (RegionEnd kind values,0)
    | RegionDo i next =>
      let '(i',c1):=pk_rewrite_instruction ids m i in let '(next',c2):=pk_rewrite_region ids m next in
      (RegionDo i' next',c1+c2)
    end
  end
with pk_rewrite_instruction (ids:tq_ids) m (i:structured_instruction) {struct i} : structured_instruction*nat :=
  match i with
  | ForInstruction lower upper step iv arguments initial results types body =>
    let '(body',c):=pk_rewrite_region ids m body in
    (ForInstruction lower upper step iv arguments initial results types body',c)
  | IfInstruction condition results types yes no =>
    let '(yes',c1):=pk_rewrite_region ids m yes in let '(no',c2):=pk_rewrite_region ids m no in
    (IfInstruction condition results types yes' no',c1+c2)
  | other => (other,0)
  end.

(** Insert the root constants after the root instruction defining [%canonical]. *)
Fixpoint pk_insert_root canonical constants (r:structured_region) : option structured_region :=
  match r with
  | RegionEnd _ _ => None
  | RegionDo i next =>
    match i with
    | ScalarInstruction id _ _ =>
      if Nat.eqb id canonical then Some (RegionDo i (pk_prepend constants next))
      else option_map (RegionDo i) (pk_insert_root canonical constants next)
    | _ => option_map (RegionDo i) (pk_insert_root canonical constants next)
    end
  end.

(** The largest identity of a region. *)
Fixpoint pk_region_max (r:structured_region) : nat :=
  match r with
  | RegionEnd _ values => list_max values
  | RegionDo i next => Nat.max (pk_instruction_max i) (pk_region_max next)
  end
with pk_instruction_max (i:structured_instruction) : nat :=
  match i with
  | ScalarInstruction result _ operands => list_max (result::operands)
  | LoadInstruction result view indices => list_max (result::view::indices)
  | StoreInstruction view value indices => list_max (view::value::indices)
  | DimInstruction result view _ => Nat.max result view
  | CastInstruction result source _ => Nat.max result source
  | SubViewInstruction result source _ _ _ _ => Nat.max result source
  | GpuIdentityInstruction result _ operands => list_max (result::operands)
  | BarrierInstruction _ operands => list_max operands
  | IfInstruction condition results _ yes no =>
    Nat.max (list_max (condition::results)) (Nat.max (pk_region_max yes) (pk_region_max no))
  | ForInstruction lower upper step iv arguments initial results _ body =>
    Nat.max (list_max (lower::upper::step::iv::arguments++initial++results)) (pk_region_max body)
  | FloatingInstruction result _ operands => list_max (result::operands)
  | UnsupportedInstruction _ => 0
  end.

(** The largest identity of a decoded function, from which the new identities are numbered. *)
Definition pk_fresh_base (parameters:list (nat*runtime_type)) body :=
  Nat.max (list_max (map fst parameters)) (pk_region_max body).

(** The body of [packed_conv], rebuilt from the source body. *)
Definition pk_conv_body (ids:tq_ids) s (parameters:list (nat*runtime_type)) body : option structured_region :=
  let m:=pk_fresh_base parameters body in
  let '(rewritten,count):=pk_rewrite_region ids m body in
  if Nat.eqb count 1 then pk_insert_root (tid_nan (tqi_base ids)) (pk_root_constants s m) rewritten else None.

(** ** 4. The pack recognizer (premise forwarding, extract/public/program.ml)
    The canonical [pack_weights] stage: two binary32 memref parameters [(weight, packed)] and a body
    that [pg_source_check] accepts as the non-rounding gather of [pk_address_z] over [64*KC*NT*TAPS]
    words with [OC = 8*NT]. [KC], [NT], [OC] and [TAPS] are read from the divisors and multipliers of
    the index instructions 6, 4, 16 and 18; the check then validates every instruction. *)
Definition pk_index_constant root (prefix:list structured_instruction) position :=
  tc_root_constant root (tc_operand (nth position prefix (UnsupportedInstruction EmptyString)) 1) Index.
Definition pk_pack_params (body:structured_region) : option (Z*Z*Z*Z) :=
  match describe_serial_elementwise body with
  | Some d =>
    let prefix:=fst (pg_split pk_index_ops (elementwise_body d)) in let root:=elementwise_prefix d in
    match pk_index_constant root prefix 6,pk_index_constant root prefix 4,
      pk_index_constant root prefix 16,pk_index_constant root prefix 18 with
    | Some kc,Some nt,Some oc,Some taps => Some (kc,nt,oc,taps)
    | _,_,_,_ => None end
  | None => None end.
Definition pk_binary32_memrefb (ty:runtime_type) :=
  match ty with FloatingMemrefType Binary32 _ => true | _ => false end.
Definition pk_pack_function_checkb (parameters:list (nat*runtime_type)) body : option (Z*Z*Z*Z) :=
  match parameters with
  | [(input,tin);(output,tout)] =>
    match pk_pack_params body with
    | Some (kc,nt,oc,taps) =>
      if pk_binary32_memrefb tin && pk_binary32_memrefb tout &&
         (0<?kc)%Z && (0<?nt)%Z && (0<?taps)%Z && (oc=?8*nt)%Z &&
         pg_source_check (pk_geometry_z (64*kc*nt*taps)) input [(output,PgIndexedAddress pk_index_ops (pk_address_z kc nt oc taps))] body
      then Some (kc,nt,oc,taps) else None
    | None => None end
  | _ => None end.
Definition pk_pack_recognize (function:normalized_function) : option (Z*Z*Z*Z) :=
  match decode_normalized_function Index64 function with
  | Some decoded => pk_pack_function_checkb (decoded_function_parameters decoded) (decoded_body (decoded_function_region decoded))
  | None => None end.

(** [pk_pack_recognize_sound]: a recognized stage is the checked non-rounding gather of
    [pk_address_z] from its first parameter into its second. *)
Theorem pk_pack_recognize_sound : forall function kc nt oc taps,
  pk_pack_recognize function=Some (kc,nt,oc,taps) ->
  exists decoded input output tin tout,
    decode_normalized_function Index64 function=Some decoded /\
    decoded_function_parameters decoded=[(input,tin);(output,tout)] /\
    pk_binary32_memrefb tin=true /\ pk_binary32_memrefb tout=true /\
    (0<kc)%Z /\ (0<nt)%Z /\ (0<taps)%Z /\ oc=(8*nt)%Z /\
    pg_source_check (pk_geometry_z (64*kc*nt*taps)) input
      [(output,PgIndexedAddress pk_index_ops (pk_address_z kc nt oc taps))] (decoded_body (decoded_function_region decoded))=true.
Proof.
  intros function kc nt oc taps R. unfold pk_pack_recognize in R.
  destruct (decode_normalized_function Index64 function) as [decoded|] eqn:D; [|discriminate].
  unfold pk_pack_function_checkb in R.
  destruct (decoded_function_parameters decoded) as [|[input tin] [|[output tout] [|]]] eqn:P; try (cbn in R; discriminate R).
  destruct (pk_pack_params _) as [[[[k n] o] t]|]; [|discriminate].
  match type of R with (if ?c then _ else _)=_ => destruct c eqn:Cond; [|discriminate] end.
  injection R as <- <- <- <-.
  repeat rewrite andb_true_iff in Cond. destruct Cond as [[[[[[Bi Bo] K] N] T] O] G].
  apply Z.ltb_lt in K, N, T. apply Z.eqb_eq in O.
  exists decoded, input, output, tin, tout. repeat split; assumption.
Qed.

(** Every word a recognized pack stage stores is a source word: the premises of the source buffer
    hold, word for word, on the packed buffer. *)
Theorem pk_pack_recognized_words : forall cfg context parameters schema kc nt oc taps input output kernel
    values entries env fuel returned final,
  let memory:=listed_memory entries in let n:=(64*kc*nt*taps)%Z in
  pg_stage_check parameters schema (pk_geometry_z n) input
    [(output,PgIndexedAddress pk_index_ops (pk_address_z kc nt oc taps))] kernel=true ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env ->
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env memory=Returned (returned,final) ->
  exists src dst, env input=Some (FloatingMemrefBinding Binary32 src) /\
    env output=Some (FloatingMemrefBinding Binary32 dst) /\ view_extents dst=[n] /\
    (forall j, (0<=j<n)%Z -> exists i, (0<=i<n)%Z /\
      pg_at_word cfg final (view_allocation dst) j (tc_load_word cfg context memory src i)) /\
    (forall alloc, alloc<>view_allocation dst -> final alloc=memory alloc).
Proof.
  intros cfg context parameters schema kc nt oc taps input output kernel values entries env fuel returned final
    memory n Checked Contract Parameters C Run.
  destruct (phase_krsc_contract_words cfg context parameters schema (pk_geometry_z n)
    input output (PgIndexedAddress pk_index_ops (pk_address_z kc nt oc taps)) [] kernel values entries env fuel
    returned final Checked Contract Parameters ltac:(intros ? E; discriminate) C Run)
    as [views [Input [Outputs [Extents [_ [Written Frame]]]]]].
  assert (Member:In (output,PgIndexedAddress pk_index_ops (pk_address_z kc nt oc taps))
    [(output,PgIndexedAddress pk_index_ops (pk_address_z kc nt oc taps))]) by (left; reflexivity).
  exists (views input),(views output). split; [exact Input|]. split; [exact (proj1 (Outputs _ _ Member))|].
  split; [exact (Extents _ _ Member)|]. split.
  - intros j J. destruct (Written _ _ Member j J) as [Range Word].
    exists (pg_source_index (pk_geometry_z n) (PgIndexedAddress pk_index_ops (pk_address_z kc nt oc taps)) j).
    split; [exact Range|]. exact Word.
  - intros alloc Apart. apply Frame. cbn. intros [E|[]]. apply Apart. symmetry. exact E.
Qed.

(** ** 5. The expansion check *)

Definition pk_pack_kernel_checkb s (kernel:decoded_function) schema :=
  match decoded_function_parameters kernel with
  | [(input,_);(output,_)] =>
    pg_stage_check (decoded_function_parameters kernel) schema (pk_geometry s) input [(output,pk_phase s)]
      (decoded_body (decoded_function_region kernel))
  | _ => false end.

Definition pk_conv_kernel_checkb (ids:tq_ids) s (original candidate:decoded_function) :=
  list_equalb subgroup_origin_parameter_eqb (decoded_function_parameters candidate) (decoded_function_parameters original) &&
  match pk_conv_body ids s (decoded_function_parameters original) (decoded_body (decoded_function_region original)) with
  | Some body => structured_region_equalb (decoded_body (decoded_function_region candidate)) body
  | None => false end.

Definition pk_stage_arg_eqb (a b:pipeline_stage_arg) :=
  match a,b with
  | StageBufferArg x,StageBufferArg y => Nat.eqb x y
  | StageIndexArg x,StageIndexArg y => pipeline_index_arg_eqb x y
  | StageFloatArg x,StageFloatArg y => Nat.eqb x y
  | _,_ => false end.
Lemma pk_stage_arg_eqb_spec : forall a b, pk_stage_arg_eqb a b=true <-> a=b.
Proof.
  intros [x|x|x] [y|y|y]; cbn; split; intro H; try discriminate; try congruence.
  - apply Nat.eqb_eq in H. subst. reflexivity.
  - injection H as ->. apply Nat.eqb_refl.
  - apply pipeline_index_arg_eqb_spec in H. subst. reflexivity.
  - injection H as ->. apply pipeline_index_arg_eqb_spec. reflexivity.
  - apply Nat.eqb_eq in H. subst. reflexivity.
  - injection H as ->. apply Nat.eqb_refl.
Qed.

Fixpoint pk_replace_nth {A} (n:nat) (x:A) (xs:list A) : list A :=
  match xs,n with
  | [],_ => []
  | _::rest,O => x::rest
  | y::rest,S k => y::pk_replace_nth k x rest
  end.

(** The calls: [pack_weights(w, wp)] reads position 0 and writes position 1, [w] is the source's weight
    argument, [wp] is an internal buffer of [N] words, and [packed_conv] is called as the source with
    [wp] at the weight position. *)
Definition pk_calls_checkb (prog':pipeline_program) s weight (original c_pack c_conv:pipeline_stage_call) :=
  match nth_error (psc_args original) weight,psc_args c_pack with
  | Some (StageBufferArg w),[StageBufferArg w';StageBufferArg wp] =>
    Nat.eqb w w' && list_equalb Nat.eqb (psc_reads c_pack) [0] && list_equalb Nat.eqb (psc_writes c_pack) [1] &&
    list_equalb pk_stage_arg_eqb (psc_args c_conv) (pk_replace_nth weight (StageBufferArg wp) (psc_args original)) &&
    list_equalb Nat.eqb (psc_reads c_conv) (psc_reads original) &&
    list_equalb Nat.eqb (psc_writes c_conv) (psc_writes original) &&
    buffer_is_internalb prog' wp && buffer_extent_matchesb prog' wp (tc_fast_z (pk_words s))
  | _,_ => false end.

Definition program_expand_phase_pack_check target (prog':pipeline_program) (original_call:pipeline_stage_call)
    (original:source_pipeline_component target) (cands:list (source_pipeline_component target))
    (cand_calls:list pipeline_stage_call) : bool :=
  pipeline_program_wfb prog' &&
  let k0:=pipeline_component_kernel target original in
  match tq_source_recipe k0 with
  | Some (_,ids,s,(_,weight,_,_)) =>
    tb_shape_validb s &&
    match cands,cand_calls with
    | [pack;conv],[c_pack;c_conv] =>
      pk_pack_kernel_checkb s (pipeline_component_kernel target pack) (session_schema target (pipeline_session target pack)) &&
      pk_conv_kernel_checkb ids s k0 (pipeline_component_kernel target conv) &&
      pk_calls_checkb prog' s weight original_call c_pack c_conv
    | _,_ => false end
  | None => false end.

(** [program_expand_phase_pack_check_sound]: an accepted expansion is the split described in the
    header: the source is a phase template of an eligible block-tap shape [s]; the pack candidate is
    the checked gather of [pk_address s] from its first into its second parameter; the packed
    convolution has the source's parameters and the rebuilt body [pk_conv_body]; and the calls route
    the source's weights through a fresh internal buffer [wp] of [N] words. *)
Theorem program_expand_phase_pack_check_sound : forall target prog' original_call original cands cand_calls,
  program_expand_phase_pack_check target prog' original_call original cands cand_calls=true ->
  pipeline_program_wfb prog'=true /\
  exists syntax ids s positions pack conv c_pack c_conv w wp input output tin tout,
    let k0:=pipeline_component_kernel target original in
    let kp:=pipeline_component_kernel target pack in
    let kc:=pipeline_component_kernel target conv in
    let weight:=snd (fst (fst positions)) in
    tq_source_recipe k0=Some (syntax,ids,s,positions) /\ tb_shape_validb s=true /\
    cands=[pack;conv] /\ cand_calls=[c_pack;c_conv] /\
    decoded_function_parameters kp=[(input,tin);(output,tout)] /\
    pg_stage_check (decoded_function_parameters kp) (session_schema target (pipeline_session target pack))
      (pk_geometry s) input [(output,pk_phase s)] (decoded_body (decoded_function_region kp))=true /\
    decoded_function_parameters kc=decoded_function_parameters k0 /\
    pk_conv_body ids s (decoded_function_parameters k0) (decoded_body (decoded_function_region k0))=
      Some (decoded_body (decoded_function_region kc)) /\
    nth_error (psc_args original_call) weight=Some (StageBufferArg w) /\
    psc_args c_pack=[StageBufferArg w;StageBufferArg wp] /\ psc_reads c_pack=[0] /\ psc_writes c_pack=[1] /\
    psc_args c_conv=pk_replace_nth weight (StageBufferArg wp) (psc_args original_call) /\
    psc_reads c_conv=psc_reads original_call /\ psc_writes c_conv=psc_writes original_call /\
    buffer_is_internalb prog' wp=true /\ buffer_extent_matchesb prog' wp (Z.of_nat (pk_words s))=true.
Proof.
  intros target prog' original_call original cands cand_calls H.
  unfold program_expand_phase_pack_check in H. apply andb_true_iff in H as [Wf H]. split; [exact Wf|].
  destruct (tq_source_recipe (pipeline_component_kernel target original)) as [[[[syntax ids] s] [[[i weight] o] r]]|] eqn:Recipe;
    [|discriminate].
  apply andb_true_iff in H as [V H].
  destruct cands as [|pack [|conv [|]]]; try discriminate.
  destruct cand_calls as [|c_pack [|c_conv [|]]]; try discriminate.
  repeat rewrite andb_true_iff in H. destruct H as [[Pack Conv] Calls].
  unfold pk_pack_kernel_checkb in Pack.
  destruct (decoded_function_parameters (pipeline_component_kernel target pack)) as [|[input tin] [|[output tout] [|]]] eqn:Pp;
    try (cbn in Pack; discriminate Pack).
  unfold pk_conv_kernel_checkb in Conv. apply andb_true_iff in Conv as [Params Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in Params.
  destruct (pk_conv_body _ _ _ _) as [body|] eqn:Rebuilt; [|discriminate].
  apply structured_region_equalb_spec in Body.
  unfold pk_calls_checkb in Calls.
  destruct (nth_error (psc_args original_call) weight) as [[w| |]|] eqn:Wt; try discriminate.
  destruct (psc_args c_pack) as [|[w'| |] [|[wp| |] [|]]] eqn:Ap; try discriminate.
  repeat rewrite andb_true_iff in Calls. destruct Calls as [[[[[[[Ew Rp] Wp] Ac] Rc] Wc] Int] Ext].
  apply Nat.eqb_eq in Ew. subst w'.
  apply (list_equalb_spec _ _ Nat.eqb_eq) in Rp, Wp, Rc, Wc.
  apply (list_equalb_spec _ _ pk_stage_arg_eqb_spec) in Ac.
  rewrite tc_fast_z_spec in Ext.
  exists syntax, ids, s, (i,weight,o,r), pack, conv, c_pack, c_conv, w, wp, input, output, tin, tout.
  cbn zeta. cbn [fst snd].
  rewrite <- Body in Rebuilt.
  repeat split; first [assumption | reflexivity | rewrite Pp; exact Pack].
Qed.

(** [program_expand_phase_pack_sound]: in an accepted expansion, every execution of the pack candidate
    under its contract stores the source's weights in the block-tap layout: the word at
    [tb_pack s ic oc u] of [wp] is the source word [(ic*OC + oc)*TAPS + u], so the caller-layout view
    [tb_weight_view s] of [wp] is the source weight buffer on [0, N) ([phase_pack_view_inverse]), and
    every word of [wp] is a word of the source buffer ([phase_pack_premise_transfer]). *)
Theorem program_expand_phase_pack_sound : forall target prog' original_call original cands cand_calls,
  program_expand_phase_pack_check target prog' original_call original cands cand_calls=true ->
  exists syntax ids s positions pack conv,
    tq_source_recipe (pipeline_component_kernel target original)=Some (syntax,ids,s,positions) /\
    tb_shape_validb s=true /\ cands=[pack;conv] /\
    let kp:=pipeline_component_kernel target pack in
    let schema:=session_schema target (pipeline_session target pack) in
    forall cfg context values entries env fuel returned final,
      input_contract_valid Index64 cfg (map snd (decoded_function_parameters kp)) schema values entries ->
      parameter_environment (decoded_function_parameters kp) values env ->
      check_execution_context Index64 context=Returned tt ->
      eval_region_in_context fuel Index64 cfg context ReturnExit [] (decoded_body (decoded_function_region kp)) env
        (listed_memory entries)=Returned (returned,final) ->
      exists src dst,
        (forall j, j<pk_words s -> pk_unpack s j<pk_words s /\
          pg_at_word cfg final (view_allocation dst) (Z.of_nat j)
            (tc_load_word cfg context (listed_memory entries) src (Z.of_nat (pk_unpack s j)))) /\
        (forall ic oc u, ic<tq_in_channels s -> oc<tq_out_channels s -> u<tq_taps s ->
          pg_at_word cfg final (view_allocation dst) (Z.of_nat (tb_pack s ic oc u))
            (tc_load_word cfg context (listed_memory entries) src (Z.of_nat ((ic*tq_out_channels s+oc)*tq_taps s+u)))) /\
        (forall alloc, alloc<>view_allocation dst -> final alloc=listed_memory entries alloc).
Proof.
  intros target prog' original_call original cands cand_calls H.
  destruct (program_expand_phase_pack_check_sound _ _ _ _ _ _ H) as [_ Facts].
  destruct Facts as [syntax [ids [s [positions [pack [conv [c_pack [c_conv [w [wp [input [output [tin [tout Facts]]]]]]]]]]]]]].
  cbn zeta in Facts.
  destruct Facts as [Recipe [V [Cands [_ [Params [Check _]]]]]].
  exists syntax, ids, s, positions, pack, conv. split; [exact Recipe|]. split; [exact V|]. split; [exact Cands|].
  cbn zeta. intros cfg context values entries env fuel returned final Contract Env C Run.
  destruct (phase_pack_stage_words cfg context _ _ s input output _ values entries env fuel returned final
    V Check Contract Env C Run) as [src [dst [_ [_ [_ [Words [Coords Frame]]]]]]].
  exists src, dst. split; [exact Words|]. split; [exact Coords|exact Frame].
Qed.
