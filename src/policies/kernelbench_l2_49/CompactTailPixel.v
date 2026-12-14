(** Read the actual decoded pixel's logit words in ascending channel order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding ExecutionOutcome FloatingBits FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution CompactChannelFootprint.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactChannel CompactTailAddress CompactTailRow CompactTailSerial CompactTailGather.
Import ListNotations.
Local Open Scope Z_scope.

Definition l49_pixel_phase pixel :=
  l49_phase_ordinal ((pixel/4096) mod 2 =? 1) (((pixel/64) mod 64) mod 2 =? 1) ((pixel mod 64) mod 2 =? 1).
Definition l49_pixel_compact_base batch pixel :=
  ((((batch*16+(pixel/4096)/2)*32+((pixel/64) mod 64)/2)*32+(pixel mod 64)/2)*64).

Lemma l49_pixel_compact_base_range : forall batch pixel,
  0<=batch<16 -> 0<=pixel<131072 -> 0<=l49_pixel_compact_base batch pixel<16777216.
Proof.
  intros batch pixel B P. unfold l49_pixel_compact_base.
  assert (Depth:0<=pixel/4096<32) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  assert (Height:0<=(pixel/64) mod 64<64) by (apply Z.mod_pos_bound;lia).
  assert (Width:0<=pixel mod 64<64) by (apply Z.mod_pos_bound;lia).
  assert (D:0<=(pixel/4096)/2<16) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  assert (H:0<=((pixel/64) mod 64)/2<32) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  assert (W:0<=(pixel mod 64)/2<32) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  lia.
Qed.

Lemma l49_pixel_native_digits : forall pixel,
  (pixel<131072)%nat ->
  l49_output_digits pixel=((pixel/4096,(pixel/64) mod 64),pixel mod 64)%nat.
Proof.
  intros pixel Range. unfold l49_output_digits.
  rewrite !Nat.shiftr_div_pow2.
  change ((Nat.land (pixel/4096) (Nat.ones 5),Nat.land (pixel/64) (Nat.ones 6),Nat.land pixel (Nat.ones 6))%nat
    = ((pixel/4096,(pixel/64) mod 64),pixel mod 64)%nat).
  rewrite !Nat.land_ones. change (2^5)%nat with 32%nat. change (2^6)%nat with 64%nat.
  rewrite (Nat.mod_small (pixel/4096) 32) by (apply Nat.Div0.div_lt_upper_bound;exact Range).
  reflexivity.
Qed.

Lemma l49_parity_weight : forall n weight,
  (if (Z.of_nat (n mod 2) =? 1)%Z then weight else 0)%nat = (weight*(n mod 2))%nat.
Proof.
  intros n weight. pose proof (Nat.mod_upper_bound n 2 ltac:(lia)) as Range.
  destruct (Z.of_nat (n mod 2)=?1) eqn:One.
  - apply Z.eqb_eq in One. assert ((n mod 2=1)%nat) by lia. now rewrite H,Nat.mul_1_r.
  - apply Z.eqb_neq in One. assert ((n mod 2=0)%nat) by lia. now rewrite H,Nat.mul_0_r.
Qed.

Theorem l49_pixel_native_mapping : forall batch pixel,
  (pixel<131072)%nat ->
  let '(depth,height,width):=l49_output_digits pixel in
  l49_pixel_phase (Z.of_nat pixel)=l49_parity_bits depth height width /\
  l49_pixel_compact_base (Z.of_nat batch) (Z.of_nat pixel)=
    Z.of_nat (((batch*16+depth/2)*32+height/2)*32+width/2)*64.
Proof.
  intros batch pixel Range. rewrite l49_pixel_native_digits by exact Range. cbn beta iota.
  split.
  - unfold l49_pixel_phase,l49_phase_ordinal. rewrite l49_parity_bits_decode.
    change (4096%Z) with (Z.of_nat 4096). change (64%Z) with (Z.of_nat 64).
    change (2%Z) with (Z.of_nat 2).
    rewrite <-!Nat2Z.inj_div,<-!Nat2Z.inj_mod,!l49_parity_weight. lia.
  - unfold l49_pixel_compact_base.
    repeat first [rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_mul|rewrite Nat2Z.inj_div|rewrite Nat2Z.inj_mod].
    reflexivity.
Qed.

Lemma l49_read_finite_words : forall final identities words,
  Forall2 (vcr_read_word final) identities words ->
  Forall policy_finite words ->
  Forall2 (vcr_read_finite final) identities words.
Proof.
  intros final identities words Read. induction Read as [|identity word ids words [Value Raw] Read IH];intro Finite.
  - constructor.
  - apply Forall_cons_iff in Finite as [Word Rest]. constructor;[now split|now apply IH].
Qed.

Theorem l49_decoded_pixel_reductions : forall cfg program final root output outside input (logits:nat->Z) code,
  (exists fuel context initial memory remaining state,
    eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state))) ->
  (exists prefix,program=prefix++code) ->
  Forall2 (vcr_read_word final) input (map logits (seq 0 64)) ->
  (forall channel,(channel<64)%nat -> policy_finite (logits channel)) ->
  vcr_channel_finish root output outside input code=Some (tt,[]) ->
  exists terms denominator stores completed,
  let computed:=l49_row_term (config_hardware cfg) logits (fun _=>l49_serial_maximum logits) in
  (exists prefix,program=prefix++stores) /\
  vcr_stores code=vcr_stores stores /\
  Forall2 (vcr_read_word final) terms (map computed (seq 0 64)) /\
  vcr_read_word final denominator (l49_sum_word computed) /\
  vcr_traverse (fun '(channel,term)=>vcr_channel_store root output outside denominator channel term)
    (List.combine (seq 0 64) terms) stores=Some (completed,[]).
Proof.
  intros cfg program final root output outside input logits code Run Prefix Read Finite Checked.
  assert (Logits:Forall2 (vcr_read_finite final) input (map logits (seq 0 64))).
  { apply l49_read_finite_words;[exact Read|]. apply Forall_forall. intros word Member.
    apply in_map_iff in Member as [channel [<- Inside]]. apply in_seq in Inside. apply Finite. lia. }
  unfold vcr_channel_finish,vcr_bind in Checked.
  destruct (vcr_reduce 6 vcr_max input code) as [[maximum after_max]|] eqn:Max;[|discriminate].
  destruct (vcr_traverse (vcr_shift_term maximum) input after_max) as [[terms after_terms]|] eqn:Terms;[|discriminate].
  destruct (vcr_reduce 6 (vcr_fp_op ComputeAdd) terms after_terms) as [[denominator stores]|] eqn:Total;[|discriminate].
  destruct (l49_checked_serial_row cfg program final Run logits input maximum terms denominator code
    after_max after_terms stores Prefix Logits Max Terms Total) as [Stores [_ [Words Sum]]].
  destruct (vcr_traverse (fun '(channel,term)=>vcr_channel_store root output outside denominator channel term)
    (List.combine (seq 0 64) terms) stores) as [[done rest]|] eqn:Writes;[|discriminate].
  cbn [vcr_return] in Checked. injection Checked as <-.
  exists terms,denominator,stores,done. split;[exact Stores|].
  split.
  { rewrite (vcr_readonly_reduce 6 vcr_max input vcr_readonly_max _ _ _ Max).
    rewrite (vcr_readonly_traverse _ _ (vcr_shift_term maximum) input (vcr_readonly_shift maximum) _ _ _ Terms).
    exact (vcr_readonly_reduce 6 (vcr_fp_op ComputeAdd) terms
      ltac:(intros;apply vcr_readonly_instruction;reflexivity) _ _ _ Total). }
  split;[exact Words|]. split;[exact Sum|exact Writes].
Qed.

Definition l49_pixel_logit cfg context memory inputs bias batch pixel channel :=
  let words:=map (fun descriptor=>tc_load_word cfg context memory descriptor
    (l49_pixel_compact_base batch pixel+Z.of_nat channel)) inputs in
  policy_binary ComputeAdd (nth (l49_pixel_phase pixel) words 0)
    (tc_load_word cfg context memory bias (Z.of_nat channel)).

Theorem l49_decoded_pixel_logits : forall cfg context steps initial final memory fuel remaining state
    root phases inputs bias bias_view output output_view b p batch pixel,
  eval_instruction_prefix fuel Index64 cfg context steps initial memory=Returned (remaining,(final,state)) ->
  forallb (vcr_pixel_memoryb output) steps=true ->
  initial output=Some (FloatingMemrefBinding Binary32 output_view) ->
  l49_root_index_values root final ->
  Forall2 (l49_gather_view final output_view) phases inputs -> length inputs=8%nat ->
  l49_gather_view final output_view bias bias_view ->
  0<=batch<16 -> 0<=pixel<131072 -> l49_index_value final b batch -> l49_index_value final p pixel ->
  vcr_pixel root phases bias output b p steps=Some (tt,[]) ->
  exists addresses logits reduce,
  l49_index_value final (vcr_output_pixel addresses) (batch*8388608+pixel) /\
  (exists prefix,steps=prefix++reduce) /\
  vcr_stores steps=vcr_stores reduce /\
  Forall2 (vcr_read_word final) logits (map (l49_pixel_logit cfg context memory inputs bias_view batch pixel) (seq 0 64)) /\
  vcr_channel_finish root output (vcr_output_pixel addresses) logits reduce=Some (tt,[]).
Proof.
  intros cfg context steps initial final memory fuel remaining state root phases inputs bias bias_view output output_view
    b p batch pixel Run Allowed Target Constants Views Count Bias Batch Pixel B P Check.
  assert (Execute:exists f ctx env cells n result,
    eval_instruction_prefix f Index64 cfg ctx steps env cells=Returned (n,(final,result))).
  { now exists fuel,context,initial,memory,remaining,state. }
  assert (Running:exists f n result,
    eval_instruction_prefix f Index64 cfg context steps initial memory=Returned (n,(final,result))).
  { now exists fuel,remaining,state. }
  unfold vcr_pixel at 1 in Check. unfold vcr_bind at 1 in Check.
  destruct (vcr_addresses root b p steps) as [[addresses code]|] eqn:Addresses;[|discriminate].
  destruct (l49_decoded_addresses cfg steps final root Execute Constants b p steps addresses code batch pixel
    ltac:(now exists []) Batch Pixel B P Addresses) as (Prefix & Deep & High & Wide & Packed & Outside).
  unfold vcr_bind at 1 in Check.
  destruct (vcr_traverse (vcr_channel_logit root phases bias (vcr_input_pixel addresses) (vcr_parity_w addresses)
    (vcr_parity_h addresses) (vcr_parity_d addresses)) (seq 0 64) code) as [[logits reduce]|] eqn:Logits;[|discriminate].
  set (word:=l49_pixel_logit cfg context memory inputs bias_view batch pixel).
  set (interpret:=fun channel expected=>(channel<64)%nat /\ expected=word channel).
  assert (Words:Forall2 interpret (seq 0 64) (map word (seq 0 64))).
  { assert (All:Forall (fun channel=>(channel<64)%nat) (seq 0 64)).
    { apply Forall_forall. intros channel Inside. apply in_seq in Inside. lia. }
    clear -All. induction All as [|channel channels Bound All IH].
    - constructor.
    - cbn [map]. constructor;[now split|exact IH]. }
  destruct (vcr_traverse_preserves_relation nat nat Z (vcr_channel_logit root phases bias (vcr_input_pixel addresses)
    (vcr_parity_w addresses) (vcr_parity_h addresses) (vcr_parity_d addresses)) interpret
    (vcr_read_word final) steps (seq 0 64) (map word (seq 0 64)) code logits reduce
    ltac:(intros channel code' result rest expected Before Logit [Channel ->];
      exact (l49_decoded_channel_logit cfg context steps initial final memory output output_view Running Allowed Target
        root phases inputs bias bias_view (vcr_input_pixel addresses) (vcr_parity_d addresses) (vcr_parity_h addresses)
        (vcr_parity_w addresses) _ _ _ (l49_pixel_compact_base batch pixel) channel code' result rest
        Constants Views Count Bias Packed (l49_pixel_compact_base_range _ _ Batch Pixel) Channel Deep High Wide Before Logit))
    Prefix Words Logits) as [Consumed Values].
  exists addresses,logits,reduce. split;[exact Outside|].
  split;[exact (vcr_program_suffix _ _ _ Prefix Consumed)|]. split.
  { rewrite (vcr_readonly_addresses root b p _ _ _ Addresses).
    eapply vcr_readonly_traverse;[intro;apply vcr_readonly_logit|exact Logits]. }
  now split.
Qed.
