(** Relate each decoded channel store of one pixel to the native word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Reals.Reals Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding ExecutionOutcome FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext Memref.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingSubtraction PolicyOperations.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution CompactChannelFootprint.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactArithmetic CompactChannel CompactTailRow CompactTailSerial
  CompactTailGather CompactTailPixel CompactTailEffects.
Import ListNotations.
Local Open Scope Z_scope.

Lemma l49_channel_term_pairs : forall (A B:Type) ids (values:nat->B) (read:A->B->Prop) order,
  Forall2 read ids (map values order) ->
  Forall (fun channel=>(channel<64)%nat) order ->
  Forall2 (fun '(channel,id) expected=>channel=expected /\ (channel<64)%nat /\ read id (values channel))
    (List.combine order ids) order.
Proof.
  intros A B ids values read order. revert ids.
  induction order as [|channel rest IH];intros ids Read Bounds.
  - constructor.
  - destruct ids as [|id more];[inversion Read|].
    apply Forall2_cons_iff in Read as [Word Next]. apply Forall_cons_iff in Bounds as [Bound Later].
    cbn [List.combine]. constructor;[now repeat split|now apply IH].
Qed.

Lemma l49_forall2_results : forall (A B:Type) (relation:A->B->Prop) left right,
  Forall2 relation left right -> Forall (fun b=>exists a,relation a b) right.
Proof. intros A B relation left right Related. induction Related;constructor;eauto. Qed.

Definition l49_pixel_words hw logits batch pixel :=
  map (fun channel=>(l49_store_index batch pixel channel,l49_native_channel_word hw logits channel)) (seq 0 64).

Theorem l49_decoded_pixel_writes : forall cfg context program initial final memory fuel remaining state
    root output output_view outside denominator terms stores completed logits spread batch pixel,
  let hw:=config_hardware cfg in
  let serial:=l49_row_term hw logits (fun _=>l49_serial_maximum logits) in
  let native:=l49_row_term hw logits (l49_owned_maximum logits) in
  fp32_hardware_documented hw ->
  (forall j,(j<64)%nat -> policy_finite (logits j)) ->
  (forall a b,(a<64)%nat -> (b<64)%nat -> (fp32_word_real (logits a)-fp32_word_real (logits b)<=spread)%R) ->
  (forall c,(c<64)%nat ->
    let prob:=l49_native_probability hw native c in
    let div:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 prob)) in
    policy_finite prob /\ (bpow radix2 (-126)<=Rabs (fp32_word_real div)<bpow radix2 126)%R) ->
  (batch<16)%nat -> 0<=pixel<131072 ->
  eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state)) ->
  l49_root_index_values root final ->
  (forall identity word,In (FloatingInstruction identity (FloatConstant Binary32 word) []) root ->
    vcr_read_word final identity word) ->
  final output=Some (FloatingMemrefBinding Binary32 output_view) ->
  l49_index_value final outside (Z.of_nat batch*8388608+pixel) ->
  view_element output_view=Store32 -> view_offset output_view=0 -> view_strides output_view=[1] ->
  (exists prefix,program=prefix++stores) ->
  Forall2 (vcr_read_word final) terms (map serial (seq 0 64)) ->
  vcr_read_word final denominator (l49_sum_word serial) ->
  vcr_traverse (fun '(channel,term)=>vcr_channel_store root output outside denominator channel term)
    (List.combine (seq 0 64) terms) stores=Some (completed,[]) ->
  Forall2 (fun instruction channel=>l49_matched_store final output (l49_store_index batch pixel channel)
    (l49_native_channel_word hw logits channel) instruction) (vcr_stores stores) (seq 0 64) /\
  (forall channel,(channel<64)%nat -> exists rest,
    l49_serial_output_write cfg context fuel initial memory remaining final state output_view
      (l49_store_index batch pixel channel) (l49_native_channel_word hw logits channel) rest).
Proof.
  intros cfg context program initial final memory fuel remaining state root output output_view outside denominator terms stores
    completed logits spread batch pixel hw serial native Documented Finite Span Divisor Batch Pixel Run IndexConstants
    WordConstants Output Outside Width Offset Stride Prefix Terms Total Check.
  set (check:=fun '(channel,term)=>vcr_channel_store root output outside denominator channel term).
  set (interpret:=fun '(channel,term) expected=>channel=expected /\ (channel<64)%nat /\
    vcr_read_word final term (serial channel)).
  set (publication:=fun channel=>exists rest,
    l49_serial_output_write cfg context fuel initial memory remaining final state output_view
      (l49_store_index batch pixel channel) (l49_native_channel_word hw logits channel) rest).
  set (relate:=fun instruction channel=>l49_matched_store final output (l49_store_index batch pixel channel)
    (l49_native_channel_word hw logits channel) instruction /\ publication channel).
  assert (Inputs:Forall2 interpret (List.combine (seq 0 64) terms) (seq 0 64)).
  { apply l49_channel_term_pairs;[exact Terms|]. apply Forall_forall. intros channel InRange.
    apply in_seq in InRange. lia. }
  assert (ExecStore:forall source code (result:unit) rest channel,
    (exists prefix,program=prefix++code) -> check source code=Some (result,rest) -> interpret source channel ->
    (exists consumed,code=consumed++rest) /\
    exists instruction,vcr_stores code=instruction::vcr_stores rest /\ relate instruction channel).
  { intros [channel term] code [] rest expected [prefix Before] Store [<- [Bound Term]].
    pose proof Run as LocalRun. rewrite Before in LocalRun.
    destruct (l49_serial_channel_store root output outside denominator channel term code rest prefix
      fuel cfg context initial memory remaining final state output_view batch pixel (serial channel) (l49_sum_word serial)
      Batch Bound Pixel Store LocalRun IndexConstants WordConstants Term Total Output Outside Width Offset Stride)
      as (used & word & instruction & Consumed & At & Matched & Arithmetic & Written).
    destruct (Divisor channel Bound) as [Prob Magnitude].
    pose proof (l49_native_channel_matches_serial hw logits spread channel
      Documented Finite Span Bound Prob Magnitude) as Native.
    change (l49_serial_channel_word hw logits channel=Some word) in Arithmetic.
    rewrite Arithmetic in Native. injection Native as ->.
    split;[now exists used|]. exists instruction. split;[exact At|].
    split;[exact Matched|now exists rest]. }
  destruct (vcr_traverse_store_trace (nat*nat) unit nat check interpret relate program
    (List.combine (seq 0 64) terms) (seq 0 64) stores completed [] ExecStore Prefix Inputs Check)
    as [trace [Locations Published]].
  cbn [vcr_stores filter] in Locations. rewrite app_nil_r in Locations. rewrite Locations.
  split.
  { eapply (@Forall2_impl structured_instruction nat relate);
      [intros instruction channel [Matched _];exact Matched|exact Published]. }
  apply l49_forall2_results in Published. rewrite Forall_forall in Published.
  intros channel Bound. assert (InRange:In channel (seq 0 64)) by (apply in_seq;lia).
  destruct (Published channel InRange) as [instruction [_ Witness]]. exact Witness.
Qed.

Theorem l49_decoded_pixel_native_words : forall cfg context steps initial final memory fuel remaining state
    root phases inputs bias bias_view output output_view b p batch pixel spread,
  let hw:=config_hardware cfg in
  let logits:=l49_pixel_logit cfg context memory inputs bias_view (Z.of_nat batch) pixel in
  let terms:=l49_row_term hw logits (l49_owned_maximum logits) in
  fp32_hardware_documented hw ->
  (batch<16)%nat -> 0<=pixel<131072 ->
  eval_instruction_prefix fuel Index64 cfg context steps initial memory=Returned (remaining,(final,state)) ->
  forallb (vcr_pixel_memoryb output) steps=true ->
  initial output=Some (FloatingMemrefBinding Binary32 output_view) ->
  view_element output_view=Store32 -> view_offset output_view=0 -> view_strides output_view=[1] ->
  l49_root_index_values root final ->
  (forall identity word,In (FloatingInstruction identity (FloatConstant Binary32 word) []) root ->
    vcr_read_word final identity word) ->
  Forall2 (l49_gather_view final output_view) phases inputs -> length inputs=8%nat ->
  l49_gather_view final output_view bias bias_view ->
  l49_index_value final b (Z.of_nat batch) -> l49_index_value final p pixel ->
  vcr_pixel root phases bias output b p steps=Some (tt,[]) ->
  (forall j,(j<64)%nat -> policy_finite (logits j)) ->
  (forall a b,(a<64)%nat -> (b<64)%nat -> (fp32_word_real (logits a)-fp32_word_real (logits b)<=spread)%R) ->
  (forall ch,(ch<64)%nat ->
    let prob:=l49_native_probability hw terms ch in
    let div:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 prob)) in
    policy_finite prob /\ (bpow radix2 (-126)<=Rabs (fp32_word_real div)<bpow radix2 126)%R) ->
  Forall2 (fun instruction channel=>l49_matched_store final output (l49_store_index batch pixel channel)
    (l49_native_channel_word hw logits channel) instruction) (vcr_stores steps) (seq 0 64) /\
  (forall channel,(channel<64)%nat -> exists rest,
    l49_serial_output_write cfg context fuel initial memory remaining final state output_view
      (l49_store_index batch pixel channel) (l49_native_channel_word hw logits channel) rest) /\
  state=l49_apply_words cfg output_view memory (l49_pixel_words hw logits batch pixel).
Proof.
  intros cfg context steps initial final memory fuel remaining state root phases inputs bias bias_view output output_view
    b p batch pixel spread hw logits terms Documented Batch Pixel Run Allowed Target Width Offset Stride
    Constants WordConstants Views Count Bias B P Match Finite Span Divisor.
  assert (BatchRange:0<=Z.of_nat batch<16) by lia.
  assert (Output:final output=Some (FloatingMemrefBinding Binary32 output_view)).
  { eapply instruction_prefix_preserves_existing;[exact Run|exact Target]. }
  assert (Running:exists f ctx env cells n result,
    eval_instruction_prefix f Index64 cfg ctx steps env cells=Returned (n,(final,result))).
  { now exists fuel,context,initial,memory,remaining,state. }
  destruct (l49_decoded_pixel_logits cfg context steps initial final memory fuel remaining state root phases inputs
    bias bias_view output output_view b p (Z.of_nat batch) pixel Run Allowed Target Constants Views Count Bias
    BatchRange Pixel B P Match) as (addresses & input & reduce & Outside & Prefix & FirstTrace & Logits & Finish).
  destruct (l49_decoded_pixel_reductions cfg steps final root output (vcr_output_pixel addresses) input logits reduce
    Running Prefix Logits Finite Finish) as (words & denominator & stores & completed & First & LastTrace & Words & Sum & Writes).
  destruct (l49_decoded_pixel_writes cfg context steps initial final memory fuel remaining state root output output_view
    (vcr_output_pixel addresses) denominator words stores completed logits spread batch pixel Documented Finite Span
    Divisor Batch Pixel Run Constants WordConstants Output Outside Width Offset Stride First Words Sum Writes) as [Trace Published].
  rewrite <-LastTrace,<-FirstTrace in Trace.
  split;[exact Trace|]. split;[exact Published|].
  eapply l49_decoded_prefix_applies_words;try eassumption.
  unfold l49_pixel_words. clear -Trace.
  induction Trace as [|instruction channel instructions channels Head Tail IH].
  - constructor.
  - cbn [map]. now constructor.
Qed.
