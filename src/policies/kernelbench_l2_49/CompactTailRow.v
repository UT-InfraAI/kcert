(** Word equality of the compact native row and the corresponding serial
    arithmetic graph. Lane-local ties can differ in zero sign. *)
From Stdlib Require Import ZArith.ZArith Lists.List Reals.Reals Logic.FunctionalExtensionality Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar StructuredIR ExecutionOutcome FloatingCompute FloatingOps FloatingHardware.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingSubtraction PolicyOperations PolicySelection PolicySoftmaxWords.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactChannel CompactMaximum CompactArithmetic.
Local Open Scope nat_scope.

Definition l49_serial_maximum logits :=
  warp_row_root 5 policy_max_step (l49_pair policy_max_step logits).

Definition l49_owned_maximum logits channel :=
  l49_xor_value policy_max_step (l49_pair policy_max_step logits) 5 (channel mod 32).

Definition l49_exp_word hw word :=
  match floating_hardware_compute hw HardwareFP32ExpV1 word with
  | Some exponential=>exponential | None=>0%Z end.

Definition l49_row_term hw logits largest channel :=
  if channel<?64 then l49_exp_word hw (policy_subtract (logits channel) (largest channel)) else 0%Z.

Lemma l49_row_terms_equal : forall hw logits spread,
  fp32_hardware_documented hw ->
  (forall j,j<64 -> policy_finite (logits j)) ->
  (forall a b,a<64 -> b<64 -> (fp32_word_real (logits a)-fp32_word_real (logits b)<=spread)%R) ->
  l49_row_term hw logits (l49_owned_maximum logits)=
  l49_row_term hw logits (fun _=>l49_serial_maximum logits).
Proof.
  intros hw logits spread Documented Finite Span.
  apply functional_extensionality. intro channel. unfold l49_row_term.
  destruct (channel<?64) eqn:Channel;[|reflexivity]. apply Nat.ltb_lt in Channel.
  set (owner:=channel mod 32).
  assert (Lane:owner<32) by (apply Nat.mod_upper_bound;lia).
  destruct (l49_xor_channel_maximum logits spread owner Lane Finite Span) as [Native [[a [A NativeTip]] NativeMax]].
  destruct (l49_channel_maximum logits spread Finite Span) as [Serial [[b [B SerialTip]] SerialMax]].
  assert (Same:fp32_word_real (l49_owned_maximum logits channel)=fp32_word_real (l49_serial_maximum logits)).
  { destruct (NativeMax b B) as [_ [Below _]]. destruct (SerialMax a A) as [_ [Above _]].
    fold (l49_owned_maximum logits channel) in NativeTip,Below.
    fold (l49_serial_maximum logits) in SerialTip,Above.
    rewrite SerialTip in Below. rewrite NativeTip in Above. now apply Rle_antisym. }
  unfold l49_exp_word. rewrite (l49_hardware_shift_same_maximum hw (logits channel)
    (l49_owned_maximum logits channel) (l49_serial_maximum logits)) by auto.
  reflexivity.
Qed.

Definition l49_native_probability hw terms channel :=
  let total:=l49_xor_value policy_add (l49_pair policy_add terms) 5 (channel mod 32) in
  policy_multiply (terms channel) (hardware_rcp hw total).

Definition l49_native_channel_word hw logits channel :=
  let terms:=l49_row_term hw logits (l49_owned_maximum logits) in
  let probability:=l49_native_probability hw terms channel in
  let power:=l49_exp_word hw (floating_compute_flip_sign Binary32 probability) in
  hardware_rcp hw (l49_div_denominator power).

Definition l49_serial_channel_word hw logits channel :=
  let terms:=l49_row_term hw logits (fun _=>l49_serial_maximum logits) in
  vcr_activation_word hw (terms channel) (l49_sum_word terms).

Lemma l49_policy_binary_word : forall op x y,
  floating_raw_valid Binary32 (policy_binary op x y).
Proof.
  intros op x y. unfold policy_binary.
  destruct (floating_compute_binary Binary32 NearestEven op x y) as [word|] eqn:Computed.
  - eapply floating_compute_binary_valid;exact Computed.
  - exact (proj1 (proj1 policy_zero_finite)).
Qed.

Theorem l49_native_channel_matches_serial : forall hw logits spread channel,
  fp32_hardware_documented hw ->
  (forall j,j<64 -> policy_finite (logits j)) ->
  (forall a b,a<64 -> b<64 -> (fp32_word_real (logits a)-fp32_word_real (logits b)<=spread)%R) ->
  channel<64 ->
  let terms:=l49_row_term hw logits (l49_owned_maximum logits) in
  let probability:=l49_native_probability hw terms channel in
  let denominator:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 probability)) in
  policy_finite probability ->
  (bpow radix2 (-126)<=Rabs (fp32_word_real denominator)<bpow radix2 126)%R ->
  l49_serial_channel_word hw logits channel=Some (l49_native_channel_word hw logits channel).
Proof.
  intros hw logits spread channel Documented Finite Span Channel terms probability denominator Q Range.
  assert (Terms:=l49_row_terms_equal hw logits spread Documented Finite Span).
  unfold l49_serial_channel_word,vcr_activation_word,l49_native_channel_word. rewrite <-Terms. fold terms probability.
  assert (Total:floating_raw_valid Binary32 (l49_sum_word terms)).
  { unfold l49_sum_word,warp_row_root. cbn [warp_row_node_value]. apply l49_policy_binary_word. }
  assert (Quotient:floating_hardware_binary_compute hw HardwareFP32DivV1 (terms channel) (l49_sum_word terms)=Some probability).
  { unfold probability,l49_native_probability. rewrite l49_xor_sum by (apply Nat.mod_upper_bound;lia).
    unfold floating_hardware_binary_compute,fp32_div_hw_compute.
    rewrite (proj2 (floating_raw_validb_spec _ _) Total).
    pose proof (hardware_rcp_documented hw Documented _ Total) as Recip.
    rewrite fp32_hw_register_word by now apply fp32_rcp_approx_permitted_valid in Recip.
    unfold policy_multiply,policy_binary.
    assert (Term:floating_raw_valid Binary32 (terms channel)).
    { unfold terms,l49_row_term,l49_exp_word. destruct (_<?64);[|exact (proj1 (proj1 policy_zero_finite))].
      destruct (floating_hardware_defined hw HardwareFP32ExpV1
        (policy_subtract (logits channel) (l49_owned_maximum logits channel))
        (l49_policy_binary_word _ _ _)) as [exponential [Power Valid]].
      now rewrite Power. }
    destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply _ _
      Term (fp32_rcp_approx_permitted_valid _ _ Recip)) as [product Product].
    now rewrite Product. }
  rewrite Quotient.
  destruct (floating_hardware_defined hw HardwareFP32ExpV1 (policy_subtract 0%Z probability)
    (l49_policy_binary_word ComputeSubtract 0%Z probability)) as [word [SerialExp Valid]].
  pose proof SerialExp as NativeExp.
  rewrite (l49_hardware_exp_negation hw probability Documented Q) in NativeExp.
  assert (Denom:l49_div_denominator word=denominator).
  { unfold denominator,l49_exp_word. now rewrite NativeExp. }
  rewrite SerialExp. unfold l49_exp_word. rewrite NativeExp.
  apply l49_hardware_divide_one;[exact Documented|apply l49_policy_binary_word|now rewrite Denom].
Qed.

Section DecodedSerialRow.
Variable cfg:byte_memory_config.
Variable program:list structured_instruction.
Variable final:runtime_environment.
Hypothesis executed:exists fuel context initial memory remaining state,
  eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state)).

Theorem l49_checked_serial_row : forall logits input maximum terms denominator code after_max after_terms tail,
  (exists prefix,program=prefix++code) ->
  Forall2 (vcr_read_finite final) input (map logits (seq 0 64)) ->
  vcr_reduce 6 vcr_max input code=Some (maximum,after_max) ->
  vcr_traverse (vcr_shift_term maximum) input after_max=Some (terms,after_terms) ->
  vcr_reduce 6 (vcr_fp_op ComputeAdd) terms after_terms=Some (denominator,tail) ->
  let computed:=l49_row_term (config_hardware cfg) logits (fun _=>l49_serial_maximum logits) in
  (exists prefix,program=prefix++tail) /\
  vcr_read_finite final maximum (l49_serial_maximum logits) /\
  Forall2 (vcr_read_word final) terms (map computed (seq 0 64)) /\
  vcr_read_word final denominator (l49_sum_word computed).
Proof.
  intros logits input maximum terms denominator code after_max after_terms tail Prefix Input CheckMax CheckTerms CheckSum computed.
  destruct (l49_decoded_maximum cfg program final executed _ _ _ _ _ Prefix Input CheckMax) as [BeforeMax Max].
  pose proof (vcr_program_suffix _ _ _ Prefix BeforeMax) as AfterMax.
  assert (ReadMax:vcr_read_word final maximum (l49_serial_maximum logits)).
  { destruct Max as [Binding Finite]. exact (conj Binding (proj1 Finite)). }
  assert (ReadInput:Forall2 (vcr_read_word final) input (map logits (seq 0 64))).
  { clear -Input. induction Input as [|id word ids words [Binding Finite] Rest IH].
    - constructor.
    - constructor;[exact (conj Binding (proj1 Finite))|exact IH]. }
  destruct (vcr_checked_shift_terms cfg program final executed maximum (l49_serial_maximum logits)
    input _ after_max terms after_terms AfterMax ReadMax ReadInput CheckTerms) as [BeforeTerms Terms].
  assert (TermWords:map (vcr_shifted_word cfg (l49_serial_maximum logits)) (map logits (seq 0 64))=
    map computed (seq 0 64)).
  { rewrite map_map. apply map_ext_in. intros j J. apply in_seq in J. cbn [Nat.add] in J.
    unfold computed,l49_row_term. now rewrite (proj2 (Nat.ltb_lt _ _) (proj2 J)). }
  rewrite TermWords in Terms.
  pose proof (vcr_program_suffix _ _ _ AfterMax BeforeTerms) as AfterTerms.
  destruct (l49_decoded_sum cfg program final executed _ _ _ _ _ AfterTerms Terms CheckSum) as [BeforeSum Total].
  split;[exact (vcr_program_suffix _ _ _ AfterTerms BeforeSum)|].
  split;[exact Max|split;[exact Terms|exact Total]].
Qed.

Theorem l49_decoded_activation_word : forall root logits channel spread term denominator code result rest,
  let hw:=config_hardware cfg in
  fp32_hardware_documented hw ->
  (forall j,j<64 -> policy_finite (logits j)) ->
  (forall a b,a<64 -> b<64 -> (fp32_word_real (logits a)-fp32_word_real (logits b)<=spread)%R) ->
  channel<64 ->
  (forall identity word,In (FloatingInstruction identity (FloatConstant Binary32 word) List.nil) root ->
    vcr_read_word final identity word) ->
  (exists prefix,program=prefix++code) ->
  vcr_channel_activation root denominator term code=Some (result,rest) ->
  let serial:=l49_row_term hw logits (fun _=>l49_serial_maximum logits) in
  let native:=l49_row_term hw logits (l49_owned_maximum logits) in
  let probability:=l49_native_probability hw native channel in
  let divisor:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 probability)) in
  vcr_read_word final term (serial channel) ->
  vcr_read_word final denominator (l49_sum_word serial) ->
  policy_finite probability ->
  (bpow radix2 (-126)<=Rabs (fp32_word_real divisor)<bpow radix2 126)%R ->
  (exists used,code=used++rest) /\
  vcr_read_word final result (l49_native_channel_word hw logits channel).
Proof.
  intros root logits channel spread term denominator code result rest hw Documented Finite Span Channel
    Constants Prefix Checked serial native probability divisor Term Total Prob Range.
  destruct (vcr_checked_channel_activation cfg program final root term denominator code result rest
    (serial channel) (l49_sum_word serial) executed Constants Prefix Checked Term Total)
    as (used & word & Consumed & Serial & Written).
  pose proof (l49_native_channel_matches_serial hw logits spread channel
    Documented Finite Span Channel Prob Range) as Native.
  change (l49_serial_channel_word hw logits channel=Some word) in Serial.
  rewrite Serial in Native. injection Native as Same. rewrite <-Same.
  split;[now exists used|exact Written].
Qed.
End DecodedSerialRow.
