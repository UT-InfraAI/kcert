(** * Value-range premises of a caller contract (#462).
    A [kcert.source-contract/v2] contract is a [v1] contract ([input_contract_schema],
    unchanged) and a list of value premises. A premise names a binary32 memref
    argument and a power [B]: every element of the argument's view that loads as a
    binary32 word is finite with [|x| < 2^B].

    The premise is data only. It is checked on a caller by [check_value_premise]
    (host side, outside any kernel) and consumed by theorems as a hypothesis. With
    [B <= 56] it implies the TF32 operand guard [tc_smallb] on every word it covers
    ([value_premise_small]); at [B = 56] it is equivalent to that guard
    ([tc_small_value_premise]), so it is the weakest premise of this form that
    discharges the guard. NaN and infinity words are outside every premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingBits FloatingValue FloatingNumericalBudget RuntimeBinding
 RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref AccessEvents Tf32MmaContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.
Open Scope Z_scope.

Record value_premise := {
  premise_argument:nat;
  premise_magnitude_power:Z;
}.

(** A finite binary32 word whose value [units * 2^-149] has magnitude below [2^power]. *)
Definition value_premise_wordb power raw :=
  match floating_finite_units Binary32 raw with
  | Some units=>Z.abs units <? 2^(power+149)
  | None=>false end.

(** The binary32 word element [index] of a view loads as, by the source's own load. *)
Definition premise_word iw cfg ctx memory view (index:Z) : option Z :=
  match eval_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding Binary32 view) [Bits Index index] with
  | Returned (FloatingBinding (FloatBits Binary32 raw))=>Some raw
  | _=>None end.

Definition value_premise_valid iw cfg ctx memory values premise : Prop :=
  exists view,argument_view values (premise_argument premise)=Some view /\
    forall index raw,premise_word iw cfg ctx memory view index=Some raw ->
      value_premise_wordb (premise_magnitude_power premise) raw=true.
Definition value_premises_valid iw cfg ctx memory values premises : Prop :=
  Forall (value_premise_valid iw cfg ctx memory values) premises.

(** The checker scans the elements [0 .. extent-1] of a one-dimensional view. *)
Definition check_value_premise iw cfg ctx memory values premise :=
  match argument_view values (premise_argument premise) with
  | Some view=>match view_extents view with
    | [extent]=>forallb (fun i=>match premise_word iw cfg ctx memory view (Z.of_nat i) with
        | Some raw=>value_premise_wordb (premise_magnitude_power premise) raw
        | None=>true end) (seq 0 (Z.to_nat extent))
    | _=>false end
  | None=>false end.
Definition check_value_premises iw cfg ctx memory values premises :=
  forallb (check_value_premise iw cfg ctx memory values) premises.

(** A word loads only from an element inside the view. *)
Lemma premise_word_in_extent : forall iw cfg ctx memory view index raw extent,
  premise_word iw cfg ctx memory view index=Some raw -> view_extents view=[extent] -> 0<=index<extent.
Proof.
  intros iw cfg ctx memory view index raw extent Word Extents.
  unfold premise_word,eval_runtime_memref_load,erase_access,traced_runtime_memref_load in Word.
  destruct (runtime_view_check _);[|discriminate].
  cbn [runtime_view_layout] in Word.
  destruct (traced_memref_load iw cfg ctx memory view [Bits Index index]) as [[value event]| | | |] eqn:Traced;try discriminate.
  unfold traced_memref_load in Traced.
  destruct (eval_memref_load iw cfg ctx memory view [Bits Index index]) as [loaded| | | |] eqn:Load;try discriminate.
  destruct (memref_load_success _ _ _ _ _ _ _ Load) as [offset [Resolved _]].
  unfold resolve_memref_access in Resolved;cbn [decode_indices] in Resolved.
  destruct (value_wfb iw (Bits Index index));[|discriminate].
  rewrite Extents in Resolved;cbn [indices_check] in Resolved.
  destruct ((0<=?index) && (index<?extent) && true) eqn:Bounds;[|discriminate].
  rewrite !Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in Bounds;lia.
Qed.

Theorem check_value_premise_sound : forall iw cfg ctx memory values premise,
  check_value_premise iw cfg ctx memory values premise=true -> value_premise_valid iw cfg ctx memory values premise.
Proof.
  intros iw cfg ctx memory values premise Check;unfold check_value_premise in Check.
  destruct (argument_view values (premise_argument premise)) as [view|] eqn:View;[|discriminate].
  destruct (view_extents view) as [|extent [|]] eqn:Extents;try discriminate.
  exists view;split;[exact View|];intros index raw Word.
  pose proof (premise_word_in_extent _ _ _ _ _ _ _ _ Word Extents) as Range.
  rewrite forallb_forall in Check.
  specialize (Check (Z.to_nat index) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id,Word in Check by lia;exact Check.
Qed.

Theorem check_value_premise_complete : forall iw cfg ctx memory values premise view extent,
  argument_view values (premise_argument premise)=Some view -> view_extents view=[extent] ->
  value_premise_valid iw cfg ctx memory values premise -> check_value_premise iw cfg ctx memory values premise=true.
Proof.
  intros iw cfg ctx memory values premise view extent View Extents [other [Other Valid]].
  rewrite View in Other;injection Other as <-.
  unfold check_value_premise;rewrite View,Extents,forallb_forall;intros i _.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[exact (Valid _ _ Word)|reflexivity].
Qed.

Theorem check_value_premises_sound : forall iw cfg ctx memory values premises,
  check_value_premises iw cfg ctx memory values premises=true -> value_premises_valid iw cfg ctx memory values premises.
Proof.
  intros iw cfg ctx memory values premises Check;unfold check_value_premises in Check;unfold value_premises_valid.
  rewrite forallb_forall in Check;apply Forall_forall;intros premise Member.
  apply check_value_premise_sound,Check,Member.
Qed.

(** ** The premise and the TF32 operand guard *)
Lemma binary32_magnitude_fields : forall raw,
  raw mod 2^31=((raw/2^23) mod 2^8)*2^23+raw mod 2^23.
Proof.
  intros raw.
  pose proof (Z.div_mod raw (2^23) ltac:(lia)) as Low.
  pose proof (Z.div_mod (raw/2^23) (2^8) ltac:(lia)) as High.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as R.
  pose proof (Z.mod_pos_bound (raw/2^23) (2^8) ltac:(lia)) as E.
  set (q:=raw/2^23) in *;set (r:=raw mod 2^23) in *;set (e:=q mod 2^8) in *.
  symmetry;apply Z.mod_unique with (q:=q/2^8);[left;change (2^31) with 2147483648;change (2^23) with 8388608 in *;
    change (2^8) with 256 in *;lia|].
  change (2^31) with 2147483648;change (2^23) with 8388608 in *;change (2^8) with 256 in *;lia.
Qed.

Lemma binary32_finite_units_fields : forall raw units,
  floating_finite_units Binary32 raw=Some units ->
  0<=raw<2^32 /\ (raw/2^23) mod 2^8<>255 /\
  Z.abs units=(if (raw/2^23) mod 2^8 =? 0 then raw mod 2^23 else (2^23+raw mod 2^23)*2^((raw/2^23) mod 2^8-1)).
Proof.
  intros raw units Units;rewrite (floating_finite_units_ieee Binary32 eq_refl) in Units.
  destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|discriminate].
  apply floating_raw_validb_spec in Valid;unfold floating_raw_valid in Valid;change (floating_capacity Binary32) with (2^32) in Valid.
  unfold floating_unpack in Units;cbn [floating_exponent floating_fraction floating_sign] in Units.
  change (floating_fraction_capacity Binary32) with (2^23) in Units;change (floating_exponent_capacity Binary32) with (2^8) in Units.
  destruct ((raw/2^23) mod 2^8 =? 2^8-1) eqn:Inf;[discriminate|].
  apply Z.eqb_neq in Inf.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  pose proof (Z.mod_pos_bound (raw/2^23) (2^8) ltac:(lia)) as Exponent.
  split;[exact Valid|split;[lia|]].
  cbv beta iota zeta in Units.
  assert (Same:forall (a b:Z),Some a=Some b -> a=b) by congruence.
  apply Same in Units;clear Same;subst units.
  assert (Magnitude:0<=(if (raw/2^23) mod 2^8 =? 0 then raw mod 2^23 else (2^23+raw mod 2^23)*2^((raw/2^23) mod 2^8-1))).
  { destruct (_ =? 0);[lia|apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]]. }
  destruct (floating_sign_place Binary32 <=? raw);[rewrite Z.abs_opp|];apply Z.abs_eq;exact Magnitude.
Qed.

(** With [power <= 56] the premise implies the guard: magnitude bits below [0x5b800000]. *)
Theorem value_premise_small : forall power raw,power<=56 -> value_premise_wordb power raw=true -> tc_smallb raw=true.
Proof.
  intros power raw Power Word;unfold value_premise_wordb in Word.
  destruct (floating_finite_units Binary32 raw) as [units|] eqn:Units;[|discriminate].
  apply Z.ltb_lt in Word.
  destruct (binary32_finite_units_fields _ _ Units) as [Valid [_ Abs]].
  assert (Limit:2^(power+149)<=2^205) by (apply Z.pow_le_mono_r;lia).
  unfold tc_smallb,tc_limit;rewrite tf32_land_magnitude,binary32_magnitude_fields;apply Z.ltb_lt.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  pose proof (Z.mod_pos_bound (raw/2^23) (2^8) ltac:(lia)) as Exponent.
  set (e:=(raw/2^23) mod 2^8) in *;set (m:=raw mod 2^23) in *.
  destruct (e =? 0) eqn:Zero;[apply Z.eqb_eq in Zero;rewrite Zero;lia|].
  assert (Small:e<=182).
  { destruct (Z.le_gt_cases e 182) as [Le|Gt];[exact Le|exfalso].
    assert (2^182<=2^(e-1)) by (apply Z.pow_le_mono_r;lia).
    assert (2^23*2^182<=(2^23+m)*2^(e-1)) by (apply Z.mul_le_mono_nonneg;lia).
    change (2^23*2^182) with (2^205) in *;lia. }
  lia.
Qed.

Lemma binary32_small_exponent_finite : forall raw,0<=raw<2^32 -> (raw/2^23) mod 2^8<=182 ->
  floating_finite_units Binary32 raw<>None.
Proof.
  intros raw Valid Small Units;rewrite (floating_finite_units_ieee Binary32 eq_refl) in Units.
  assert (V:floating_raw_validb Binary32 raw=true) by (apply floating_raw_validb_spec;exact Valid).
  rewrite V in Units;unfold floating_unpack in Units;cbn [floating_exponent floating_fraction floating_sign] in Units.
  change (floating_fraction_capacity Binary32) with (2^23) in Units;change (floating_exponent_capacity Binary32) with (2^8) in Units.
  destruct ((raw/2^23) mod 2^8 =? 2^8-1) eqn:Inf;[apply Z.eqb_eq in Inf;lia|discriminate].
Qed.

Lemma binary32_small_exponent_units : forall raw units,(raw/2^23) mod 2^8<=182 ->
  floating_finite_units Binary32 raw=Some units -> Z.abs units<2^(56+149).
Proof.
  intros raw units Small Units.
  destruct (binary32_finite_units_fields _ _ Units) as [_ [_ Abs]];rewrite Abs.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  change (2^(56+149)) with (2^205).
  set (e:=(raw/2^23) mod 2^8) in *;set (m:=raw mod 2^23) in *.
  destruct (e =? 0);[lia|].
  assert (Exponent:2^(e-1)<=2^181) by (apply Z.pow_le_mono_r;lia).
  assert ((2^23+m)*2^(e-1)<2^24*2^181);[|change (2^24*2^181) with (2^205) in *;lia].
  apply Z.le_lt_trans with ((2^23+m)*2^181);[apply Z.mul_le_mono_nonneg_l;lia|apply Z.mul_lt_mono_pos_r;lia].
Qed.

Lemma tc_smallb_fields : forall raw,tc_smallb raw=true <-> ((raw/2^23) mod 2^8)*2^23+raw mod 2^23<1535115264.
Proof. intros;unfold tc_smallb,tc_limit;rewrite tf32_land_magnitude,binary32_magnitude_fields;apply Z.ltb_lt. Qed.
Lemma tc_small_exponent : forall raw,tc_smallb raw=true -> (raw/2^23) mod 2^8<=182.
Proof.
  intros raw Small;apply tc_smallb_fields in Small.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  set (e:=(raw/2^23) mod 2^8) in *;set (m:=raw mod 2^23) in *;clearbody e m;lia.
Qed.

(** At [power = 56] the premise is exactly the guard on a binary32 word. *)
Theorem tc_small_value_premise : forall raw,0<=raw<2^32 -> tc_smallb raw=true -> value_premise_wordb 56 raw=true.
Proof.
  intros raw Valid Small;pose proof (tc_small_exponent _ Small) as Small_e.
  unfold value_premise_wordb.
  destruct (floating_finite_units Binary32 raw) as [units|] eqn:Units.
  - apply Z.ltb_lt;exact (binary32_small_exponent_units _ _ Small_e Units).
  - exfalso;exact (binary32_small_exponent_finite _ Valid Small_e Units).
Qed.

(** ** Flagged TF32 premises (the pre-rounded TF32 convolution, design G2)
    A flagged premise names a binary32 memref argument and the index [n] of one of its elements, the flag.
    It states exactly: when the flag element loads as the flag word [1.0] ([tf32_flag_word], [0x3f800000]),
    every element of the view that loads as a binary32 word is a tf32-rna/v1 fixed point
    ([tf32_rna_word raw = raw]) whose magnitude bits are below the TF32 operand guard limit
    ([tc_smallb raw], |x| < 2^56) and that is zero or normal. When the flag element is any other word, or does not load, it states
    nothing. The flag word is itself such a word, so the flag may be any element, the last one included.

    Like the value premise it is data: checked on a caller by [check_flag_premise] (host side) or
    established by the exact stage that writes the view, and consumed by theorems as a hypothesis. A word
    of a pre-rounded workspace [rna(x)] is a fixed point whatever [x] is (Tf32Numerics.tf32_rna_word_idempotent),
    so on such a workspace the premise is the TF32 guard of the rounded words. A raw word whose magnitude
    bits lie in [[0x5b7ff000, 0x5b800000)] (|x| in [[2^56 - 2^43, 2^56)]) passes the guard of the raw word
    but rounds to [2^56], which does not ([flag_band_rounds_out]). *)
Definition tf32_flag_word : Z := 1065353216.
Record flag_premise := {
  flag_argument:nat;
  flag_index:Z;
}.
(** A flagged word: a tf32-rna/v1 fixed point below the guard limit. *)
Definition flag_premise_wordb raw := Z.eqb (tf32_rna_word raw) raw && tc_smallb raw && mma_tf32_not_subnormalb raw.
Definition flag_premise_valid iw cfg ctx memory values premise : Prop :=
  exists view,argument_view values (flag_argument premise)=Some view /\
    (premise_word iw cfg ctx memory view (flag_index premise)=Some tf32_flag_word ->
     forall index raw,premise_word iw cfg ctx memory view index=Some raw -> flag_premise_wordb raw=true).
Definition flag_premises_valid iw cfg ctx memory values premises : Prop :=
  Forall (flag_premise_valid iw cfg ctx memory values) premises.

(** The checker reads the flag; when it is set it scans the elements [0 .. extent-1] of a one-dimensional view. *)
Definition check_flag_premise iw cfg ctx memory values premise :=
  match argument_view values (flag_argument premise) with
  | Some view=>match view_extents view with
    | [extent]=>match premise_word iw cfg ctx memory view (flag_index premise) with
      | Some raw=>if Z.eqb raw tf32_flag_word then
          forallb (fun i=>match premise_word iw cfg ctx memory view (Z.of_nat i) with
            | Some raw=>flag_premise_wordb raw
            | None=>true end) (seq 0 (Z.to_nat extent))
        else true
      | None=>true end
    | _=>false end
  | None=>false end.
Definition check_flag_premises iw cfg ctx memory values premises :=
  forallb (check_flag_premise iw cfg ctx memory values) premises.

Theorem check_flag_premise_sound : forall iw cfg ctx memory values premise,
  check_flag_premise iw cfg ctx memory values premise=true -> flag_premise_valid iw cfg ctx memory values premise.
Proof.
  intros iw cfg ctx memory values premise Check;unfold check_flag_premise in Check.
  destruct (argument_view values (flag_argument premise)) as [view|] eqn:View;[|discriminate].
  destruct (view_extents view) as [|extent [|]] eqn:Extents;try discriminate.
  exists view;split;[exact View|];intros Flag index raw Word.
  rewrite Flag,Z.eqb_refl in Check.
  pose proof (premise_word_in_extent _ _ _ _ _ _ _ _ Word Extents) as Range.
  rewrite forallb_forall in Check.
  specialize (Check (Z.to_nat index) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id,Word in Check by lia;exact Check.
Qed.
Theorem check_flag_premise_complete : forall iw cfg ctx memory values premise view extent,
  argument_view values (flag_argument premise)=Some view -> view_extents view=[extent] ->
  flag_premise_valid iw cfg ctx memory values premise -> check_flag_premise iw cfg ctx memory values premise=true.
Proof.
  intros iw cfg ctx memory values premise view extent View Extents [other [Other Valid]].
  rewrite View in Other;injection Other as <-.
  unfold check_flag_premise;rewrite View,Extents.
  destruct (premise_word _ _ _ _ _ (flag_index premise)) as [flag|] eqn:Flag;[|reflexivity].
  destruct (Z.eqb_spec flag tf32_flag_word) as [->|_];[|reflexivity].
  rewrite forallb_forall;intros i _.
  destruct (premise_word _ _ _ _ _ (Z.of_nat i)) as [raw|] eqn:Word;[exact (Valid eq_refl _ _ Word)|reflexivity].
Qed.
Theorem check_flag_premises_sound : forall iw cfg ctx memory values premises,
  check_flag_premises iw cfg ctx memory values premises=true -> flag_premises_valid iw cfg ctx memory values premises.
Proof.
  intros iw cfg ctx memory values premises Check;unfold check_flag_premises in Check;unfold flag_premises_valid.
  rewrite forallb_forall in Check;apply Forall_forall;intros premise Member.
  apply check_flag_premise_sound,Check,Member.
Qed.

(** A flagged word is a fixed point below the guard. *)
Theorem flag_premise_word_spec : forall raw,flag_premise_wordb raw=true ->
  tf32_rna_word raw=raw /\ tc_smallb raw=true /\ mma_tf32_not_subnormalb raw=true.
Proof.
  intros raw Word;unfold flag_premise_wordb in Word;apply Bool.andb_true_iff in Word as [Word N].
  apply Bool.andb_true_iff in Word as [F S].
  split;[apply Z.eqb_eq;exact F|split;[exact S|exact N]].
Qed.
(** The flag word is itself a flagged word, and so is [+0]. *)
Theorem flag_word_flagged : flag_premise_wordb tf32_flag_word=true.
Proof. vm_compute;reflexivity. Qed.
Theorem zero_word_flagged : flag_premise_wordb 0=true.
Proof. vm_compute;reflexivity. Qed.

(** The band of the bitwise-identity caveat: a binary32 word whose magnitude bits lie in
    [[0x5b7ff000, 0x5b800000)] passes the guard, and its rounded word does not. *)
Lemma flag_band_check : forallb (fun m=>let raw:=Z.of_nat m+1535111168 in
  tc_smallb raw && negb (tc_smallb (tf32_rna_word raw)) && tc_smallb (raw+2^31) && negb (tc_smallb (tf32_rna_word (raw+2^31))))
  (seq 0 4096)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem flag_band_rounds_out : forall raw,0<=raw<2^32 -> 1535111168<=Z.land raw tf32_magnitude_mask<1535115264 ->
  tc_smallb raw=true /\ tc_smallb (tf32_rna_word raw)=false.
Proof.
  intros raw Valid Band;rewrite tf32_land_magnitude in Band.
  pose proof (Z.div_mod raw (2^31) ltac:(lia)) as D.
  assert (Q:0<=raw/2^31<=1).
  { assert (raw/2^31<2);[apply Z.div_lt_upper_bound;[lia|change (2^31*2) with (2^32);lia]|].
    split;[apply Z.div_pos;lia|lia]. }
  pose proof flag_band_check as Check;rewrite forallb_forall in Check.
  specialize (Check (Z.to_nat (raw mod 2^31-1535111168)) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id in Check by lia;cbv zeta in Check.
  replace (raw mod 2^31-1535111168+1535111168) with (raw mod 2^31) in Check by lia.
  repeat rewrite Bool.andb_true_iff in Check;rewrite Bool.negb_true_iff in Check.
  destruct Check as [[[S0 N0] S1] N1].
  destruct (Z.eq_dec (raw/2^31) 0) as [Z0|Z1].
  - replace raw with (raw mod 2^31) by lia;split;assumption.
  - assert (E:raw=raw mod 2^31+2^31) by lia.
    apply Bool.negb_true_iff in N1;rewrite E;split;[exact S1|exact N1].
Qed.

(** ** No-subnormal premises (the H100 [wgmma] guard-free contraction; approved 2026-11-18)
    A no-subnormal premise names a binary32 memref argument. It states exactly: every element of the view
    that loads as a binary32 word is not subnormal (zero, normal, inf or NaN; a value premise on the same
    argument excludes inf and NaN). Like the value premise it is a caller precondition, not a guard: the
    kernels check nothing at run time. It is data: checked on a caller by [check_normal_premise] (host side)
    or established by the exact stage that writes the view, and consumed by theorems as a hypothesis. *)
Record normal_premise := { normal_premise_argument:nat }.
Definition normal_premise_wordb raw :=
  match floating_classify Binary32 (floating_unpack Binary32 raw) with FloatingSubnormal=>false | _=>true end.
Definition normal_premise_valid iw cfg ctx memory values premise : Prop :=
  exists view,argument_view values (normal_premise_argument premise)=Some view /\
    forall index raw,premise_word iw cfg ctx memory view index=Some raw -> normal_premise_wordb raw=true.
Definition normal_premises_valid iw cfg ctx memory values premises : Prop :=
  Forall (normal_premise_valid iw cfg ctx memory values) premises.

(** The checker scans the elements [0 .. extent-1] of a one-dimensional view. *)
Definition check_normal_premise iw cfg ctx memory values premise :=
  match argument_view values (normal_premise_argument premise) with
  | Some view=>match view_extents view with
    | [extent]=>forallb (fun i=>match premise_word iw cfg ctx memory view (Z.of_nat i) with
        | Some raw=>normal_premise_wordb raw | None=>true end) (seq 0 (Z.to_nat extent))
    | _=>false end
  | None=>false end.
Definition check_normal_premises iw cfg ctx memory values premises :=
  forallb (check_normal_premise iw cfg ctx memory values) premises.

Theorem check_normal_premise_sound : forall iw cfg ctx memory values premise,
  check_normal_premise iw cfg ctx memory values premise=true -> normal_premise_valid iw cfg ctx memory values premise.
Proof.
  intros iw cfg ctx memory values premise Check;unfold check_normal_premise in Check.
  destruct (argument_view values (normal_premise_argument premise)) as [view|] eqn:View;[|discriminate].
  destruct (view_extents view) as [|extent [|]] eqn:Extents;try discriminate.
  exists view;split;[exact View|];intros index raw Word.
  pose proof (premise_word_in_extent _ _ _ _ _ _ _ _ Word Extents) as Range.
  rewrite forallb_forall in Check.
  specialize (Check (Z.to_nat index) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id,Word in Check by lia;exact Check.
Qed.
Theorem check_normal_premise_complete : forall iw cfg ctx memory values premise view extent,
  argument_view values (normal_premise_argument premise)=Some view -> view_extents view=[extent] ->
  normal_premise_valid iw cfg ctx memory values premise -> check_normal_premise iw cfg ctx memory values premise=true.
Proof.
  intros iw cfg ctx memory values premise view extent View Extents [other [Other Valid]].
  rewrite View in Other;injection Other as <-.
  unfold check_normal_premise;rewrite View,Extents.
  rewrite forallb_forall;intros i _.
  destruct (premise_word _ _ _ _ _ (Z.of_nat i)) as [raw|] eqn:Word;[exact (Valid _ _ Word)|reflexivity].
Qed.
Theorem check_normal_premises_sound : forall iw cfg ctx memory values premises,
  check_normal_premises iw cfg ctx memory values premises=true -> normal_premises_valid iw cfg ctx memory values premises.
Proof.
  intros iw cfg ctx memory values premises Check;unfold check_normal_premises in Check;unfold normal_premises_valid.
  rewrite forallb_forall in Check;apply Forall_forall;intros premise Member.
  apply check_normal_premise_sound,Check,Member.
Qed.

(** ** Split-normal premises (the split-TF32 contractions; proposed 2026-11-21)
    A split-normal premise names a binary32 memref argument. It states exactly: every element of the view
    that loads as a binary32 word is zero or has magnitude bits at least [24 * 2^23] (|x| >= 2^-103; inf and
    NaN included, which a value premise on the same argument excludes). Such a word is not subnormal, and
    its split-TF32 low part [x - rna(x)], a multiple of [2^-126] when nonzero, rounds to zero or a normal word.
    Like the no-subnormal premise it is a caller precondition, not a guard: the kernels check nothing at run
    time. It is checked on a caller by [check_split_normal_premise] (host side) or established by the exact
    stage that writes the view, and consumed by theorems as a hypothesis. *)
Record split_normal_premise := { split_normal_premise_argument:nat }.
Definition split_normal_premise_wordb raw := (raw mod 2^31 =? 0) || (201326592 <=? raw mod 2^31).
Definition split_normal_premise_valid iw cfg ctx memory values premise : Prop :=
  exists view,argument_view values (split_normal_premise_argument premise)=Some view /\
    forall index raw,premise_word iw cfg ctx memory view index=Some raw -> split_normal_premise_wordb raw=true.
Definition split_normal_premises_valid iw cfg ctx memory values premises : Prop :=
  Forall (split_normal_premise_valid iw cfg ctx memory values) premises.

(** The checker scans the elements [0 .. extent-1] of a one-dimensional view. *)
Definition check_split_normal_premise iw cfg ctx memory values premise :=
  match argument_view values (split_normal_premise_argument premise) with
  | Some view=>match view_extents view with
    | [extent]=>forallb (fun i=>match premise_word iw cfg ctx memory view (Z.of_nat i) with
        | Some raw=>split_normal_premise_wordb raw | None=>true end) (seq 0 (Z.to_nat extent))
    | _=>false end
  | None=>false end.
Definition check_split_normal_premises iw cfg ctx memory values premises :=
  forallb (check_split_normal_premise iw cfg ctx memory values) premises.

Theorem check_split_normal_premise_sound : forall iw cfg ctx memory values premise,
  check_split_normal_premise iw cfg ctx memory values premise=true ->
  split_normal_premise_valid iw cfg ctx memory values premise.
Proof.
  intros iw cfg ctx memory values premise Check;unfold check_split_normal_premise in Check.
  destruct (argument_view values (split_normal_premise_argument premise)) as [view|] eqn:View;[|discriminate].
  destruct (view_extents view) as [|extent [|]] eqn:Extents;try discriminate.
  exists view;split;[exact View|];intros index raw Word.
  pose proof (premise_word_in_extent _ _ _ _ _ _ _ _ Word Extents) as Range.
  rewrite forallb_forall in Check.
  specialize (Check (Z.to_nat index) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id,Word in Check by lia;exact Check.
Qed.
Theorem check_split_normal_premise_complete : forall iw cfg ctx memory values premise view extent,
  argument_view values (split_normal_premise_argument premise)=Some view -> view_extents view=[extent] ->
  split_normal_premise_valid iw cfg ctx memory values premise ->
  check_split_normal_premise iw cfg ctx memory values premise=true.
Proof.
  intros iw cfg ctx memory values premise view extent View Extents [other [Other Valid]].
  rewrite View in Other;injection Other as <-.
  unfold check_split_normal_premise;rewrite View,Extents.
  rewrite forallb_forall;intros i _.
  destruct (premise_word _ _ _ _ _ (Z.of_nat i)) as [raw|] eqn:Word;[exact (Valid _ _ Word)|reflexivity].
Qed.
Theorem check_split_normal_premises_sound : forall iw cfg ctx memory values premises,
  check_split_normal_premises iw cfg ctx memory values premises=true ->
  split_normal_premises_valid iw cfg ctx memory values premises.
Proof.
  intros iw cfg ctx memory values premises Check;unfold check_split_normal_premises in Check;
    unfold split_normal_premises_valid.
  rewrite forallb_forall in Check;apply Forall_forall;intros premise Member.
  apply check_split_normal_premise_sound,Check,Member.
Qed.
(** A split-normal word is not subnormal. *)
Theorem split_normal_premise_normal : forall raw,split_normal_premise_wordb raw=true -> normal_premise_wordb raw=true.
Proof.
  intros raw Split;change (normal_premise_wordb raw) with (mma_tf32_not_subnormalb raw).
  rewrite mma_tf32_not_subnormalb_magnitude;unfold split_normal_premise_wordb in Split.
  apply Bool.orb_true_iff in Split as [Z|L];apply Bool.orb_true_iff;[left;exact Z|right].
  apply Z.leb_le in L;apply Z.leb_le;lia.
Qed.

(** ** Binary16 value-range premises *)
(** A finite binary16 word whose value [units * 2^-24] has magnitude below [2^power]. *)
Definition half_value_premise_wordb power raw :=
  match floating_finite_units Binary16 raw with
  | Some units=>if 0 <=? power+24 then Z.abs units <? 2^(power+24) else false
  | None=>false end.

(** The binary16 word element [index] of a view loads as, by the source's own load. *)
Definition half_premise_word iw cfg ctx memory view (index:Z) : option Z :=
  match eval_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding Binary16 view) [Bits Index index] with
  | Returned (FloatingBinding (FloatBits Binary16 raw))=>Some raw
  | _=>None end.

Definition half_value_premise_valid iw cfg ctx memory values premise : Prop :=
  exists view,argument_view values (premise_argument premise)=Some view /\
    forall index raw,half_premise_word iw cfg ctx memory view index=Some raw ->
      half_value_premise_wordb (premise_magnitude_power premise) raw=true.
Definition half_value_premises_valid iw cfg ctx memory values premises : Prop :=
  Forall (half_value_premise_valid iw cfg ctx memory values) premises.

Definition check_half_value_premise iw cfg ctx memory values premise :=
  match argument_view values (premise_argument premise) with
  | Some view=>match view_extents view with
    | [extent]=>forallb (fun i=>match half_premise_word iw cfg ctx memory view (Z.of_nat i) with
        | Some raw=>half_value_premise_wordb (premise_magnitude_power premise) raw
        | None=>true end) (seq 0 (Z.to_nat extent))
    | _=>false end
  | None=>false end.
Definition check_half_value_premises iw cfg ctx memory values premises :=
  forallb (check_half_value_premise iw cfg ctx memory values) premises.

Lemma half_premise_word_in_extent : forall iw cfg ctx memory view index raw extent,
  half_premise_word iw cfg ctx memory view index=Some raw -> view_extents view=[extent] -> 0<=index<extent.
Proof.
  intros iw cfg ctx memory view index raw extent Word Extents.
  unfold half_premise_word,eval_runtime_memref_load,erase_access,traced_runtime_memref_load in Word.
  destruct (runtime_view_check _);[|discriminate].
  cbn [runtime_view_layout] in Word.
  destruct (traced_memref_load iw cfg ctx memory view [Bits Index index]) as [[value event]| | | |] eqn:Traced;try discriminate.
  unfold traced_memref_load in Traced.
  destruct (eval_memref_load iw cfg ctx memory view [Bits Index index]) as [loaded| | | |] eqn:Load;try discriminate.
  destruct (memref_load_success _ _ _ _ _ _ _ Load) as [offset [Resolved _]].
  unfold resolve_memref_access in Resolved;cbn [decode_indices] in Resolved.
  destruct (value_wfb iw (Bits Index index));[|discriminate].
  rewrite Extents in Resolved;cbn [indices_check] in Resolved.
  destruct ((0<=?index) && (index<?extent) && true) eqn:Bounds;[|discriminate].
  rewrite !Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in Bounds;lia.
Qed.

Theorem check_half_value_premise_sound : forall iw cfg ctx memory values premise,
  check_half_value_premise iw cfg ctx memory values premise=true ->
  half_value_premise_valid iw cfg ctx memory values premise.
Proof.
  intros iw cfg ctx memory values premise Check;unfold check_half_value_premise in Check.
  destruct (argument_view values (premise_argument premise)) as [view|] eqn:View;[|discriminate].
  destruct (view_extents view) as [|extent [|]] eqn:Extents;try discriminate.
  exists view;split;[exact View|];intros index raw Word.
  pose proof (half_premise_word_in_extent _ _ _ _ _ _ _ _ Word Extents) as Range.
  rewrite forallb_forall in Check.
  specialize (Check (Z.to_nat index) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id,Word in Check by lia;exact Check.
Qed.

Theorem check_half_value_premise_complete : forall iw cfg ctx memory values premise view extent,
  argument_view values (premise_argument premise)=Some view -> view_extents view=[extent] ->
  half_value_premise_valid iw cfg ctx memory values premise ->
  check_half_value_premise iw cfg ctx memory values premise=true.
Proof.
  intros iw cfg ctx memory values premise view extent View Extents [other [Other Valid]].
  rewrite View in Other;injection Other as <-.
  unfold check_half_value_premise;rewrite View,Extents,forallb_forall;intros i _.
  destruct (half_premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[exact (Valid _ _ Word)|reflexivity].
Qed.

Theorem check_half_value_premises_sound : forall iw cfg ctx memory values premises,
  check_half_value_premises iw cfg ctx memory values premises=true ->
  half_value_premises_valid iw cfg ctx memory values premises.
Proof.
  intros iw cfg ctx memory values premises Check;unfold check_half_value_premises in Check;unfold half_value_premises_valid.
  rewrite forallb_forall in Check;apply Forall_forall;intros premise Member.
  apply check_half_value_premise_sound,Check,Member.
Qed.
