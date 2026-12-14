(** * The premise tail of a flushing sigmoid on one binary32 word (#1356)

    The guard-free single-pass TF32 GEMM ([contraction.tf32_mma_gemm] under the v2 contract) needs every word it reads
    finite with [|x| < 2^54] ([ValuePremise.value_premise_wordb 54]) and zero or normal
    ([ValuePremise.normal_premise_wordb]). A sigmoid's words are in [0, 1], but it gives subnormals for inputs below
    about -87, so its output does not satisfy the second premise.

    The flush tail of a stage's value chain is two ordered compare-and-selects of strict binary32 words, on the
    stage's own constants [2^-126] ([flush_floor_word]), [+0] and [1] ([flush_one_word]):

      a = (2^-126 <= v) ? v : +0,   y = (a <= 1) ? a : 1     (MLIR [arith.cmpf ole] and [arith.select]).

    Both compares are ordered, so a NaN, -inf, a negative word, a zero or a subnormal gives [+0], and +inf gives [1].
    [flush_unit_word_premises]: for every binary32 word [v], [y] is [+0] or a normal in [2^-126, 1], so it satisfies
    both premises whatever [v] is. No property of the sigmoid (or of its declared exponential) is used. On a word
    [v] in [0, 1] (a sigmoid's) the tail changes only the words below [2^-126] ([flush_unit_word_unit]), each to
    [+0], so by less than [2^-126] in absolute value. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat Lia.
From Flocq.Core Require Import Zaux.
From Flocq.IEEE754 Require Import Binary Bits.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingNumericalBudget.
From Kcert.Spec.problem Require Import ValuePremise.
Open Scope Z_scope.

Definition flush_floor_word : Z := 8388608.     (* 0x00800000 = 2^-126, the least positive normal *)
Definition flush_one_word : Z := 1065353216.    (* 0x3F800000 = 1 *)
Definition flush_zero_word : Z := 0.            (* +0 *)

(** The ordered less-or-equal of two binary32 words ([arith.cmpf ole]); [false] off the format (never reached on
    the words of a run). *)
Definition flush_oleb x y :=
  match floating_compute_compare Binary32 FloatOrderedLessEqual x y with Some b=>b | None=>false end.

Definition flush_unit_word raw :=
  let a:=if flush_oleb flush_floor_word raw then raw else flush_zero_word in
  if flush_oleb a flush_one_word then a else flush_one_word.

(** The fields of a binary32 word as [floating_compute_decode] reads them. *)
Lemma flush_decode32 : forall raw,0<=raw<2^32 ->
  floating_compute_decode Binary32 raw=
  (let s:=2^31<=?raw in let e:=(raw/2^23) mod 2^8 in let f:=raw mod 2^23 in
   if e=?0 then (if f=?0 then S754_zero s else S754_finite s (Z.to_pos f) (-149))
   else if e=?255 then (if f=?0 then S754_infinity s else S754_nan)
   else S754_finite s (Z.to_pos (f+2^23)) (e-150)).
Proof.
  intros raw Range.
  unfold floating_compute_decode,binary_float_of_bits_aux,split_bits.
  change (floating_compute_fraction Binary32) with 23;change (floating_compute_exponent Binary32) with 8.
  change (Zpower 2 23*Zpower 2 8) with (2^31).
  change (Zpower 2 23) with (2^23);change (Zpower 2 8) with (2^8);change (2^8-1) with 255.
  cbv zeta.
  assert (F:0<=raw mod 2^23<2^23) by (apply Z.mod_pos_bound;lia).
  assert (E:0<=(raw/2^23) mod 2^8<2^8) by (apply Z.mod_pos_bound;lia).
  set (f:=raw mod 2^23) in *;set (e:=(raw/2^23) mod 2^8) in *.
  set (s:=2^31<=?raw).
  destruct (Zeq_bool_spec e 0) as [E0|E0];destruct (Z.eqb_spec e 0) as [E1|E1];try lia.
  - destruct (Z.eqb_spec f 0) as [F0|F0].
    + rewrite F0;reflexivity.
    + destruct f as [|p|p] eqn:Fp;[lia|reflexivity|lia].
  - destruct (Zeq_bool_spec e 255) as [E2|E2];destruct (Z.eqb_spec e 255) as [E3|E3];try lia.
    + destruct (Z.eqb_spec f 0) as [F0|F0].
      * rewrite F0;reflexivity.
      * destruct f as [|p|p] eqn:Fp;[lia|reflexivity|lia].
    + destruct (f+2^23) as [|p|p] eqn:Fp;[lia| |lia].
      cbn [Binary.FF2SF Z.to_pos];change (emin (23+1) (2^(8-1))) with (-149);f_equal;lia.
Qed.

Lemma flush_decode_floor : floating_compute_decode Binary32 flush_floor_word=S754_finite false 8388608 (-149).
Proof. vm_compute;reflexivity. Qed.
Lemma flush_decode_one : floating_compute_decode Binary32 flush_one_word=S754_finite false 8388608 (-23).
Proof. vm_compute;reflexivity. Qed.

Lemma flush_valid_words : forall raw,0<=raw<2^32 -> floating_raw_validb Binary32 raw=true.
Proof.
  intros raw Range;unfold floating_raw_validb;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];
    change (floating_capacity Binary32) with (2^32);lia.
Qed.

Lemma flush_ole_spec : forall x y,0<=x<2^32 -> 0<=y<2^32 ->
  flush_oleb x y=floating_compare_result FloatOrderedLessEqual
    (SFcompare (floating_compute_decode Binary32 x) (floating_compute_decode Binary32 y)).
Proof.
  intros x y X Y;unfold flush_oleb,floating_compute_compare.
  rewrite (flush_valid_words x X),(flush_valid_words y Y);reflexivity.
Qed.

Lemma flush_unpack32 : forall raw,
  floating_unpack Binary32 raw=
  {|floating_sign:=2^31<=?raw;floating_exponent:=(raw/2^23) mod 2^8;floating_fraction:=raw mod 2^23|}.
Proof. intros raw;reflexivity. Qed.

(** The two premise predicates on a positive normal word of exponent field at most 127 (value at most 2). *)
Lemma flush_normal_word : forall raw,0<=raw<2^32 ->
  (raw/2^23) mod 2^8<>0 -> (raw/2^23) mod 2^8<>255 -> raw<2^31 -> (raw/2^23) mod 2^8<=127 ->
  value_premise_wordb 54 raw=true /\ normal_premise_wordb raw=true.
Proof.
  intros raw Range E0 E255 Positive Small.
  assert (F:0<=raw mod 2^23<2^23) by (apply Z.mod_pos_bound;lia).
  assert (E:0<=(raw/2^23) mod 2^8<2^8) by (apply Z.mod_pos_bound;lia).
  unfold value_premise_wordb,normal_premise_wordb;rewrite (floating_finite_units_ieee Binary32 eq_refl).
  rewrite (flush_valid_words raw Range),(flush_unpack32 raw).
  cbn [floating_exponent floating_fraction floating_sign floating_classify].
  change (floating_exponent_capacity Binary32) with 256;change (floating_fraction_capacity Binary32) with (2^23).
  set (e:=(raw/2^23) mod 2^8) in *;set (f:=raw mod 2^23) in *.
  replace (e=?256-1) with false by (symmetry;apply Z.eqb_neq;lia).
  replace (e=?0) with false by (symmetry;apply Z.eqb_neq;lia).
  replace (2^31<=?raw) with false by (symmetry;apply Z.leb_gt;lia).
  split.
  2:{ unfold floating_classify;cbn [floating_exponent floating_fraction].
      change (floating_exponent_capacity Binary32) with 256.
      replace (e=?0) with false by (symmetry;apply Z.eqb_neq;lia).
      replace (e=?256-1) with false by (symmetry;apply Z.eqb_neq;lia);reflexivity. }
  apply Z.ltb_lt.
  assert (P:2^(e-1)<=2^126) by (apply Z.pow_le_mono_r;lia).
  assert (Q:0<2^(e-1)) by (apply Z.pow_pos_nonneg;lia).
  rewrite Z.abs_eq by nia.
  change (2^(54+149)) with (2^24*2^126*2^53).
  nia.
Qed.

(** ** The flush tail's result satisfies both premises, for every binary32 word *)
Theorem flush_unit_word_premises : forall raw,0<=raw<2^32 ->
  value_premise_wordb 54 (flush_unit_word raw)=true /\ normal_premise_wordb (flush_unit_word raw)=true.
Proof.
  intros raw Range.
  assert (Floor:0<=flush_floor_word<2^32) by (unfold flush_floor_word;lia).
  assert (One:0<=flush_one_word<2^32) by (unfold flush_one_word;lia).
  unfold flush_unit_word.
  destruct (flush_oleb flush_floor_word raw) eqn:Low.
  - destruct (flush_oleb raw flush_one_word) eqn:High;[|split;reflexivity].
    rewrite (flush_ole_spec _ _ Floor Range),(flush_decode32 raw Range) in Low.
    rewrite (flush_ole_spec _ _ Range One),(flush_decode32 raw Range) in High.
    rewrite flush_decode_floor in Low.
    rewrite flush_decode_one in High.
    cbv zeta in Low,High.
    assert (F:0<=raw mod 2^23<2^23) by (apply Z.mod_pos_bound;lia).
    assert (E:0<=(raw/2^23) mod 2^8<2^8) by (apply Z.mod_pos_bound;lia).
    set (e:=(raw/2^23) mod 2^8) in *;set (f:=raw mod 2^23) in *.
    destruct (Z.leb_spec (2^31) raw) as [Neg|Pos].
    { destruct (e=?0),(f=?0),(e=?255);cbn in Low;discriminate. }
    destruct (Z.eqb_spec e 0) as [E0|E0].
    { destruct (Z.eqb_spec f 0);cbn in Low;try discriminate.
      destruct f as [|p|p];[lia| |lia];cbn in Low.
      rewrite Pos.compare_cont_spec in Low.
      destruct (Pos.compare_spec 8388608 p);cbn in Low;try discriminate;lia. }
    destruct (Z.eqb_spec e 255) as [E255|E255].
    { destruct (Z.eqb_spec f 0);cbn in Low,High;discriminate. }
    apply flush_normal_word;try assumption.
    cbn [SFcompare floating_compare_result] in High.
    destruct (Z.compare_spec (e-150) (-23));lia||discriminate.
  - split;reflexivity.
Qed.

(** On a word in [0, 1] (a sigmoid's), the tail keeps every word from [2^-126] up and gives [+0] below it. *)
Theorem flush_unit_word_unit : forall raw,0<=raw<=flush_one_word ->
  flush_unit_word raw=(if raw<?flush_floor_word then flush_zero_word else raw).
Proof.
  intros raw Range.
  assert (R:0<=raw<2^32) by (unfold flush_one_word in Range;lia).
  assert (Floor:0<=flush_floor_word<2^32) by (unfold flush_floor_word;lia).
  assert (One:0<=flush_one_word<2^32) by (unfold flush_one_word;lia).
  unfold flush_one_word in Range.
  assert (F:0<=raw mod 2^23<2^23) by (apply Z.mod_pos_bound;lia).
  assert (D:0<=raw/2^23<2^8) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  assert (Split:raw=2^23*((raw/2^23) mod 2^8)+raw mod 2^23)
    by (rewrite (Z.mod_small (raw/2^23));[apply Z.div_mod;lia|lia]).
  assert (E127:(raw/2^23) mod 2^8<=127)
    by (rewrite Z.mod_small by lia;apply Z.div_le_upper_bound;lia).
  set (e:=(raw/2^23) mod 2^8) in *;set (f:=raw mod 2^23) in *.
  assert (Le:flush_oleb raw flush_one_word=true).
  { rewrite (flush_ole_spec _ _ R One),(flush_decode32 raw R).
    rewrite flush_decode_one.
    cbv zeta;fold e f.
    replace (2^31<=?raw) with false by (symmetry;apply Z.leb_gt;lia).
    destruct (Z.eqb_spec e 0);[destruct (Z.eqb_spec f 0);[reflexivity|];
      destruct f as [|p|p];[lia| |lia];reflexivity|].
    replace (e=?255) with false by (symmetry;apply Z.eqb_neq;lia).
    cbn [SFcompare floating_compare_result].
    destruct (Z.compare_spec (e-150) (-23)) as [Ceq|Clt|Cgt];try reflexivity;[|lia].
    assert (f=0) by lia.
    replace (f+2^23) with 8388608 by lia;cbn;reflexivity. }
  assert (Low:flush_oleb flush_floor_word raw=(flush_floor_word<=?raw)).
  { rewrite (flush_ole_spec _ _ Floor R),(flush_decode32 raw R).
    rewrite flush_decode_floor.
    cbv zeta;fold e f.
    replace (2^31<=?raw) with false by (symmetry;apply Z.leb_gt;lia).
    unfold flush_floor_word.
    destruct (Z.eqb_spec e 0) as [E0|E0].
    - replace (8388608<=?raw) with false by (symmetry;apply Z.leb_gt;lia).
      destruct (Z.eqb_spec f 0) as [F0|F0];[reflexivity|].
      destruct f as [|p|p] eqn:Fp;[lia| |lia];cbn [SFcompare floating_compare_result Z.to_pos].
      assert (G:(8388608 ?= p)%positive=Gt) by (apply Pos.compare_gt_iff;lia).
      unfold Pos.compare in G;cbn [Z.compare];rewrite G;reflexivity.
    - replace (8388608<=?raw) with true by (symmetry;apply Z.leb_le;lia).
      replace (e=?255) with false by (symmetry;apply Z.eqb_neq;lia).
      cbn [SFcompare floating_compare_result].
      destruct (Z.compare_spec (-149) (e-150)) as [Ceq|Clt|Cgt];[|reflexivity|lia].
      destruct (f+2^23) as [|p|p] eqn:Fp;try lia.
      cbn [Z.to_pos].
      assert (C:(8388608 ?= p)%positive<>Gt) by (rewrite Pos.compare_gt_iff;lia).
      unfold Pos.compare in C;cbn [Z.compare].
      destruct (Pos.compare_cont Eq 8388608 p);[reflexivity|reflexivity|contradiction]. }
  unfold flush_unit_word;rewrite Low.
  destruct (Z.leb_spec flush_floor_word raw);destruct (Z.ltb_spec raw flush_floor_word);try lia.
  - rewrite Le;reflexivity.
  - reflexivity.
Qed.

(** The tail's result is a binary32 word. *)
Lemma flush_unit_word_range : forall raw,0<=raw<2^32 -> 0<=flush_unit_word raw<2^32.
Proof.
  intros raw Range;unfold flush_unit_word,flush_zero_word,flush_one_word.
  repeat match goal with |- context[if ?b then _ else _]=>destruct b end;lia.
Qed.
