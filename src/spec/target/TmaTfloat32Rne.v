(** Hopper packed tiled TFloat32 load. PTX ISA 8.3, sections 5.5.1 and
    5.5.3.3, specify nearest-even tensor element rounding and zero fill.
    The exact SM90 bit encoding of the non-FTZ TFloat32 map is a scoped
    target premise. It covers source normal words or signed zero that
    round to finite normal words or signed zero. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics TmaMulticast.
Open Scope Z_scope.

Definition tf32_rne_magnitude m :=
  let q:=m/8192 in let r:=m mod 8192 in
  8192*(if (4096<?r) || ((r=?4096) && Z.odd q) then q+1 else q).

Definition tf32_rne_word raw :=
  let m:=raw mod 2^31 in raw-m+tf32_rne_magnitude m.

(** [0x7f7ff000] is the first magnitude that rounds to infinity. *)
Definition tma_rne_inputb raw :=
  floating_raw_validb Binary32 raw &&
  let m:=raw mod 2^31 in (m=?0) || ((8388608<=?m) && (m<?2139090944)).

Lemma tf32_rne_magnitude_range : forall m,8388608<=m<2139090944 ->
  8388608<=tf32_rne_magnitude m<2139095040.
Proof.
  intros m Range. unfold tf32_rne_magnitude.
  pose proof (Z.div_mod m 8192 ltac:(lia)) as Split.
  pose proof (Z.mod_pos_bound m 8192 ltac:(lia)) as Low.
  destruct ((4096<?m mod 8192) || (m mod 8192=?4096) && Z.odd (m/8192)) eqn:Round.
  - apply orb_true_iff in Round as [Above|Tie].
    + apply Z.ltb_lt in Above;lia.
    + apply andb_true_iff in Tie as [Equal _];apply Z.eqb_eq in Equal;lia.
  - lia.
Qed.

Lemma tf32_rne_magnitude_aligned : forall m,tf32_rne_magnitude m mod 8192=0.
Proof. intros;unfold tf32_rne_magnitude;rewrite Z.mul_comm,Z.mod_mul by lia;reflexivity. Qed.

Lemma tf32_rne_magnitude_zero : tf32_rne_magnitude 0=0.
Proof. reflexivity. Qed.

Lemma tma_rne_word_facts : forall raw,tma_rne_inputb raw=true ->
  floating_raw_valid Binary32 (tf32_rne_word raw) /\
  tf32_wordb (tf32_rne_word raw)=true /\
  (tf32_rne_word raw mod 2^31=0 \/
   8388608<=tf32_rne_word raw mod 2^31<2139095040).
Proof.
  intros raw Input;unfold tma_rne_inputb in Input;apply andb_true_iff in Input as [Valid Magnitude].
  apply floating_raw_validb_spec in Valid.
  change (0<=raw<4294967296) in Valid.
  set (m:=raw mod 2147483648) in *.
  pose proof (Z.div_mod raw 2147483648 ltac:(lia)) as Decompose;fold m in Decompose.
  pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as Low;fold m in Low.
  pose proof (tf32_rne_magnitude_aligned m) as Aligned.
  cbn [Z.pow_pos Pos.pow] in Magnitude.
  change (((m=?0) || ((8388608<=?m)&&(m<?2139090944)))=true) in Magnitude.
  rewrite orb_true_iff,Z.eqb_eq,andb_true_iff,Z.leb_le,Z.ltb_lt in Magnitude.
  assert (ResultMagnitude:tf32_rne_magnitude m=0 \/ 8388608<=tf32_rne_magnitude m<2139095040).
  { destruct Magnitude as [->|Range];[left;exact tf32_rne_magnitude_zero|right;apply tf32_rne_magnitude_range;exact Range]. }
  assert (Rounded:tf32_rne_word raw=2147483648*(raw/2147483648)+tf32_rne_magnitude m).
  { unfold tf32_rne_word;change (raw-m+tf32_rne_magnitude m=2147483648*(raw/2147483648)+tf32_rne_magnitude m);lia. }
  assert (ResultRange:floating_raw_valid Binary32 (tf32_rne_word raw)).
  { change (0<=tf32_rne_word raw<4294967296);rewrite Rounded;destruct ResultMagnitude;lia. }
  split;[exact ResultRange|split].
  - unfold tf32_wordb;apply andb_true_iff;split;[now apply floating_raw_validb_spec|].
    rewrite tf32_land_low,Z.eqb_eq,Rounded,Z.add_mod by lia.
    rewrite Aligned, Z.mul_mod by lia;reflexivity.
  - rewrite Rounded,Z.add_comm.
    replace (2147483648*(raw/2147483648)) with ((raw/2147483648)*2147483648) by lia.
    change (tf32_rne_magnitude m + raw/2147483648*2147483648) with
      (tf32_rne_magnitude m + raw/2147483648*2147483648).
    rewrite !Z.mod_add by lia.
    rewrite Z.mod_small;[exact ResultMagnitude|destruct ResultMagnitude;lia].
Qed.

Theorem tma_rne_word_fixed_for_wgmma : forall raw,tma_rne_inputb raw=true ->
  tf32_rna_word (tf32_rne_word raw)=tf32_rne_word raw.
Proof.
  intros raw Input;destruct (tma_rne_word_facts raw Input) as [Valid [Word Magnitude]].
  apply tf32_rna_word_fixed;[exact Word|].
  unfold tf32_nan_wordb;rewrite tf32_land_magnitude;apply Z.ltb_ge.
  destruct Magnitude;unfold tf32_infinity_bits;lia.
Qed.

(** Scope of the native descriptor operation. Each packed map encodes
    [32, K/32, rows] with contiguous FP32 backing, SW128 and unit strides.
    Both actors use the non-FTZ selector. The unicast reaches its own CTA;
    the multicast reaches the two destinations named by mask 3. Existing
    transport conformance owns transaction counts, framing and reuse. *)
Definition tma_rne_boxb (map:mc_map) (load:mc_load) :=
  Z.eqb (mc_d0 map) 32 && (mc_d1 map<=?512) && Z.eqb (mc_rows map) 128 &&
  Z.eqb (mc_c load) 0 && mc_map_validb map && mc_load_validb map load.

(** The deep direct producer uses exactly 1024 chunks and 32768 contiguous
    words per row. Its pitch, alignment, full 128-row box and mask remain
    part of the premise. *)
Definition tma_deep_rne_boxb (map:mc_map) (load:mc_load) :=
  Z.eqb (mc_d0 map) 32 && Z.eqb (mc_d1 map) 1024 && Z.eqb (mc_rows map) 128 &&
  Z.eqb (mc_c load) 0 && mc_map_validb map && mc_load_validb map load.

Definition tma_rne_conformance_for (box:mc_map->mc_load->bool)
  (copy:mc_map->mc_load->(Z->Z)->(nat->Z->Z)->Prop) : Prop :=
  forall map load raw landed receiver row k,
    box map load=true -> copy map load raw landed ->
    mc_inb load receiver=true -> 0<=row<128 -> 0<=k<32 ->
    tma_rne_inputb (raw (mc_element map load row k))=true ->
    landed receiver (mc_address load row k)=tf32_rne_word (raw (mc_element map load row k)).

Definition h100_tma_tfloat32_rne_conformance := tma_rne_conformance_for tma_rne_boxb.
Definition h100_tma_tfloat32_rne_deep_conformance := tma_rne_conformance_for tma_deep_rne_boxb.
