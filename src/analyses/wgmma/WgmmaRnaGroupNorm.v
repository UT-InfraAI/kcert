(** Layout of the in-register GroupNorm after an m64n128k8 contraction.
    The two sets of 32 registers are the two channel groups of width 64.
    For a row, four neighboring lanes hold its 64 values as eight pairs per
    lane. These are exactly the inputs of the measured XOR-1/XOR-2 reduction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
Open Scope nat_scope.

Definition wgrn_register group half pair word := 32*group+4*pair+2*half+word.
Definition wgrn_local_column lane pair word := 8*pair+2*(lane mod 4)+word.
Definition wgrn_local_row lane half := 16*(lane/32)+(lane mod 32)/4+8*half.

Lemma wgrn_accumulator_placement : forall group half lane pair word,
  group<2 -> half<2 -> lane<128 -> pair<8 -> word<2 ->
  let slot:=wgrn_register group half pair word in
  slot<64 /\
  wg_d_row lane slot=wgrn_local_row lane half /\
  wg_d_col lane slot=64*group+wgrn_local_column lane pair word.
Proof.
  intros group half lane pair word Group Half Lane Pair Word slot.
  unfold slot,wgrn_register,wgrn_local_row,wgrn_local_column,wg_d_row,wg_d_col.
  assert (H:2*half+word<4) by lia.
  assert (R2:(32*group+4*pair+2*half+word)/2=16*group+2*pair+half).
  { replace (32*group+4*pair+2*half+word) with (word+(16*group+2*pair+half)*2) by lia.
    rewrite Nat.div_add,Nat.div_small by lia;lia. }
  assert (R4:(32*group+4*pair+2*half+word)/4=8*group+pair).
  { replace (32*group+4*pair+2*half+word) with (2*half+word+(8*group+pair)*4) by lia.
    rewrite Nat.div_add,Nat.div_small by lia;lia. }
  assert (M2:(32*group+4*pair+2*half+word) mod 2=word).
  { replace (32*group+4*pair+2*half+word) with (word+(16*group+2*pair+half)*2) by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small by lia;reflexivity. }
  rewrite R2,R4,M2. repeat split;try lia.
  replace (16*group+2*pair+half) with (half+(8*group+pair)*2) by lia.
  rewrite Nat.Div0.mod_add,(Nat.mod_small half 2 Half). reflexivity.
Qed.

Lemma wgrn_group_column_covered : forall column,column<64 ->
  exists lane pair word,lane<4 /\ pair<8 /\ word<2 /\ wgrn_local_column lane pair word=column.
Proof.
  intros column Column.
  exists (column mod 8/2),(column/8),(column mod 8 mod 2).
  pose proof (Nat.mod_upper_bound column 8 ltac:(lia)) as M8.
  pose proof (Nat.mod_upper_bound (column mod 8) 2 ltac:(lia)) as M2.
  pose proof (Nat.div_mod column 8 ltac:(lia)).
  pose proof (Nat.div_mod (column mod 8) 2 ltac:(lia)).
  repeat split;try lia.
  unfold wgrn_local_column;rewrite (Nat.mod_small (column mod 8/2) 4) by lia;lia.
Qed.

(** Channel coefficients are loaded two words at a time from the same
    contiguous group slice as the corresponding accumulator pair. *)
Lemma wgrn_coefficient_pair_aligned : forall base group lane pair columns,
  base mod 128=0 -> group<2 -> lane<128 -> pair<8 -> base+128<=columns ->
  let first:=base+64*group+wgrn_local_column lane pair 0 in
  first mod 2=0 /\ first+1<columns /\
  base+64*group+wgrn_local_column lane pair 1=first+1.
Proof.
  intros base group lane pair columns B G L P C first.
  pose proof (Nat.div_mod base 128 ltac:(lia)) as D;rewrite B in D.
  pose proof (Nat.mod_upper_bound lane 4 ltac:(lia)).
  unfold first,wgrn_local_column.
  split;[|split;lia].
  replace (base+64*group+(8*pair+2*(lane mod 4)+0))
    with ((64*(base/128)+32*group+4*pair+lane mod 4)*2) by lia.
  rewrite Nat.Div0.mod_mul;reflexivity.
Qed.
