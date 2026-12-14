(** * Layout facts of the TF32 [wgmma] machine (#578).
    - Register fragments: the accumulator map [(t, i) -> (wg_d_row, wg_d_col)]
      is a bijection from the [128 * N/2] thread registers onto the [64 x N]
      tile, with inverse [(wg_d_thread, wg_d_register)]; every output is
      owned exactly once. The same holds for the A fragment of the register
      form ([64 x 8], four registers).
    - Swizzle: [wg_xor_swizzle B] is an involution that keeps every 16-byte
      chunk, every [16*2^B]-byte row line and every [128*2^B]-byte swizzle
      atom; it is a bijection of each atom.
    - Addresses: under [wg_descriptor_validb d R], element [(r, k)] of an
      [R x 8] K-major operand has one address, distinct elements have
      distinct addresses, and every address is 4-byte aligned and lies in
      [[wg_footprint_low d, wg_footprint_high d R)], which ends below [2^18].
    - Descriptors: decoding an encoded descriptor gives its fields back, and
      [matrix-descriptor-encode] keeps a 16-byte aligned address below [2^18].
    - Staging: every plan of valid descriptors has images that hold the
      staged operands at the descriptor addresses. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
Import ListNotations.

Ltac wg_divmod_term a c :=
  let q:=fresh "q" in let r:=fresh "r" in
  pose proof (Nat.div_mod a c ltac:(discriminate)); pose proof (Nat.mod_upper_bound a c ltac:(discriminate));
  set (r:=a mod c) in *; set (q:=a/c) in *.
(** Linear arithmetic over [nat] with division and remainder by constants. *)
Ltac wg_nlia := repeat match goal with
  | |- context [?a / ?c] => wg_divmod_term a c
  | |- context [?a mod ?c] => wg_divmod_term a c
  | H:context [?a / ?c] |- _ => wg_divmod_term a c
  | H:context [?a mod ?c] |- _ => wg_divmod_term a c
  end; lia.

(** ** Register fragments *)
Lemma wg_tile_n_validb_spec : forall n,wg_tile_n_validb n=true -> n mod 8=0 /\ 0<n<=256.
Proof.
  intros n H;unfold wg_tile_n_validb in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[M P] L];apply Nat.eqb_eq in M;apply Nat.ltb_lt in P;apply Nat.leb_le in L;lia.
Qed.
Lemma wg_d_row_bound : forall t i,t<128 -> wg_d_row t i<64.
Proof. intros;unfold wg_d_row;wg_nlia. Qed.
Lemma wg_d_col_bound : forall n t i,n mod 8=0 -> i<wg_d_registers n -> wg_d_col t i<n.
Proof. intros n t i M I;unfold wg_d_col,wg_d_registers in *;wg_nlia. Qed.
Lemma wg_d_thread_bound : forall row col,row<64 -> wg_d_thread row col<128.
Proof. intros;unfold wg_d_thread;wg_nlia. Qed.
Lemma wg_d_register_bound : forall n row col,n mod 8=0 -> col<n -> wg_d_register row col<wg_d_registers n.
Proof. intros n row col M C;unfold wg_d_register,wg_d_registers;wg_nlia. Qed.
Lemma wg_d_thread_inverse : forall t i,t<128 -> wg_d_thread (wg_d_row t i) (wg_d_col t i)=t.
Proof. intros;unfold wg_d_thread,wg_d_row,wg_d_col;wg_nlia. Qed.
Lemma wg_d_register_inverse : forall t i,wg_d_register (wg_d_row t i) (wg_d_col t i)=i.
Proof. intros;unfold wg_d_register,wg_d_row,wg_d_col;wg_nlia. Qed.
Lemma wg_d_row_inverse : forall row col,row<64 -> wg_d_row (wg_d_thread row col) (wg_d_register row col)=row.
Proof. intros;unfold wg_d_thread,wg_d_register,wg_d_row;wg_nlia. Qed.
Lemma wg_d_col_inverse : forall row col,wg_d_col (wg_d_thread row col) (wg_d_register row col)=col.
Proof. intros;unfold wg_d_thread,wg_d_register,wg_d_col;wg_nlia. Qed.

(** Distinct thread registers hold distinct outputs. *)
Theorem wg_d_fragment_injective : forall t i t' i',t<128 -> t'<128 ->
  wg_d_row t i=wg_d_row t' i' -> wg_d_col t i=wg_d_col t' i' -> t=t' /\ i=i'.
Proof.
  intros t i t' i' T T' R C.
  assert (Th:wg_d_thread (wg_d_row t i) (wg_d_col t i)=wg_d_thread (wg_d_row t' i') (wg_d_col t' i')) by (rewrite R,C;reflexivity).
  assert (Re:wg_d_register (wg_d_row t i) (wg_d_col t i)=wg_d_register (wg_d_row t' i') (wg_d_col t' i')) by (rewrite R,C;reflexivity).
  rewrite !wg_d_thread_inverse in Th by assumption;rewrite !wg_d_register_inverse in Re;split;assumption.
Qed.
(** Each output of the [64 x N] tile is held by exactly one thread register. *)
Theorem wg_d_owned_once : forall n,wg_tile_n_validb n=true -> forall row col,row<64 -> col<n ->
  exists t i,t<128 /\ i<wg_d_registers n /\ wg_d_row t i=row /\ wg_d_col t i=col /\
  forall t' i',t'<128 -> i'<wg_d_registers n -> wg_d_row t' i'=row -> wg_d_col t' i'=col -> t'=t /\ i'=i.
Proof.
  intros n Valid row col Row Col;destruct (wg_tile_n_validb_spec n Valid) as [M _].
  exists (wg_d_thread row col),(wg_d_register row col).
  refine (conj (wg_d_thread_bound _ _ Row) (conj (wg_d_register_bound _ _ _ M Col)
    (conj (wg_d_row_inverse _ _ Row) (conj (wg_d_col_inverse _ _) _)))).
  intros t' i' T' I' R' C';subst row col;split;symmetry;[apply wg_d_thread_inverse;exact T'|apply wg_d_register_inverse].
Qed.
(** Every register of every thread holds an output of the tile. *)
Theorem wg_d_fragment_in_tile : forall n,wg_tile_n_validb n=true -> forall t i,t<128 -> i<wg_d_registers n ->
  wg_d_row t i<64 /\ wg_d_col t i<n.
Proof.
  intros n Valid t i T I;destruct (wg_tile_n_validb_spec n Valid) as [M _].
  split;[apply wg_d_row_bound;exact T|apply wg_d_col_bound;assumption].
Qed.

Lemma wg_a_row_bound : forall t i,t<128 -> wg_a_row t i<64.
Proof. intros;unfold wg_a_row;wg_nlia. Qed.
Lemma wg_a_col_bound : forall t i,i<4 -> wg_a_col t i<8.
Proof. intros;unfold wg_a_col;wg_nlia. Qed.
Lemma wg_a_thread_bound : forall row col,row<64 -> wg_a_thread row col<128.
Proof. intros;unfold wg_a_thread;wg_nlia. Qed.
Lemma wg_a_register_bound : forall row col,col<8 -> wg_a_register row col<4.
Proof. intros;unfold wg_a_register;wg_nlia. Qed.
Lemma wg_a_thread_inverse : forall t i,t<128 -> i<4 -> wg_a_thread (wg_a_row t i) (wg_a_col t i)=t.
Proof. intros;unfold wg_a_thread,wg_a_row,wg_a_col;wg_nlia. Qed.
Lemma wg_a_register_inverse : forall t i,i<4 -> wg_a_register (wg_a_row t i) (wg_a_col t i)=i.
Proof. intros;unfold wg_a_register,wg_a_row,wg_a_col;wg_nlia. Qed.
Lemma wg_a_row_inverse : forall row col,row<64 -> col<8 -> wg_a_row (wg_a_thread row col) (wg_a_register row col)=row.
Proof. intros;unfold wg_a_thread,wg_a_register,wg_a_row;wg_nlia. Qed.
Lemma wg_a_col_inverse : forall row col,col<8 -> wg_a_col (wg_a_thread row col) (wg_a_register row col)=col.
Proof. intros;unfold wg_a_thread,wg_a_register,wg_a_col;wg_nlia. Qed.
Theorem wg_a_owned_once : forall row col,row<64 -> col<8 ->
  exists t i,t<128 /\ i<4 /\ wg_a_row t i=row /\ wg_a_col t i=col /\
  forall t' i',t'<128 -> i'<4 -> wg_a_row t' i'=row -> wg_a_col t' i'=col -> t'=t /\ i'=i.
Proof.
  intros row col Row Col;exists (wg_a_thread row col),(wg_a_register row col).
  refine (conj (wg_a_thread_bound _ _ Row) (conj (wg_a_register_bound _ _ Col)
    (conj (wg_a_row_inverse _ _ Row Col) (conj (wg_a_col_inverse _ _ Col) _)))).
  intros t' i' T' I' R' C';subst row col;split;symmetry;[apply wg_a_thread_inverse|apply wg_a_register_inverse];assumption.
Qed.

(** ** The swizzle XOR pattern *)
Open Scope Z_scope.
Lemma wg_lxor_high : forall x m n,0<=x -> 0<=n -> 0<=m<2^n -> Z.lxor x m/2^n=x/2^n.
Proof.
  intros x m n X N M.
  rewrite <-!Z.shiftr_div_pow2 by lia;rewrite Z.shiftr_lxor.
  rewrite (Z.shiftr_div_pow2 m n N),(Z.div_small m (2^n) M),Z.lxor_0_r;reflexivity.
Qed.
Lemma wg_lxor_nonnegative : forall x m,0<=x -> 0<=m -> 0<=Z.lxor x m.
Proof. intros;apply Z.lxor_nonneg;split;intros;lia. Qed.
Lemma wg_swizzle_mask_bound : forall bits x,0<=bits -> 0<=((x/128) mod 2^bits)*16<2^(4+bits).
Proof.
  intros bits x B;pose proof (Z.mod_pos_bound (x/128) (2^bits) ltac:(apply Z.pow_pos_nonneg;lia)).
  rewrite Z.pow_add_r by lia;change (2^4) with 16;lia.
Qed.
Lemma wg_xor_swizzle_nonnegative : forall bits x,0<=bits -> 0<=x -> 0<=wg_xor_swizzle bits x.
Proof. intros bits x B X;unfold wg_xor_swizzle;apply wg_lxor_nonnegative;[exact X|];pose proof (wg_swizzle_mask_bound bits x B);lia. Qed.
(** The swizzle keeps the bits above [4 + B]: the row line of [16*2^B] bytes. *)
Theorem wg_xor_swizzle_line : forall bits x,0<=bits -> 0<=x ->
  wg_xor_swizzle bits x/2^(4+bits)=x/2^(4+bits).
Proof. intros bits x B X;unfold wg_xor_swizzle;apply wg_lxor_high;[exact X|lia|apply wg_swizzle_mask_bound;exact B]. Qed.
(** For [B <= 3] it keeps the bits from 7: the 128-byte row and the atom. *)
Theorem wg_xor_swizzle_row : forall bits x,0<=bits<=3 -> 0<=x -> wg_xor_swizzle bits x/128=x/128.
Proof.
  intros bits x B X;pose proof (wg_swizzle_mask_bound bits x ltac:(lia)) as Mb.
  assert (2^(4+bits)<=2^7) by (apply Z.pow_le_mono_r;lia).
  unfold wg_xor_swizzle;exact (wg_lxor_high x (((x/128) mod 2^bits)*16) 7 X ltac:(lia) ltac:(lia)).
Qed.
Theorem wg_xor_swizzle_involutive : forall bits x,0<=bits<=3 -> 0<=x ->
  wg_xor_swizzle bits (wg_xor_swizzle bits x)=x.
Proof.
  intros bits x B X;unfold wg_xor_swizzle at 1;rewrite (wg_xor_swizzle_row bits x B X).
  unfold wg_xor_swizzle;rewrite Z.lxor_assoc,Z.lxor_nilpotent,Z.lxor_0_r;reflexivity.
Qed.
Theorem wg_xor_swizzle_injective : forall bits x y,0<=bits<=3 -> 0<=x -> 0<=y ->
  wg_xor_swizzle bits x=wg_xor_swizzle bits y -> x=y.
Proof.
  intros bits x y B X Y E;rewrite <-(wg_xor_swizzle_involutive bits x B X),<-(wg_xor_swizzle_involutive bits y B Y),E;reflexivity.
Qed.
(** It keeps each 16-byte chunk: the low four bits. *)
Theorem wg_xor_swizzle_chunk : forall bits x,0<=bits -> 0<=x -> wg_xor_swizzle bits x mod 16=x mod 16.
Proof.
  intros bits x B X;unfold wg_xor_swizzle;change 16 with (2^4) at 2 3.
  apply Z.bits_inj';intros n N.
  rewrite !Z.testbit_mod_pow2 by lia;rewrite Z.lxor_spec.
  destruct (Z.ltb_spec n 4);cbn [andb];[|reflexivity].
  replace (((x/128) mod 2^bits)*16) with (Z.shiftl ((x/128) mod 2^bits) 4) by (rewrite Z.shiftl_mul_pow2 by lia;reflexivity).
  rewrite Z.shiftl_spec_low by lia;apply Bool.xorb_false_r.
Qed.
(** Within an atom of [128*2^B] bytes the swizzle is a bijection. *)
Theorem wg_xor_swizzle_atom : forall bits x,0<=bits<=3 -> 0<=x ->
  wg_xor_swizzle bits x/(128*2^bits)=x/(128*2^bits).
Proof.
  intros bits x B X;assert (0<2^bits) by (apply Z.pow_pos_nonneg;lia).
  rewrite <-!Z.div_div by lia;rewrite wg_xor_swizzle_row by lia;reflexivity.
Qed.
Theorem wg_xor_swizzle_atom_bijective : forall bits base,0<=bits<=3 -> 0<=base -> base mod (128*2^bits)=0 ->
  (forall x,base<=x<base+128*2^bits -> base<=wg_xor_swizzle bits x<base+128*2^bits) /\
  (forall x y,base<=x<base+128*2^bits -> base<=y<base+128*2^bits ->
     wg_xor_swizzle bits x=wg_xor_swizzle bits y -> x=y) /\
  (forall y,base<=y<base+128*2^bits -> exists x,base<=x<base+128*2^bits /\ wg_xor_swizzle bits x=y).
Proof.
  intros bits base B Base Aligned;set (A:=128*2^bits) in *.
  assert (Pos:0<A) by (unfold A;pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia));lia).
  assert (Inside:forall x,base<=x<base+A -> base<=wg_xor_swizzle bits x<base+A).
  { intros x Range.
    pose proof (Z.div_mod base A ltac:(lia)) as D;rewrite Aligned,Z.add_0_r in D.
    assert (Q:x/A=base/A) by (symmetry;apply (Z.div_unique_pos x A (base/A) (x-base));lia).
    pose proof (wg_xor_swizzle_atom bits x B ltac:(lia)) as E;fold A in E;rewrite Q in E.
    pose proof (wg_xor_swizzle_nonnegative bits x ltac:(lia) ltac:(lia)).
    pose proof (Z.div_mod (wg_xor_swizzle bits x) A ltac:(lia));pose proof (Z.mod_pos_bound (wg_xor_swizzle bits x) A Pos).
    pose proof (Z.div_mod base A ltac:(lia));rewrite Aligned in H2;rewrite E in H0;lia. }
  split;[exact Inside|split].
  - intros x y Rx Ry;apply wg_xor_swizzle_injective;lia.
  - intros y Ry;exists (wg_xor_swizzle bits y);split;[apply Inside;exact Ry|apply wg_xor_swizzle_involutive;lia].
Qed.
Lemma wg_xor_swizzle_zero : forall x,wg_xor_swizzle 0 x=x.
Proof. intros;unfold wg_xor_swizzle;rewrite Z.pow_0_r,Z.mod_1_r,Z.mul_0_l,Z.lxor_0_r;reflexivity. Qed.

(** ** Descriptors *)
Lemma wg_swizzle_decode_code : forall mode,wg_swizzle_decode (wg_swizzle_code mode)=mode.
Proof. intros [| | |];reflexivity. Qed.
Lemma wg_split_field : forall low high n,0<=low<n -> 0<=high -> (low+n*high) mod n=low /\ (low+n*high)/n=high.
Proof.
  intros low high n L H;split.
  - rewrite Z.mul_comm,Z.mod_add,Z.mod_small by lia;reflexivity.
  - rewrite Z.mul_comm,Z.div_add,Z.div_small by lia;lia.
Qed.
Lemma wg_fields_rangeb_spec : forall d,wg_fields_rangeb d=true ->
  0<=wg_start d<2^14 /\ 0<=wg_leading d<2^14 /\ 0<=wg_stride d<2^14 /\ 0<=wg_base_offset d<8.
Proof.
  intros d H;unfold wg_fields_rangeb in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[[[[[A B] C] D] E] F] G] I].
  apply Z.leb_le in A,C,E,G;apply Z.ltb_lt in B,D,F,I;lia.
Qed.
Theorem wg_descriptor_decode_encode : forall d,wg_fields_rangeb d=true ->
  wg_descriptor_decode (wg_descriptor_encode d)=d.
Proof.
  intros [s l t b m] Range;destruct (wg_fields_rangeb_spec _ Range) as [S [L [T B]]];cbn in S,L,T,B.
  assert (C:0<=wg_swizzle_code m<4) by (destruct m;cbn;lia).
  unfold wg_descriptor_encode,wg_descriptor_decode;cbn [wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  set (y4:=wg_swizzle_code m).
  assert (W3:b+2^13*y4=b+2^13*y4) by reflexivity.
  replace (s+2^16*l+2^32*t+2^49*b+2^62*y4) with (s+2^16*(l+2^16*(t+2^17*(b+2^13*y4)))) by ring.
  assert (P3:0<=b+2^13*y4) by lia.
  assert (P2:0<=t+2^17*(b+2^13*y4)) by lia.
  assert (P1:0<=l+2^16*(t+2^17*(b+2^13*y4))) by lia.
  destruct (wg_split_field s (l+2^16*(t+2^17*(b+2^13*y4))) (2^16) ltac:(lia) P1) as [_ D16].
  assert (M14:(s+2^16*(l+2^16*(t+2^17*(b+2^13*y4)))) mod 2^14=s).
  { replace (s+2^16*(l+2^16*(t+2^17*(b+2^13*y4)))) with (s+2^14*(4*(l+2^16*(t+2^17*(b+2^13*y4))))) by ring.
    apply wg_split_field;lia. }
  assert (D32:(s+2^16*(l+2^16*(t+2^17*(b+2^13*y4))))/2^32=t+2^17*(b+2^13*y4)).
  { change (2^32) with (2^16*2^16);rewrite <-Z.div_div,D16 by lia;apply wg_split_field;lia. }
  assert (D49:(s+2^16*(l+2^16*(t+2^17*(b+2^13*y4))))/2^49=b+2^13*y4).
  { change (2^49) with (2^32*2^17);rewrite <-Z.div_div,D32 by lia;apply wg_split_field;lia. }
  assert (D62:(s+2^16*(l+2^16*(t+2^17*(b+2^13*y4))))/2^62=y4).
  { change (2^62) with (2^49*2^13);rewrite <-Z.div_div,D49 by lia;apply wg_split_field;lia. }
  rewrite M14,D16,D32,D49,D62.
  assert (Ml:(l+2^16*(t+2^17*(b+2^13*y4))) mod 2^14=l).
  { replace (l+2^16*(t+2^17*(b+2^13*y4))) with (l+2^14*(4*(t+2^17*(b+2^13*y4)))) by ring;apply wg_split_field;lia. }
  assert (Mt:(t+2^17*(b+2^13*y4)) mod 2^14=t).
  { replace (t+2^17*(b+2^13*y4)) with (t+2^14*(8*(b+2^13*y4))) by ring;apply wg_split_field;lia. }
  assert (Mb:(b+2^13*y4) mod 8=b).
  { replace (b+2^13*y4) with (b+8*(2^10*y4)) by ring;apply wg_split_field;lia. }
  rewrite Ml,Mt,Mb,(Z.mod_small y4 4 C);unfold y4;rewrite wg_swizzle_decode_code;reflexivity.
Qed.
(** [matrix-descriptor-encode] keeps a 16-byte aligned shared address below [2^18]. *)
Theorem wg_field_encode_exact : forall bytes,0<=bytes<2^18 -> bytes mod 16=0 -> 16*wg_field_encode bytes=bytes.
Proof.
  intros bytes Range Aligned;unfold wg_field_encode.
  change 262143 with (Z.ones 18);rewrite Z.land_ones,Z.mod_small by lia.
  pose proof (Z.div_mod bytes 16 ltac:(lia));lia.
Qed.

(** ** Element addresses *)
Lemma wg_swizzle_bits_range : forall mode,0<=wg_swizzle_bits mode<=3.
Proof. intros [| | |];cbn;lia. Qed.
Lemma wg_swizzle_width_value : forall mode,wg_swizzle_width mode=2^(4+wg_swizzle_bits mode).
Proof. intros mode;unfold wg_swizzle_width;rewrite Z.pow_add_r by (pose proof (wg_swizzle_bits_range mode);lia);reflexivity. Qed.

Record wg_valid_facts d (rows:nat) : Prop := {
  wgv_start:0<=wg_start d<2^14;
  wgv_leading:0<=wg_leading d<2^14;
  wgv_stride:0<=wg_stride d<2^14;
  wgv_rows:(0<rows)%nat /\ (rows mod 8=0)%nat;
  wgv_high:wg_footprint_high d rows<=2^18}.
Lemma wg_descriptor_validb_facts : forall d rows,wg_descriptor_validb d rows=true -> wg_valid_facts d rows.
Proof.
  intros d rows H;unfold wg_descriptor_validb in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[[[F _] R] M] _] Hi].
  destruct (wg_fields_rangeb_spec d F) as [S [L [T _]]].
  apply Nat.ltb_lt in R;apply Nat.eqb_eq in M;apply Z.leb_le in Hi;constructor;auto.
Qed.
Lemma wg_swizzle_none_dec : forall mode,{mode=WgSwizzleNone}+{mode<>WgSwizzleNone}.
Proof. intros [| | |];[left;reflexivity|right;discriminate..]. Qed.
Lemma wg_swizzled_width : forall mode,mode<>WgSwizzleNone -> 32<=wg_swizzle_width mode /\ 1<=wg_swizzle_bits mode.
Proof. intros [| | |] H;[congruence|..];vm_compute;split;discriminate. Qed.
Lemma wg_linear_address_none : forall d r k,wg_swizzle_mode d=WgSwizzleNone ->
  wg_linear_address d r k=16*wg_start d+Z.of_nat (r/8)*(16*wg_stride d)+Z.of_nat (r mod 8)*16+
    Z.of_nat (k/4)*(16*wg_leading d)+Z.of_nat (k mod 4)*4.
Proof. intros d r k M;unfold wg_linear_address;rewrite M;reflexivity. Qed.
Lemma wg_linear_address_swizzled : forall d r k,wg_swizzle_mode d<>WgSwizzleNone ->
  wg_linear_address d r k=16*wg_start d+Z.of_nat (r/8)*(16*wg_stride d)+
    Z.of_nat (r mod 8)*wg_swizzle_width (wg_swizzle_mode d)+4*Z.of_nat k.
Proof. intros d r k M;unfold wg_linear_address;destruct (wg_swizzle_mode d);[congruence|reflexivity..]. Qed.
Lemma wg_footprint_high_none : forall d rows,wg_swizzle_mode d=WgSwizzleNone ->
  wg_footprint_high d rows=16*wg_start d+(Z.of_nat (rows/8)-1)*(16*wg_stride d)+16*wg_leading d+128.
Proof. intros d rows M;unfold wg_footprint_high;rewrite M;reflexivity. Qed.
Lemma wg_footprint_high_swizzled : forall d rows,wg_swizzle_mode d<>WgSwizzleNone ->
  wg_footprint_high d rows=wg_footprint_low d+(Z.of_nat (rows/8)-1)*(16*wg_stride d)+wg_swizzle_atom (wg_swizzle_mode d).
Proof. intros d rows M;unfold wg_footprint_high;destruct (wg_swizzle_mode d);[congruence|reflexivity..]. Qed.
Lemma wg_descriptor_validb_none : forall d rows,wg_descriptor_validb d rows=true -> wg_swizzle_mode d=WgSwizzleNone ->
  wg_cores_disjointb d (rows/8)=true.
Proof.
  intros d rows H M;unfold wg_descriptor_validb in H;rewrite M in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[_ Mode] _];exact Mode.
Qed.
Lemma wg_descriptor_validb_swizzled : forall d rows,wg_descriptor_validb d rows=true -> wg_swizzle_mode d<>WgSwizzleNone ->
  (16*wg_start d) mod 32=0 /\ wg_footprint_low d mod wg_swizzle_atom (wg_swizzle_mode d)=0 /\
  ((rows/8<=1)%nat \/ (16*wg_stride d) mod wg_swizzle_atom (wg_swizzle_mode d)=0 /\
     wg_swizzle_atom (wg_swizzle_mode d)<=16*wg_stride d).
Proof.
  intros d rows H M;unfold wg_descriptor_validb in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[_ Mode] _].
  assert (Generic:((16*wg_start d) mod 32=?0) && (wg_footprint_low d mod wg_swizzle_atom (wg_swizzle_mode d)=?0) &&
    (Nat.leb (rows/8) 1 || ((16*wg_stride d) mod wg_swizzle_atom (wg_swizzle_mode d)=?0) &&
      (wg_swizzle_atom (wg_swizzle_mode d)<=?16*wg_stride d))=true).
  { unfold wg_footprint_low in *;destruct (wg_swizzle_mode d);[congruence|exact Mode..]. }
  repeat rewrite Bool.andb_true_iff in Generic;destruct Generic as [[S L] G].
  apply Z.eqb_eq in S,L;rewrite Bool.orb_true_iff,Bool.andb_true_iff in G.
  split;[exact S|split;[exact L|]].
  destruct G as [G|[G1 G2]];[left;apply Nat.leb_le;exact G|right;apply Z.eqb_eq in G1;apply Z.leb_le in G2;split;assumption].
Qed.

(** Two decompositions [g*P + u] with [0 <= u < Q <= P] agree. *)
Lemma wg_unique_split : forall g1 g2 u1 u2 P Q,0<=u1<Q -> 0<=u2<Q -> Q<=P -> 0<=g1 -> 0<=g2 ->
  g1*P+u1=g2*P+u2 -> g1=g2 /\ u1=u2.
Proof.
  intros g1 g2 u1 u2 P Q U1 U2 QP G1 G2 E.
  destruct (Z.lt_total g1 g2) as [Lt|[Eq|Gt]].
  - assert ((g2-g1)*P>=P) by nia;nia.
  - subst;lia.
  - assert ((g1-g2)*P>=P) by nia;nia.
Qed.

(** The swizzled linear offsets [g*SBO + rr*W + 4*k] determine [(g, rr, k)]. *)
Lemma wg_swizzled_split : forall W SBO (g1 g2 rr1 rr2 k1 k2 groups:nat),
  32<=W -> 0<=SBO -> (g1<groups)%nat -> (g2<groups)%nat -> ((groups<=1)%nat \/ 8*W<=SBO) ->
  (rr1<8)%nat -> (rr2<8)%nat -> (k1<8)%nat -> (k2<8)%nat ->
  Z.of_nat g1*SBO+(Z.of_nat rr1*W+4*Z.of_nat k1)=Z.of_nat g2*SBO+(Z.of_nat rr2*W+4*Z.of_nat k2) ->
  g1=g2 /\ rr1=rr2 /\ k1=k2.
Proof.
  intros W SBO g1 g2 rr1 rr2 k1 k2 groups Wb Sb G1 G2 Groups R1 R2 K1 K2 E.
  assert (U1:0<=Z.of_nat rr1*W+4*Z.of_nat k1<8*W) by nia.
  assert (U2:0<=Z.of_nat rr2*W+4*Z.of_nat k2<8*W) by nia.
  assert (Gs:g1=g2 /\ Z.of_nat rr1*W+4*Z.of_nat k1=Z.of_nat rr2*W+4*Z.of_nat k2).
  { destruct Groups as [Few|Far].
    - assert (g1=0%nat) by lia;assert (g2=0%nat) by lia;subst;split;[reflexivity|lia].
    - destruct (wg_unique_split (Z.of_nat g1) (Z.of_nat g2) _ _ SBO (8*W) U1 U2 Far ltac:(lia) ltac:(lia) E) as [A B].
      split;[lia|exact B]. }
  destruct Gs as [Gs Inner];subst g2.
  destruct (wg_unique_split (Z.of_nat rr1) (Z.of_nat rr2) (4*Z.of_nat k1) (4*Z.of_nat k2) W W
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [A B].
  repeat split;lia.
Qed.

(** The linear (pre-swizzle) address is injective. *)
Lemma wg_linear_injective : forall d rows,wg_descriptor_validb d rows=true ->
  forall r1 k1 r2 k2,(r1<rows)%nat -> (k1<8)%nat -> (r2<rows)%nat -> (k2<8)%nat ->
  wg_linear_address d r1 k1=wg_linear_address d r2 k2 -> r1=r2 /\ k1=k2.
Proof.
  intros d rows Valid r1 k1 r2 k2 R1 K1 R2 K2 E.
  destruct (wg_descriptor_validb_facts d rows Valid) as [S L T [RP RM] _].
  pose proof (Nat.div_mod r1 8 ltac:(lia));pose proof (Nat.mod_upper_bound r1 8 ltac:(lia)).
  pose proof (Nat.div_mod r2 8 ltac:(lia));pose proof (Nat.mod_upper_bound r2 8 ltac:(lia)).
  pose proof (Nat.div_mod k1 4 ltac:(lia));pose proof (Nat.mod_upper_bound k1 4 ltac:(lia)).
  pose proof (Nat.div_mod k2 4 ltac:(lia));pose proof (Nat.mod_upper_bound k2 4 ltac:(lia)).
  pose proof (Nat.div_mod rows 8 ltac:(lia)) as Rows.
  assert (G1:(r1/8<rows/8)%nat) by (apply Nat.div_lt_upper_bound;lia).
  assert (G2:(r2/8<rows/8)%nat) by (apply Nat.div_lt_upper_bound;lia).
  destruct (wg_swizzle_none_dec (wg_swizzle_mode d)) as [M|M].
  - (* no swizzle: the core matrices are disjoint *)
    pose proof (wg_descriptor_validb_none d rows Valid M) as Mode.
    rewrite !wg_linear_address_none in E by exact M.
    assert (J1:(k1/4<2)%nat) by (apply Nat.div_lt_upper_bound;lia).
    assert (J2:(k2/4<2)%nat) by (apply Nat.div_lt_upper_bound;lia).
    unfold wg_cores_disjointb in Mode;rewrite forallb_forall in Mode.
    specialize (Mode (r1/8)%nat ltac:(apply in_seq;lia));rewrite forallb_forall in Mode.
    specialize (Mode (r2/8)%nat ltac:(apply in_seq;lia));rewrite forallb_forall in Mode.
    specialize (Mode (k1/4)%nat ltac:(apply in_seq;lia));rewrite forallb_forall in Mode.
    specialize (Mode (k2/4)%nat ltac:(apply in_seq;lia)).
    unfold wg_core_offset in Mode;rewrite Bool.orb_true_iff,Bool.andb_true_iff,!Nat.eqb_eq,Z.leb_le in Mode.
    assert (Same:(r1/8=r2/8)%nat /\ (k1/4=k2/4)%nat).
    { destruct Mode as [Same|Far];[exact Same|exfalso].
      assert (0<=Z.of_nat (r1 mod 8)*16+Z.of_nat (k1 mod 4)*4<128) by lia.
      assert (0<=Z.of_nat (r2 mod 8)*16+Z.of_nat (k2 mod 4)*4<128) by lia.
      lia. }
    destruct Same as [SR SK];rewrite SR,SK in E.
    assert ((r1 mod 8=r2 mod 8)%nat /\ (k1 mod 4=k2 mod 4)%nat) as [MR MK] by lia.
    split;lia.
  - destruct (wg_descriptor_validb_swizzled d rows Valid M) as [_ [_ Groups]].
    rewrite !wg_linear_address_swizzled in E by exact M.
    unfold wg_swizzle_atom in Groups;destruct (wg_swizzled_width _ M) as [Wb _].
    destruct (wg_swizzled_split (wg_swizzle_width (wg_swizzle_mode d)) (16*wg_stride d) (r1/8) (r2/8) (r1 mod 8) (r2 mod 8)
      k1 k2 (rows/8) Wb ltac:(lia) G1 G2 ltac:(destruct Groups as [Gs|[_ Gs]];[left|right];assumption)
      ltac:(lia) ltac:(lia) K1 K2 ltac:(lia)) as [A [B C]].
    split;[lia|exact C].
Qed.

Lemma wg_linear_nonnegative : forall d rows r k,wg_descriptor_validb d rows=true -> 0<=wg_linear_address d r k.
Proof.
  intros d rows r k Valid;destruct (wg_descriptor_validb_facts d rows Valid) as [S L T _ _].
  destruct (wg_swizzle_none_dec (wg_swizzle_mode d)) as [M|M];
    [rewrite wg_linear_address_none by exact M;lia|].
  rewrite wg_linear_address_swizzled by exact M;destruct (wg_swizzled_width _ M);lia.
Qed.

(** Each element of an [R x 8] K-major operand has its own address. *)
Theorem wg_k_address_injective : forall d rows,wg_descriptor_validb d rows=true ->
  forall r1 k1 r2 k2,(r1<rows)%nat -> (k1<8)%nat -> (r2<rows)%nat -> (k2<8)%nat ->
  wg_k_address d r1 k1=wg_k_address d r2 k2 -> r1=r2 /\ k1=k2.
Proof.
  intros d rows Valid r1 k1 r2 k2 R1 K1 R2 K2 E;unfold wg_k_address in E.
  apply wg_xor_swizzle_injective in E;
    [|apply wg_swizzle_bits_range|apply (wg_linear_nonnegative d rows);exact Valid|apply (wg_linear_nonnegative d rows);exact Valid].
  exact (wg_linear_injective d rows Valid r1 k1 r2 k2 R1 K1 R2 K2 E).
Qed.

(** The swizzled address stays in the row line of its linear address. *)
Lemma wg_swizzled_bounds : forall bits S SBO (g groups rr k:nat),
  1<=bits<=3 -> 0<=S -> 0<=SBO -> S mod 32=0 ->
  (S-S mod 2^(4+bits)) mod (8*2^(4+bits))=0 -> (g<groups)%nat ->
  ((groups<=1)%nat \/ SBO mod (8*2^(4+bits))=0) -> (rr<8)%nat -> (k<8)%nat ->
  let x:=wg_xor_swizzle bits (S+Z.of_nat g*SBO+Z.of_nat rr*2^(4+bits)+4*Z.of_nat k) in
  S-S mod 2^(4+bits)<=x<S-S mod 2^(4+bits)+(Z.of_nat groups-1)*SBO+8*2^(4+bits) /\ x mod 4=0.
Proof.
  intros bits S SBO g groups rr k B Sb Tb S32 Low G Groups R K x.
  set (W:=2^(4+bits)) in *.
  assert (W32:W=32*2^(bits-1)) by (unfold W;replace (4+bits) with (5+(bits-1)) by lia;rewrite Z.pow_add_r by lia;reflexivity).
  assert (P:0<2^(bits-1)) by (apply Z.pow_pos_nonneg;lia).
  assert (Wpos:32<=W) by lia.
  set (L:=S-S mod W) in *.
  pose proof (Z.mod_pos_bound S W ltac:(lia)) as SM.
  (* the offset of the start inside its line is a multiple of 32 below W *)
  assert (S0:(S mod W) mod 32=0).
  { rewrite Z.mod_mod_divide by (exists (2^(bits-1));lia);exact S32. }
  assert (S0b:S mod W+28<W).
  { pose proof (Z.div_mod (S mod W) 32 ltac:(lia)) as D;rewrite S0 in D.
    assert ((S mod W)/32<2^(bits-1)) by (apply Z.div_lt_upper_bound;lia);lia. }
  assert (LW:L mod W=0).
  { unfold L;rewrite Zminus_mod,Z.mod_mod,Z.sub_diag by lia;reflexivity. }
  assert (LWq:L=W*(L/W)) by (pose proof (Z.div_mod L W ltac:(lia));lia).
  assert (GS:exists c,Z.of_nat g*SBO=W*c /\ 0<=c).
  { destruct Groups as [Few|Mult].
    - exists 0;assert (g=0%nat) by lia;subst;lia.
    - pose proof (Z.div_mod SBO (8*W) ltac:(lia)) as D;rewrite Mult in D.
      exists (Z.of_nat g*(8*(SBO/(8*W))));split;[lia|].
      assert (0<=SBO/(8*W)) by (apply Z.div_pos;lia);lia. }
  destruct GS as [c [GSc Cpos]].
  set (base:=L+Z.of_nat g*SBO+Z.of_nat rr*W).
  assert (Bq:base=W*(L/W+c+Z.of_nat rr)) by (unfold base;lia).
  assert (Lin:S+Z.of_nat g*SBO+Z.of_nat rr*W+4*Z.of_nat k=base+(S mod W+4*Z.of_nat k)) by (unfold base,L;lia).
  assert (Lq:(S+Z.of_nat g*SBO+Z.of_nat rr*W+4*Z.of_nat k)/W=L/W+c+Z.of_nat rr).
  { rewrite Lin;symmetry;apply (Z.div_unique_pos _ W _ (S mod W+4*Z.of_nat k));lia. }
  assert (L0:0<=L) by (unfold L;pose proof (Z.mod_le S W Sb ltac:(lia));lia).
  assert (Line:x/W=L/W+c+Z.of_nat rr).
  { unfold x,W;rewrite wg_xor_swizzle_line by lia;fold W;exact Lq. }
  assert (X0:0<=x) by (unfold x;apply wg_xor_swizzle_nonnegative;lia).
  pose proof (Z.div_mod x W ltac:(lia)) as Dx;pose proof (Z.mod_pos_bound x W ltac:(lia)).
  rewrite Line in Dx.
  assert (Gm:Z.of_nat g*SBO<=(Z.of_nat groups-1)*SBO) by (apply Z.mul_le_mono_nonneg_r;lia).
  split;[split;nia|].
  assert (Chunk:x mod 16=(S+Z.of_nat g*SBO+Z.of_nat rr*W+4*Z.of_nat k) mod 16)
    by (unfold x;apply wg_xor_swizzle_chunk;lia).
  assert (Four:(S+Z.of_nat g*SBO+Z.of_nat rr*W+4*Z.of_nat k) mod 4=0).
  { rewrite Lin,Bq.
    pose proof (Z.div_mod (S mod W) 32 ltac:(lia)) as D;rewrite S0,Z.add_0_r in D.
    apply Z.mod_divide;[lia|].
    apply Z.divide_add_r;[apply Z.divide_mul_l;exists (8*2^(bits-1));lia|].
    apply Z.divide_add_r;[exists (8*((S mod W)/32));lia|exists (Z.of_nat k);lia]. }
  rewrite <-(Z.mod_mod_divide x 16 4) by (exists 4;lia).
  rewrite Chunk,Z.mod_mod_divide by (exists 4;lia);exact Four.
Qed.

(** Every address lies in the footprint, below [2^18], and is 4-byte aligned. *)
Theorem wg_k_address_bounds : forall d rows,wg_descriptor_validb d rows=true ->
  forall r k,(r<rows)%nat -> (k<8)%nat ->
  wg_footprint_low d<=wg_k_address d r k<wg_footprint_high d rows /\ wg_k_address d r k mod 4=0 /\
  wg_footprint_high d rows<=2^18.
Proof.
  intros d rows Valid r k R K.
  destruct (wg_descriptor_validb_facts d rows Valid) as [S L T [RP RM] High].
  pose proof (Nat.div_mod r 8 ltac:(lia));pose proof (Nat.mod_upper_bound r 8 ltac:(lia)).
  pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
  pose proof (Nat.div_mod rows 8 ltac:(lia)) as Rows.
  assert (G:(r/8<rows/8)%nat) by (apply Nat.div_lt_upper_bound;lia).
  cut ((wg_footprint_low d<=wg_k_address d r k<wg_footprint_high d rows) /\ wg_k_address d r k mod 4=0);
    [intros [A B];split;[exact A|split;[exact B|exact High]]|].
  unfold wg_k_address;destruct (wg_swizzle_none_dec (wg_swizzle_mode d)) as [M|M];split.
  1,2:rewrite M,wg_linear_address_none by exact M;cbn [wg_swizzle_bits];rewrite wg_xor_swizzle_zero.
  - rewrite wg_footprint_high_none by exact M;unfold wg_footprint_low;rewrite M.
    replace ((16*wg_start d) mod wg_swizzle_width WgSwizzleNone) with 0
      by (change (wg_swizzle_width WgSwizzleNone) with 16;rewrite Z.mul_comm,Z.mod_mul;lia).
    assert (J:(k/4<=1)%nat) by (apply Nat.lt_succ_r,Nat.div_lt_upper_bound;lia).
    assert (Gm:Z.of_nat (r/8)*(16*wg_stride d)<=(Z.of_nat (rows/8)-1)*(16*wg_stride d)) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (Jm:Z.of_nat (k/4)*(16*wg_leading d)<=16*wg_leading d) by nia.
    split;nia.
  - apply Z.mod_divide;[lia|].
    exists (4*wg_start d+Z.of_nat (r/8)*(4*wg_stride d)+Z.of_nat (r mod 8)*4+Z.of_nat (k/4)*(4*wg_leading d)+Z.of_nat (k mod 4));ring.
  - destruct (wg_descriptor_validb_swizzled d rows Valid M) as [S32 [Lo Groups]].
    rewrite wg_footprint_high_swizzled,wg_linear_address_swizzled by exact M.
    unfold wg_swizzle_atom,wg_footprint_low in *.
    destruct (wg_swizzled_width _ M) as [_ Bits];pose proof (wg_swizzle_bits_range (wg_swizzle_mode d)) as Br.
    rewrite !wg_swizzle_width_value in *.
    destruct (wg_swizzled_bounds (wg_swizzle_bits (wg_swizzle_mode d)) (16*wg_start d) (16*wg_stride d) (r/8) (rows/8) (r mod 8) k
      ltac:(lia) ltac:(lia) ltac:(lia) S32 Lo G ltac:(destruct Groups as [Gs|[Gs _]];[left|right];assumption)
      ltac:(lia) K) as [Bounds _];exact Bounds.
  - destruct (wg_descriptor_validb_swizzled d rows Valid M) as [S32 [Lo Groups]].
    rewrite wg_linear_address_swizzled by exact M.
    unfold wg_swizzle_atom,wg_footprint_low in *.
    destruct (wg_swizzled_width _ M) as [_ Bits];pose proof (wg_swizzle_bits_range (wg_swizzle_mode d)) as Br.
    rewrite !wg_swizzle_width_value in *.
    destruct (wg_swizzled_bounds (wg_swizzle_bits (wg_swizzle_mode d)) (16*wg_start d) (16*wg_stride d) (r/8) (rows/8) (r mod 8) k
      ltac:(lia) ltac:(lia) ltac:(lia) S32 Lo G ltac:(destruct Groups as [Gs|[Gs _]];[left|right];assumption)
      ltac:(lia) K) as [_ Align];exact Align.
Qed.

(** ** Staging is satisfiable
    Injectivity makes the staging relation consistent: for valid
    descriptors, the image that maps the address of each element to its
    staged word exists. *)
Definition wg_elements (rows:nat) := flat_map (fun r=>map (fun k=>(r,k)) (seq 0 8)) (seq 0 rows).
Lemma wg_elements_in : forall rows r k,(r<rows)%nat -> (k<8)%nat -> In (r,k) (wg_elements rows).
Proof. intros;unfold wg_elements;apply in_flat_map;exists r;split;[apply in_seq;lia|apply in_map,in_seq;lia]. Qed.
Lemma wg_elements_bounds : forall rows p,In p (wg_elements rows) -> (fst p<rows)%nat /\ (snd p<8)%nat.
Proof.
  intros rows p H;unfold wg_elements in H;apply in_flat_map in H as [r [Hr Hk]].
  apply in_map_iff in Hk as [k [E Hk]];subst p;apply in_seq in Hr,Hk;cbn;lia.
Qed.
(** The staged image of one operand: the word of the element at an address, or [+0]. *)
Definition wg_image d (rows:nat) (word:nat->nat->Z) (address:Z) : Z :=
  match find (fun p=>Z.eqb (wg_k_address d (fst p) (snd p)) address) (wg_elements rows) with
  | Some p=>word (fst p) (snd p) | None=>0 end.
Theorem wg_image_staged : forall d rows word,wg_descriptor_validb d rows=true ->
  forall r k,(r<rows)%nat -> (k<8)%nat -> wg_image d rows word (wg_k_address d r k)=word r k.
Proof.
  intros d rows word Valid r k R K;unfold wg_image.
  destruct (find _ _) as [p|] eqn:F.
  - apply find_some in F as [In Eq];apply Z.eqb_eq in Eq.
    destruct (wg_elements_bounds rows p In) as [Pr Pk].
    destruct (wg_k_address_injective d rows Valid (fst p) (snd p) r k Pr Pk R K Eq) as [A B].
    rewrite A,B;reflexivity.
  - pose proof (find_none _ _ F (r,k) (wg_elements_in rows r k R K)) as E;cbn in E;rewrite Z.eqb_refl in E;discriminate.
Qed.
Theorem wg_staging_exists : forall s plan a b tile,wg_plan_validb s plan tile=true ->
  exists image_a image_b,wg_staged s plan a b tile image_a image_b.
Proof.
  intros s plan a b tile Valid.
  exists (fun st=>wg_image (wg_plan_a plan tile st) 64 (fun m k=>wg_a_word s a tile m (8*st+k))),
    (fun st=>wg_image (wg_plan_b plan tile st) (wg_tile_n s) (fun n k=>wg_b_word s b tile n (8*st+k))).
  intros st St;unfold wg_plan_validb in Valid;rewrite forallb_forall in Valid.
  specialize (Valid st ltac:(apply in_seq;lia));apply Bool.andb_true_iff in Valid as [Va Vb].
  split;intros;rewrite wg_image_staged by assumption;reflexivity.
Qed.
