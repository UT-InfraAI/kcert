(** * TMA staging of the TF32 [wgmma] GEMM kernel (#585, part of #560).
    With TMA staging (requested by [contraction.tf32_wgmma [grid] ["tma"]]),
    emit/WgmmaTf32GemmPrinter.v extends the 24 KB operand ring of
    analyses/wgmma/WgmmaGemmPlan.v by a 12 KB staging area in the same
    1024-byte aligned buffer: words [6144, 7424) hold the A box and words
    [7424, 9984) the B box of one half stage (16 K positions). Thread 0 issues
    one [cp.async.bulk.tensor] per operand into the staging area, completing
    on an mbarrier; every thread waits for the phase, reads its staged words,
    rounds them with the [tf32-rna/v1] graph (TMA copies raw words and cannot
    round) and stores the rounded words to the swizzled operand slots of the
    plain-load kernel. The [wgmma] machine, its premise and its plan
    ([wgg_plan], the descriptors) are unchanged.

    The tensor maps (the host side, runtime/launch/tensor_map.py) describe each
    operand as a two-dimensional FP32 tensor in tile mode, without swizzle or
    interleave, whose out-of-bounds elements read [+0]:
    - A: inner extent [kact], outer extent [rows], outer stride [4*P] bytes,
      box [20 x 64], box coordinates [(k - pad - sh, row0)];
    - B row-major: inner [N], outer [kact], stride [4*N], box [128 x 16],
      coordinates [(col0, k - pad)];
    - B transposed: inner [kact], outer [N], stride [4*Q], box [20 x 128],
      coordinates [(k - pad - sh, col0)].
    An H100 faults on a tile-mode copy whose inner start coordinate is not a
    multiple of 4 FP32 words (#597). With K inner, the half's start [k - pad]
    ([k] a multiple of 16) is rounded down by [sh = wgt_shift kact < 4], the
    box is 20 positions wide and element [kl] of the half is at inner offset
    [kl + sh] ([wgt_shift_aligned], [wgt_shift_coordinate]).
    The box lands in shared memory row-major: element [(x, y)] of a box of
    inner extent [bx] at word [y*bx + x] ([wgt_box_word]). [wgt_tile_value]
    states the word a tile-mode box element holds. The bulk copy, the
    mbarrier ([init], [arrive.expect_tx], [try_wait.parity]) and the async
    proxy are printer details outside these proofs, like the staging stores,
    fences and barriers of the plain-load kernel; this file proves the layout
    facts that the printed addresses rely on:
    - each thread's staged read is the box word of the element it rounds
      ([wgt_a_read_element], [wgt_b_read_element]), the reads of a half cover
      each box element once ([wgt_a_reads_cover], [wgt_b_reads_cover]), and
      the staging area is disjoint from the operand ring and inside the buffer
      for every shift [sh < 4]
      ([wgt_a_stage_bounds], [wgt_b_stage_bounds], [wgt_operand_words_below]);
    - the rounding pass's store index is the word index the machine reads
      ([wgt_a_store_index], [wgt_b_store_index]): for every step [st] the
      rounded word lands at [wg_k_address] of the plan's descriptor
      ([wgt_a_staged_address], [wgt_b_staged_address]);
    - the rounded tile value at the printed coordinates is the machine's
      staged operand word [wg_a_word] / [wg_b_word] of the caller instance
      [wgg_shape], [wgg_a], [wgg_b], including the [+0] front padding and the
      rows and columns beyond the matrix ([wgt_a_value], [wgt_b_value_nn],
      [wgt_b_value_tn]);
    - alignment: the two boxes start 128-byte aligned for a 1024-byte aligned
      buffer ([wgt_stage_aligned]), the K-inner box starts are 16-byte aligned
      ([wgt_shift_aligned]), a pitch that is a multiple of 4 words is a
      16-byte global stride ([wgt_stride_aligned]), and one half stage is
      [wgt_tx_bytes] = 15360 bytes (transposed B) or 13312 (row-major B). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan.
Import ListNotations.
Open Scope nat_scope.

(** ** The buffer and the boxes *)
Definition wgt_buffer_words : nat := 9*1024+768.
Definition wgt_buffer_bytes : Z := 39936.
Definition wgt_stage_a : nat := 6*1024.
Definition wgt_stage_b : nat := 7*1024+256.
(** K positions of a half stage, and the inner width of a box whose inner dimension is K (#597). *)
Definition wgt_box_k : nat := 16.
Definition wgt_box_w : nat := 20.
Definition wgt_tx_bytes (bt:bool) : Z :=
  (4*Z.of_nat (wgt_box_w*64+(if bt then wgt_box_w*wgg_tile_n else wgt_box_k*wgg_tile_n)))%Z.
Lemma wgt_tx_bytes_value : wgt_tx_bytes true=15360%Z /\ wgt_tx_bytes false=13312%Z.
Proof. split;reflexivity. Qed.
(** The rounding of the box start: [sh = (4 - pad mod 4) mod 4]. *)
Definition wgt_shift (kact:nat) : nat := (4-wgg_pad kact mod 4) mod 4.
(** A base the TMA kernel accepts: the plain-load base condition and the whole buffer inside the 18-bit window. *)
Definition wgt_base_validb (base:Z) := wgg_base_validb base && (base+wgt_buffer_bytes<=?2^18)%Z.
Lemma wgt_base_plain : forall base,wgt_base_validb base=true -> wgg_base_validb base=true.
Proof. intros base V;unfold wgt_base_validb in V;apply andb_true_iff in V;apply V. Qed.

(** Element [(x, y)] of a tile-mode box of inner extent [bx], row-major in shared memory. *)
Definition wgt_box_word (bx x y:nat) : nat := y*bx+x.
(** Element [(m, kl)] of the half ([kl < 16]) in a box shifted by [sh]. *)
Definition wgt_a_stage_index (sh m kl:nat) : nat := wgt_stage_a+wgt_box_word wgt_box_w (kl+sh) m.
Definition wgt_b_stage_index (bt:bool) (sh n kl:nat) : nat :=
  wgt_stage_b+(if bt then wgt_box_word wgt_box_w (kl+sh) n else wgt_box_word wgg_tile_n n kl).
(** The word a tile-mode box element holds: the tensor element at [(x, y)]
    (inner index [x], outer index [y], [stride] words per outer step) when it
    is inside the extents, else [+0]. *)
Definition wgt_tile_value (view:nat->Z) (inner outer stride:nat) (x y:Z) : Z :=
  if (0<=?x)%Z && (x<?Z.of_nat inner)%Z && (0<=?y)%Z && (y<?Z.of_nat outer)%Z
  then view (Z.to_nat y*stride+Z.to_nat x) else 0%Z.

(** ** The rounding pass
    Thread [t] reads staged word [i] at [wgt_*_read] and rounds element
    [(m, kl)] of A ([m = t/16 + 8i], [kl = t mod 16], 8 words) and of B
    ([n = t/16 + 8i], [kl = t mod 16] transposed; [n = t], [kl = i] row-major;
    16 words), the elements the plain-load kernel stages. The printed read
    index is [6144 + 20(t/16) + t mod 16 + sh + 160i] for A,
    [7424 + 20(t/16) + t mod 16 + sh + 160i] for the transposed B and
    [7424 + t + 128i] for the row-major B. *)
Definition wgt_a_read (sh t i:nat) : nat := wgt_stage_a+20*(t/16)+t mod 16+sh+160*i.
Definition wgt_b_read (bt:bool) (sh t i:nat) : nat :=
  if bt then wgt_stage_b+20*(t/16)+t mod 16+sh+160*i else wgt_stage_b+t+128*i.
Definition wgt_a_row (t i:nat) : nat := t/16+8*i.
Definition wgt_a_k (t i:nat) : nat := t mod 16.
Definition wgt_b_col (bt:bool) (t i:nat) : nat := if bt then t/16+8*i else t.
Definition wgt_b_k (bt:bool) (t i:nat) : nat := if bt then t mod 16 else i.

Lemma wgt_row_split : forall t i,t<128 -> (t/16+8*i)*16+t mod 16=t+128*i.
Proof. intros t i T;pose proof (Nat.div_mod t 16 ltac:(lia));lia. Qed.
Theorem wgt_a_read_element : forall sh t i,t<128 -> i<8 ->
  wgt_a_read sh t i=wgt_a_stage_index sh (wgt_a_row t i) (wgt_a_k t i) /\ wgt_a_row t i<64 /\ wgt_a_k t i<16.
Proof.
  intros sh t i T I;unfold wgt_a_read,wgt_a_stage_index,wgt_box_word,wgt_a_row,wgt_a_k,wgt_box_w.
  pose proof (Nat.mod_upper_bound t 16 ltac:(lia)).
  assert (t/16<8) by (apply Nat.Div0.div_lt_upper_bound;lia).
  split;[lia|split;lia].
Qed.
Theorem wgt_b_read_element : forall bt sh t i,t<128 -> i<16 ->
  wgt_b_read bt sh t i=wgt_b_stage_index bt sh (wgt_b_col bt t i) (wgt_b_k bt t i) /\
  wgt_b_col bt t i<wgg_tile_n /\ wgt_b_k bt t i<16.
Proof.
  intros bt sh t i T I;unfold wgt_b_read,wgt_b_stage_index,wgt_box_word,wgt_b_col,wgt_b_k,wgt_box_w,wgg_tile_n.
  destruct bt.
  - pose proof (Nat.mod_upper_bound t 16 ltac:(lia)).
    assert (t/16<8) by (apply Nat.Div0.div_lt_upper_bound;lia).
    split;[lia|split;lia].
  - split;[lia|split;lia].
Qed.

(** Every element of a box is read by exactly one thread and word. *)
Theorem wgt_a_reads_cover : forall m kl,m<64 -> kl<16 ->
  exists t i,t<128 /\ i<8 /\ wgt_a_row t i=m /\ wgt_a_k t i=kl /\
  forall t' i',t'<128 -> i'<8 -> wgt_a_row t' i'=m -> wgt_a_k t' i'=kl -> t'=t /\ i'=i.
Proof.
  intros m kl M K;exists (16*(m mod 8)+kl),(m/8).
  unfold wgt_a_row,wgt_a_k.
  pose proof (Nat.div_mod m 8 ltac:(lia));pose proof (Nat.mod_upper_bound m 8 ltac:(lia)).
  assert (m/8<8) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Q:(16*(m mod 8)+kl)/16=m mod 8).
  { replace (16*(m mod 8)+kl) with (kl+(m mod 8)*16) by lia;rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
  assert (R:(16*(m mod 8)+kl) mod 16=kl).
  { replace (16*(m mod 8)+kl) with (kl+(m mod 8)*16) by lia;rewrite Nat.Div0.mod_add;apply Nat.mod_small;lia. }
  rewrite Q,R;split;[lia|split;[lia|split;[lia|split;[reflexivity|]]]].
  intros t' i' T' I' Row Kl.
  pose proof (Nat.div_mod t' 16 ltac:(lia));pose proof (Nat.mod_upper_bound t' 16 ltac:(lia)).
  assert (t'/16<8) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Mi:(t'/16+8*i') mod 8=t'/16).
  { replace (t'/16+8*i') with (t'/16+i'*8) by lia;rewrite Nat.Div0.mod_add;apply Nat.mod_small;lia. }
  assert (Di:(t'/16+8*i')/8=i').
  { replace (t'/16+8*i') with (t'/16+i'*8) by lia;rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
  rewrite <-Row,Mi,Di;split;lia.
Qed.
Theorem wgt_b_reads_cover : forall bt n kl,n<wgg_tile_n -> kl<16 ->
  exists t i,t<128 /\ i<16 /\ wgt_b_col bt t i=n /\ wgt_b_k bt t i=kl /\
  forall t' i',t'<128 -> i'<16 -> wgt_b_col bt t' i'=n -> wgt_b_k bt t' i'=kl -> t'=t /\ i'=i.
Proof.
  intros bt n kl Nn K;unfold wgg_tile_n in Nn;destruct bt;unfold wgt_b_col,wgt_b_k.
  - exists (16*(n mod 8)+kl),(n/8).
    pose proof (Nat.div_mod n 8 ltac:(lia));pose proof (Nat.mod_upper_bound n 8 ltac:(lia)).
    assert (n/8<16) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Q:(16*(n mod 8)+kl)/16=n mod 8).
    { replace (16*(n mod 8)+kl) with (kl+(n mod 8)*16) by lia;rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
    assert (R:(16*(n mod 8)+kl) mod 16=kl).
    { replace (16*(n mod 8)+kl) with (kl+(n mod 8)*16) by lia;rewrite Nat.Div0.mod_add;apply Nat.mod_small;lia. }
    rewrite Q,R;split;[lia|split;[lia|split;[lia|split;[reflexivity|]]]].
    intros t' i' T' I' Row Kl.
    pose proof (Nat.div_mod t' 16 ltac:(lia));pose proof (Nat.mod_upper_bound t' 16 ltac:(lia)).
    assert (t'/16<8) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Mi:(t'/16+8*i') mod 8=t'/16).
    { replace (t'/16+8*i') with (t'/16+i'*8) by lia;rewrite Nat.Div0.mod_add;apply Nat.mod_small;lia. }
    assert (Di:(t'/16+8*i')/8=i').
    { replace (t'/16+8*i') with (t'/16+i'*8) by lia;rewrite Nat.div_add by lia;rewrite Nat.div_small by lia;lia. }
    rewrite <-Row,Mi,Di;split;lia.
  - exists n,kl;split;[lia|split;[lia|split;[reflexivity|split;[reflexivity|]]]].
    intros t' i' _ _ Col Kl;split;assumption.
Qed.

(** ** Bounds and disjointness *)
Theorem wgt_a_stage_bounds : forall sh m kl,sh<4 -> m<64 -> kl<16 ->
  wgt_stage_a<=wgt_a_stage_index sh m kl<wgt_stage_b.
Proof. intros sh m kl Sh M K;unfold wgt_a_stage_index,wgt_box_word,wgt_stage_a,wgt_stage_b,wgt_box_w;lia. Qed.
Theorem wgt_b_stage_bounds : forall bt sh n kl,sh<4 -> n<wgg_tile_n -> kl<16 ->
  wgt_stage_b<=wgt_b_stage_index bt sh n kl<wgt_buffer_words.
Proof.
  intros bt sh n kl Sh Nn K;unfold wgt_b_stage_index,wgt_box_word,wgt_stage_b,wgt_buffer_words,wgt_box_w,wgg_tile_n in *.
  destruct bt;lia.
Qed.
Lemma wgt_a_stage_injective : forall sh m kl m' kl',sh<4 -> kl<16 -> kl'<16 ->
  wgt_a_stage_index sh m kl=wgt_a_stage_index sh m' kl' -> m=m' /\ kl=kl'.
Proof. intros sh m kl m' kl' Sh K K' E;unfold wgt_a_stage_index,wgt_box_word,wgt_box_w in E;lia. Qed.
Lemma wgt_b_stage_injective : forall bt sh n kl n' kl',sh<4 -> n<wgg_tile_n -> n'<wgg_tile_n -> kl<16 -> kl'<16 ->
  wgt_b_stage_index bt sh n kl=wgt_b_stage_index bt sh n' kl' -> n=n' /\ kl=kl'.
Proof.
  intros bt sh n kl n' kl' Sh Nn Nn' K K' E;unfold wgt_b_stage_index,wgt_box_word,wgt_box_w,wgg_tile_n in *.
  destruct bt;lia.
Qed.
(** The operand ring is below the staging area: A slots below 2048, B slots in [2048, 6144). *)
Lemma wgt_operand_a_check : (forallb (fun m=>forallb (fun kk=>(0<=?wgg_a_word_index m kk)%Z && (wgg_a_word_index m kk<?2048)%Z) (seq 0 32)) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wgt_operand_b_check : (forallb (fun n=>forallb (fun kk=>(2048<=?wgg_b_word_index n kk)%Z && (wgg_b_word_index n kk<?6144)%Z) (seq 0 32)) (seq 0 128))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem wgt_operand_words_below : forall m n kk,m<64 -> n<wgg_tile_n -> kk<32 ->
  (0<=wgg_a_word_index m kk<2048)%Z /\ (2048<=wgg_b_word_index n kk<Z.of_nat wgt_stage_a)%Z.
Proof.
  intros m n kk M Nn K;pose proof wgt_operand_a_check as Ca;pose proof wgt_operand_b_check as Cb.
  rewrite forallb_forall in Ca,Cb;specialize (Ca m ltac:(apply in_seq;lia));specialize (Cb n ltac:(apply in_seq;unfold wgg_tile_n in Nn;lia)).
  rewrite forallb_forall in Ca,Cb;specialize (Ca kk ltac:(apply in_seq;lia));specialize (Cb kk ltac:(apply in_seq;lia)).
  apply andb_true_iff in Ca as [A0 A1];apply andb_true_iff in Cb as [B0 B1].
  apply Z.leb_le in A0,B0;apply Z.ltb_lt in A1,B1;unfold wgt_stage_a;split;lia.
Qed.

(** ** The rounding pass's stores
    The printed store index of thread [t], word [i], half [h]:
    A: [32(t/16) + ((t mod 16 + 16h) XOR 4(t/16)) + 256i];
    B transposed: the A index plus 2048;
    B row-major: [2048 + 256(t/8) + 32(t mod 8) + ((16h + i) XOR 4(t mod 8))]. *)
Definition wgt_a_store (t h i:nat) : Z :=
  (32*Z.of_nat (t/16)+Z.lxor (Z.of_nat (t mod 16+16*h)) (4*Z.of_nat (t/16))+256*Z.of_nat i)%Z.
Definition wgt_b_store (bt:bool) (t h i:nat) : Z :=
  if bt then (2048+wgt_a_store t h i)%Z
  else (2048+256*Z.of_nat (t/8)+32*Z.of_nat (t mod 8)+Z.lxor (Z.of_nat (16*h+i)) (4*Z.of_nat (t mod 8)))%Z.
Lemma wgt_store_check : (forallb (fun t=>forallb (fun h=>
    forallb (fun i=>Z.eqb (wgt_a_store t h i) (wgg_a_word_index (wgt_a_row t i) (16*h+wgt_a_k t i))) (seq 0 8) &&
    forallb (fun i=>Z.eqb (wgt_b_store true t h i) (wgg_b_word_index (wgt_b_col true t i) (16*h+wgt_b_k true t i)) &&
      Z.eqb (wgt_b_store false t h i) (wgg_b_word_index (wgt_b_col false t i) (16*h+wgt_b_k false t i))) (seq 0 16))
    (seq 0 2)) (seq 0 128))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem wgt_a_store_index : forall t h i,t<128 -> h<2 -> i<8 ->
  wgt_a_store t h i=wgg_a_word_index (wgt_a_row t i) (16*h+wgt_a_k t i).
Proof.
  intros t h i T H I;pose proof wgt_store_check as C.
  rewrite forallb_forall in C;specialize (C t ltac:(apply in_seq;lia)).
  rewrite forallb_forall in C;specialize (C h ltac:(apply in_seq;lia)).
  apply andb_true_iff in C as [C _];rewrite forallb_forall in C;specialize (C i ltac:(apply in_seq;lia)).
  apply Z.eqb_eq,C.
Qed.
Theorem wgt_b_store_index : forall bt t h i,t<128 -> h<2 -> i<16 ->
  wgt_b_store bt t h i=wgg_b_word_index (wgt_b_col bt t i) (16*h+wgt_b_k bt t i).
Proof.
  intros bt t h i T H I;pose proof wgt_store_check as C.
  rewrite forallb_forall in C;specialize (C t ltac:(apply in_seq;lia)).
  rewrite forallb_forall in C;specialize (C h ltac:(apply in_seq;lia)).
  apply andb_true_iff in C as [_ C];rewrite forallb_forall in C;specialize (C i ltac:(apply in_seq;lia)).
  apply andb_true_iff in C as [Ct Cf];destruct bt;apply Z.eqb_eq;assumption.
Qed.

(** Position [kk = 16h + kl] of a chunk is step [st] with [st mod 4 = 2h + kl/8]
    and column [kl mod 8]: the stored word is the one the machine reads at the
    descriptor address of that step. *)
Theorem wgt_a_staged_address : forall base st m k,(0<=base)%Z -> (base mod 1024=0)%Z -> m<64 -> k<8 ->
  let h:=(st mod 4)/2 in let kl:=8*(st mod 2)+k in
  h<2 /\ kl<16 /\ 16*h+kl=8*(st mod 4)+k /\
  wg_k_address (wgg_a_descriptor base st) m k=(base+4*wgg_a_word_index m (16*h+kl))%Z.
Proof.
  intros base st m k B0 B M K h kl.
  assert (S:16*h+kl=8*(st mod 4)+k).
  { unfold h,kl;pose proof (Nat.mod_upper_bound st 4 ltac:(lia)).
    replace (st mod 2) with ((st mod 4) mod 2)
      by (replace 4 with (2*2) by reflexivity;rewrite Nat.Div0.mod_mul_r;
          rewrite Nat.mul_comm,Nat.Div0.mod_add,Nat.Div0.mod_mod;reflexivity).
    pose proof (Nat.div_mod (st mod 4) 2 ltac:(lia));lia. }
  unfold h,kl in *;pose proof (Nat.mod_upper_bound st 4 ltac:(lia));pose proof (Nat.mod_upper_bound st 2 ltac:(lia)).
  split;[apply Nat.Div0.div_lt_upper_bound;lia|split;[lia|split;[exact S|]]].
  rewrite S;apply wgg_a_address;assumption.
Qed.
Theorem wgt_b_staged_address : forall base st n k,(0<=base)%Z -> (base mod 1024=0)%Z -> n<wgg_tile_n -> k<8 ->
  let h:=(st mod 4)/2 in let kl:=8*(st mod 2)+k in
  h<2 /\ kl<16 /\ 16*h+kl=8*(st mod 4)+k /\
  wg_k_address (wgg_b_descriptor base st) n k=(base+4*wgg_b_word_index n (16*h+kl))%Z.
Proof.
  intros base st n k B0 B Nn K h kl.
  destruct (wgt_a_staged_address base st 0 k B0 B ltac:(lia) K) as [Hh [Kl [S _]]].
  fold h kl in Hh,Kl,S.
  split;[exact Hh|split;[exact Kl|split;[exact S|]]].
  rewrite S;apply wgg_b_address;unfold wgg_tile_n in Nn;assumption.
Qed.

(** ** Values
    The rounded tile value at the printed coordinates is the machine's staged
    operand word. [k] is a machine position below the depth [D]; its source
    term is [k - pad], read as [+0] by the tile below [pad]. *)
Lemma wgt_rna_zero : tf32_rna_word 0=0%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma wgt_tile_value_in : forall view inner outer stride x y,(0<=x<Z.of_nat inner)%Z -> (0<=y<Z.of_nat outer)%Z ->
  wgt_tile_value view inner outer stride x y=view (Z.to_nat y*stride+Z.to_nat x).
Proof.
  intros view inner outer stride x y X Y;unfold wgt_tile_value.
  rewrite (proj2 (Z.leb_le 0 x) ltac:(lia)),(proj2 (Z.ltb_lt x (Z.of_nat inner)) ltac:(lia)),(proj2 (Z.leb_le 0 y) ltac:(lia)),
    (proj2 (Z.ltb_lt y (Z.of_nat outer)) ltac:(lia));reflexivity.
Qed.
Lemma wgt_tile_value_out : forall view inner outer stride x y,~((0<=x<Z.of_nat inner)%Z /\ (0<=y<Z.of_nat outer)%Z) ->
  wgt_tile_value view inner outer stride x y=0%Z.
Proof.
  intros view inner outer stride x y Out;unfold wgt_tile_value.
  destruct (Z.leb_spec 0 x),(Z.ltb_spec x (Z.of_nat inner)),(Z.leb_spec 0 y),(Z.ltb_spec y (Z.of_nat outer));
    cbn;try reflexivity;exfalso;apply Out;split;lia.
Qed.
Theorem wgt_a_value : forall gs A rows kact tile m k,
  gt_a_transposed (gt_operands gs)=false -> gt_a_batched (gt_operands gs)=false ->
  k<wgg_depth kact ->
  tf32_rna_word (wgt_tile_value A kact rows (gt_pitch gs) (Z.of_nat k-Z.of_nat (wgg_pad kact))
    (Z.of_nat (wg_tile_row (wgg_shape gs rows kact) tile+m)))=
  wg_a_word (wgg_shape gs rows kact) (wgg_a gs A kact) tile m k.
Proof.
  intros gs A rows kact tile m k At Ab K.
  pose proof (wgg_pad_sum kact) as Pad.
  set (row:=wg_tile_row (wgg_shape gs rows kact) tile+m).
  unfold wg_a_word;fold row;cbn [wgg_shape wg_rows].
  destruct (Nat.ltb_spec row rows) as [In|Out].
  - unfold wgg_a,wg_index;cbn [wgg_shape wg_depth].
    destruct (wgg_index_split _ row k K) as [Mk Dk];cbv zeta;rewrite Mk,Dk.
    destruct (Nat.ltb_spec k (wgg_pad kact)) as [Lo|Hi].
    + rewrite wgt_tile_value_out by lia;reflexivity.
    + rewrite wgt_tile_value_in by lia;f_equal;unfold gt_a_index;rewrite At,Ab;f_equal;lia.
  - rewrite wgt_tile_value_out by lia;exact wgt_rna_zero.
Qed.
Theorem wgt_b_value_nn : forall gs B rows kact tile n k,
  gt_b_transposed (gt_operands gs)=false -> gt_batch_rows (gt_operands gs)=0 ->
  k<wgg_depth kact ->
  tf32_rna_word (wgt_tile_value B (gt_columns gs) kact (gt_columns gs)
    (Z.of_nat (wg_tile_col (wgg_shape gs rows kact) tile+n)) (Z.of_nat k-Z.of_nat (wgg_pad kact)))=
  wg_b_word (wgg_shape gs rows kact) (wgg_b gs B kact) tile n k.
Proof.
  intros gs B rows kact tile n k Bt Unbatched K.
  pose proof (wgg_pad_sum kact) as Pad.
  set (col:=wg_tile_col (wgg_shape gs rows kact) tile+n).
  unfold wg_b_word;fold col;cbn [wgg_shape wg_cols].
  destruct (Nat.ltb_spec col (gt_columns gs)) as [In|Out].
  - unfold wgg_b,wg_index;cbn [wgg_shape wg_depth].
    destruct (wgg_index_split _ col k K) as [Mk Dk];cbv zeta;rewrite Mk,Dk.
    destruct (Nat.ltb_spec k (wgg_pad kact)) as [Lo|Hi].
    + rewrite wgt_tile_value_out by lia;reflexivity.
    + rewrite wgt_tile_value_in by lia;f_equal;unfold gt_b_index;rewrite Unbatched;unfold gt_b_inner;rewrite Bt;f_equal;lia.
  - rewrite wgt_tile_value_out by lia;exact wgt_rna_zero.
Qed.
Theorem wgt_b_value_tn : forall gs B rows kact tile n k,
  gt_b_transposed (gt_operands gs)=true -> gt_batch_rows (gt_operands gs)=0 ->
  k<wgg_depth kact ->
  tf32_rna_word (wgt_tile_value B kact (gt_columns gs) (gt_b_pitch (gt_operands gs))
    (Z.of_nat k-Z.of_nat (wgg_pad kact)) (Z.of_nat (wg_tile_col (wgg_shape gs rows kact) tile+n)))=
  wg_b_word (wgg_shape gs rows kact) (wgg_b gs B kact) tile n k.
Proof.
  intros gs B rows kact tile n k Bt Unbatched K.
  pose proof (wgg_pad_sum kact) as Pad.
  set (col:=wg_tile_col (wgg_shape gs rows kact) tile+n).
  unfold wg_b_word;fold col;cbn [wgg_shape wg_cols].
  destruct (Nat.ltb_spec col (gt_columns gs)) as [In|Out].
  - unfold wgg_b,wg_index;cbn [wgg_shape wg_depth].
    destruct (wgg_index_split _ col k K) as [Mk Dk];cbv zeta;rewrite Mk,Dk.
    destruct (Nat.ltb_spec k (wgg_pad kact)) as [Lo|Hi].
    + rewrite wgt_tile_value_out by lia;reflexivity.
    + rewrite wgt_tile_value_in by lia;f_equal;unfold gt_b_index;rewrite Unbatched;unfold gt_b_inner;rewrite Bt;f_equal;lia.
  - rewrite wgt_tile_value_out by lia;exact wgt_rna_zero.
Qed.

(** ** Alignment *)
Theorem wgt_stage_aligned : forall base,(base mod 1024=0)%Z ->
  ((base+4*Z.of_nat wgt_stage_a) mod 128=0)%Z /\ ((base+4*Z.of_nat wgt_stage_b) mod 128=0)%Z.
Proof.
  intros base B;pose proof (wgg_atom_base base B) as E;unfold wgt_stage_a,wgt_stage_b.
  change (4*Z.of_nat (6*1024))%Z with 24576%Z;change (4*Z.of_nat (7*1024+256))%Z with 29696%Z.
  rewrite E;split;[replace (1024*(base/1024)+24576)%Z with ((8*(base/1024)+192)*128)%Z by lia
    |replace (1024*(base/1024)+29696)%Z with ((8*(base/1024)+232)*128)%Z by lia];apply Z.mod_mul;lia.
Qed.
(** The K-inner box start of a half at chunk position [k0] (a multiple of 4) is a multiple of 4 words. *)
Theorem wgt_shift_aligned : forall kact k0,k0 mod 4=0 ->
  wgt_shift kact<4 /\ ((Z.of_nat k0-Z.of_nat (wgg_pad kact)-Z.of_nat (wgt_shift kact)) mod 4=0)%Z.
Proof.
  intros kact k0 K0;unfold wgt_shift;set (p:=wgg_pad kact).
  pose proof (Nat.mod_upper_bound p 4 ltac:(lia)) as Pm.
  split;[apply Nat.mod_upper_bound;lia|].
  pose proof (Nat.div_mod p 4 ltac:(lia)) as Pd;pose proof (Nat.div_mod k0 4 ltac:(lia)) as Kd;rewrite K0 in Kd.
  assert (Sh:(4-p mod 4) mod 4+p mod 4=4 \/ p mod 4=0 /\ (4-p mod 4) mod 4=0).
  { destruct (p mod 4) as [|[|[|[|]]]] eqn:Q;cbn;try lia. }
  destruct Sh as [Sh|[Z0 Z1]].
  - replace (Z.of_nat k0-Z.of_nat p-Z.of_nat ((4-p mod 4) mod 4))%Z
      with ((Z.of_nat (k0/4)-Z.of_nat (p/4)-1)*4)%Z by lia;apply Z.mod_mul;lia.
  - rewrite Z1;replace (Z.of_nat k0-Z.of_nat p-Z.of_nat 0)%Z with ((Z.of_nat (k0/4)-Z.of_nat (p/4))*4)%Z by lia;
      apply Z.mod_mul;lia.
Qed.
(** Element [kl] of the half sits at inner offset [kl + sh] of the box starting at [k0 - pad - sh]:
    its coordinate is the half's [k0 + kl - pad], and the box covers it. *)
Theorem wgt_shift_coordinate : forall kact k0 kl,kl<wgt_box_k ->
  (Z.of_nat k0-Z.of_nat (wgg_pad kact)-Z.of_nat (wgt_shift kact)+Z.of_nat (kl+wgt_shift kact)=
   Z.of_nat (k0+kl)-Z.of_nat (wgg_pad kact))%Z /\ kl+wgt_shift kact<wgt_box_w.
Proof.
  intros kact k0 kl K;assert (wgt_shift kact<4) by (unfold wgt_shift;apply Nat.mod_upper_bound;lia).
  unfold wgt_box_k,wgt_box_w in *;split;lia.
Qed.
Theorem wgt_stride_aligned : forall pitch,pitch mod 4=0 -> ((4*Z.of_nat pitch) mod 16=0)%Z.
Proof.
  intros pitch P;pose proof (Nat.div_mod pitch 4 ltac:(lia)) as E;rewrite P,Nat.add_0_r in E.
  rewrite E;replace (4*Z.of_nat (4*(pitch/4)))%Z with (Z.of_nat (pitch/4)*16)%Z by lia;apply Z.mod_mul;lia.
Qed.
Theorem wgt_buffer_fits : forall base,wgt_base_validb base=true ->
  (0<=base)%Z /\ (base mod 1024=0)%Z /\ (base+4*Z.of_nat wgt_buffer_words<=2^18)%Z.
Proof.
  intros base V;unfold wgt_base_validb,wgg_base_validb,wgt_buffer_bytes,wgt_buffer_words in V|-*.
  repeat rewrite andb_true_iff in V;destruct V as [[[B0 B1] _] Bw].
  apply Z.leb_le in B0,Bw;apply Z.eqb_eq in B1;split;[lia|split;[exact B1|lia]].
Qed.

(** The B box of either layout. *)
Definition wgt_b_tile_value (gs:gt_shape) (B:nat->Z) rows kact tile n k : Z :=
  if gt_b_transposed (gt_operands gs) then
    wgt_tile_value B kact (gt_columns gs) (gt_b_pitch (gt_operands gs))
      (Z.of_nat k-Z.of_nat (wgg_pad kact)) (Z.of_nat (wg_tile_col (wgg_shape gs rows kact) tile+n))
  else wgt_tile_value B (gt_columns gs) kact (gt_columns gs)
      (Z.of_nat (wg_tile_col (wgg_shape gs rows kact) tile+n)) (Z.of_nat k-Z.of_nat (wgg_pad kact)).
Theorem wgt_b_value : forall gs B rows kact tile n k,
  gt_batch_rows (gt_operands gs)=0 -> k<wgg_depth kact ->
  tf32_rna_word (wgt_b_tile_value gs B rows kact tile n k)=wg_b_word (wgg_shape gs rows kact) (wgg_b gs B kact) tile n k.
Proof.
  intros gs B rows kact tile n k Unbatched K;unfold wgt_b_tile_value.
  destruct (gt_b_transposed (gt_operands gs)) eqn:Bt;[apply wgt_b_value_tn|apply wgt_b_value_nn];assumption.
Qed.
