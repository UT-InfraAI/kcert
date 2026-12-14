(** The lean operand words of the single-pass TF32 GEMM kernel (emit/Tf32MmaGemmPrinter.v, [tm_lean]).

    The machine (spec/machine/Tf32MmaGemm.v) feeds every instruction the declared rounding
    [tf32_rna_word w] of the staged word [w]. The lean printing feeds [w + 0x1000] (32-bit wrap,
    [tm_printed_word]) and does not clear the 13 low bits. On a non-NaN word the two words agree in bits
    [31:13] ([tm_printed_word_keep]), and the guard of a guarded tile refuses every NaN word it stages
    ([tm_guard_a_not_nan], [tm_guard_b_not_nan]), as does the value premise of the guard-free kernel
    ([tm_finite_not_nan]). Under the A100 operand-bits premise ([mma_tf32_operand_bits_conformance],
    spec/target/MmaTf32OperandBits.v) every chain of instructions on the printed words of a tile that stages no
    NaN word is a chain of the machine ([tm_printed_chain_transfer_no_nan]; for a guarded tile
    [tm_printed_chain_transfer], for an in-range caller [tm_printed_chain_transfer_in_range]), so every
    theorem about the machine's outputs holds of the lean kernel's.

    The guard of the lean printing folds each staged word in one of the warps that read it
    ([tm_lean_checker_a], [tm_lean_checker_b]); the block vote is the conjunction over all warps, so
    [tm_lean_guard_coverage] shows that it still decides the guard over every staged word. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics MmaTf32OperandBits.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmOutput.
Import ListNotations.
Open Scope Z_scope.

(** ** The printed word *)
Definition tm_printed_word (w:Z) : Z := (w+tf32_half_unit) mod 2^32.

Lemma tm_keep_mask_ones : Z.land (Z.ones 32) tf32_keep_mask=tf32_keep_mask.
Proof. vm_compute;reflexivity. Qed.
Lemma tm_keep_mod : forall x,0<=x -> Z.land (x mod 2^32) tf32_keep_mask=Z.land x tf32_keep_mask.
Proof.
  intros x X;rewrite <-Z.land_ones by lia.
  rewrite <-Z.land_assoc,tm_keep_mask_ones;reflexivity.
Qed.
(** On a non-NaN word the printed word has the bits [31:13] of the declared rounding. *)
Theorem tm_printed_word_keep : forall w,0<=w<2^32 -> tf32_nan_wordb w=false ->
  mma_tf32_keep_word (tm_printed_word w)=tf32_rna_word w.
Proof.
  intros w W Nan;unfold mma_tf32_keep_word,tm_printed_word,tf32_rna_word;rewrite Nan.
  apply tm_keep_mod;unfold tf32_half_unit;lia.
Qed.
(** A word the guard admits is not a NaN. *)
Lemma tm_small_not_nan : forall w,tc_smallb (tf32_rna_word w)=true -> tf32_nan_wordb w=false.
Proof.
  intros w Small;destruct (tf32_nan_wordb w) eqn:Nan;[|reflexivity].
  unfold tf32_rna_word in Small;rewrite Nan in Small;vm_compute in Small;discriminate.
Qed.
(** The #1116 guard tests [tc_okb], which includes [tc_smallb]. *)
Lemma tm_ok_not_nan : forall w,tc_okb (tf32_rna_word w)=true -> tf32_nan_wordb w=false.
Proof. intros w Ok;apply tm_small_not_nan;unfold tc_okb in Ok;apply andb_prop in Ok;exact (proj1 Ok). Qed.
Lemma tm_zero_not_nan : tf32_nan_wordb 0=false.
Proof. vm_compute;reflexivity. Qed.

(** ** Printed registers and chains *)
Definition tm_printed_a_register s t (A:nat->Z) kact tile m0 st l i :=
  let g:=(l/4)%nat in let tt:=(l mod 4)%nat in
  tm_printed_word (sg_a_raw s t A kact tile (m0+g+8*(i mod 2)) (8*st+tt+4*(i/2))).
Definition tm_printed_b_register s t (B:nat->Z) kact tile n0 st l i :=
  let g:=(l/4)%nat in let tt:=(l mod 4)%nat in
  tm_printed_word (sg_b_raw s t B kact tile (n0+g) (8*st+tt+4*i)).
Definition tm_printed_step_input s t A B kact tile m0 n0 st seed row col :=
  ptx_mma_input (tm_printed_a_register s t A kact tile m0 st) (tm_printed_b_register s t B kact tile n0 st) seed row col.
(** The chained instructions of one scalar output as the lean kernel issues them. *)
Inductive tm_printed_chain (native:mma_tf32_dot->Z->Prop) s t A B kact tile m0 n0 row col : list nat -> Z -> Z -> Prop :=
| TmPrintedDone : forall seed,tm_printed_chain native s t A B kact tile m0 n0 row col [] seed seed
| TmPrintedStep : forall st rest seed middle final,
    native (tm_printed_step_input s t A B kact tile m0 n0 st seed row col) middle ->
    tm_printed_chain native s t A B kact tile m0 n0 row col rest middle final ->
    tm_printed_chain native s t A B kact tile m0 n0 row col (st::rest) seed final.

Theorem tm_printed_step_input_exact : forall s t A B kact tile m0 n0 st seed row col,(row<16)%nat -> (col<8)%nat ->
  tm_printed_step_input s t A B kact tile m0 n0 st seed row col=
  {|mma_tf32_left:=map (fun cc=>tm_printed_word (sg_a_raw s t A kact tile (m0+row) (8*st+cc))) (seq 0 8);
    mma_tf32_right:=map (fun k=>tm_printed_word (sg_b_raw s t B kact tile (n0+col) (8*st+k))) (seq 0 8);
    mma_tf32_accumulator:=seed|}.
Proof.
  intros s t A B kact tile m0 n0 st seed row col Row Col;unfold tm_printed_step_input,ptx_mma_input;f_equal.
  - apply map_ext_in;intros cc Hc;apply in_seq in Hc.
    unfold tm_printed_a_register,ptx_a_lane,ptx_a_register.
    pose proof (Nat.div_mod row 8 ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound row 8 ltac:(lia)).
    pose proof (Nat.div_mod cc 4 ltac:(lia)) as Dc;pose proof (Nat.mod_upper_bound cc 4 ltac:(lia)).
    assert (Hr:(row/8<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Hc4:(cc/4<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite (tc_div_eq ((row mod 8)*4+cc mod 4) 4 (row mod 8) (cc mod 4)) by lia.
    rewrite (tc_mod_eq ((row mod 8)*4+cc mod 4) 4 (row mod 8) (cc mod 4)) by lia.
    rewrite (tc_mod_eq (row/8+2*(cc/4)) 2 (cc/4) (row/8)) by lia.
    rewrite (tc_div_eq (row/8+2*(cc/4)) 2 (cc/4) (row/8)) by lia.
    f_equal;f_equal;lia.
  - apply map_ext_in;intros k Hk;apply in_seq in Hk.
    unfold tm_printed_b_register,ptx_b_lane,ptx_b_register.
    pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
    rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    f_equal;f_equal;lia.
Qed.

Lemma tm_raw_valid : forall w,floating_raw_valid Binary32 w -> 0<=w<2^32.
Proof. intros w V;unfold floating_raw_valid in V;change (floating_capacity Binary32) with (2^32) in V;lia. Qed.

(** ** The transfer for a tile that stages no NaN word *)
Section Transfer.
Variable s:gt_shape.
Variable t:gt_tile.
Variables A B:nat->Z.
Variables kact tile:nat.
Hypothesis AValid:tc_words_valid A.
Hypothesis BValid:tc_words_valid B.
Hypothesis ANoNan:forall rho k,(rho<gt_bm t)%nat -> tf32_nan_wordb (sg_a_raw s t A kact tile rho k)=false.
Hypothesis BNoNan:forall gam k,(gam<gt_bn t)%nat -> tf32_nan_wordb (sg_b_raw s t B kact tile gam k)=false.

Lemma tm_a_raw_range : forall rho k,0<=sg_a_raw s t A kact tile rho k<2^32.
Proof using s t A B kact tile AValid.
  intros rho k;unfold sg_a_raw;destruct (k<?kact)%nat;[apply tm_raw_valid,AValid|lia].
Qed.
Lemma tm_b_raw_range : forall gam k,0<=sg_b_raw s t B kact tile gam k<2^32.
Proof using s t A B kact tile BValid.
  intros gam k;unfold sg_b_raw;destruct (k<?kact)%nat;[apply tm_raw_valid,BValid|lia].
Qed.

(** The cleared printed input of an output of the tile is the machine's input. *)
Theorem tm_printed_step_keep : forall m0 n0 st seed row col,(row<16)%nat -> (col<8)%nat ->
  (m0+row<gt_bm t)%nat -> (n0+col<gt_bn t)%nat ->
  mma_tf32_dot_keep (tm_printed_step_input s t A B kact tile m0 n0 st seed row col)=
  tm_step_input s t A B kact tile m0 n0 st seed row col.
Proof using s t A B kact tile AValid BValid ANoNan BNoNan.
  intros m0 n0 st seed row col Row Col Rm Cn.
  rewrite tm_printed_step_input_exact,tm_step_input_exact by assumption.
  unfold mma_tf32_dot_keep;cbn [mma_tf32_left mma_tf32_right mma_tf32_accumulator].
  unfold tm_left_words,tm_right_words;rewrite !map_map;f_equal;apply map_ext;intros k.
  - apply tm_printed_word_keep;[apply tm_a_raw_range|apply ANoNan;exact Rm].
  - apply tm_printed_word_keep;[apply tm_b_raw_range|apply BNoNan;exact Cn].
Qed.

(** Under the operand-bits premise every printed chain of an output of the tile is a machine chain. *)
Theorem tm_printed_chain_transfer_no_nan : forall native,mma_tf32_operand_bits_conformance native ->
  forall rho gam sts seed final,(rho<gt_bm t)%nat -> (gam<gt_bn t)%nat ->
  tm_printed_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final.
Proof using s t A B kact tile AValid BValid ANoNan BNoNan.
  intros native Bits rho gam sts seed final Rho Gam Chain.
  pose proof (Nat.div_mod rho 16 ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound rho 16 ltac:(lia)).
  pose proof (Nat.div_mod gam 8 ltac:(lia)) as Dg;pose proof (Nat.mod_upper_bound gam 8 ltac:(lia)).
  induction Chain as [seed|st rest seed middle final Step Rest IH];[constructor|].
  econstructor;[|exact IH].
  rewrite <-(tm_printed_step_keep (16*(rho/16)) (8*(gam/8)) st seed (rho mod 16) (gam mod 8)) by lia.
  exact (Bits _ _ Step).
Qed.
End Transfer.

(** ** The guarded kernel: a tile the guard admits stages no NaN word *)
Lemma tm_guard_a_not_nan : forall s t A B kact tile,tm_guardb s t A B kact tile=true ->
  forall rho k,(rho<gt_bm t)%nat -> tf32_nan_wordb (sg_a_raw s t A kact tile rho k)=false.
Proof.
  intros s t A B kact tile Guard rho k Rho;unfold sg_a_raw;destruct (Nat.ltb_spec k kact) as [K|K];[|exact tm_zero_not_nan].
  apply tm_ok_not_nan;unfold tm_guardb in Guard;apply Bool.andb_true_iff in Guard as [Ga _].
  rewrite forallb_forall in Ga;specialize (Ga rho ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Ga;apply Ga,in_seq;lia.
Qed.
Lemma tm_guard_b_not_nan : forall s t A B kact tile,tm_guardb s t A B kact tile=true ->
  forall gam k,(gam<gt_bn t)%nat -> tf32_nan_wordb (sg_b_raw s t B kact tile gam k)=false.
Proof.
  intros s t A B kact tile Guard gam k Gam;unfold sg_b_raw;destruct (Nat.ltb_spec k kact) as [K|K];[|exact tm_zero_not_nan].
  apply tm_ok_not_nan;unfold tm_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Gb].
  rewrite forallb_forall in Gb;specialize (Gb gam ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Gb;apply Gb,in_seq;lia.
Qed.
Theorem tm_printed_chain_transfer : forall s t A B kact tile,tc_words_valid A -> tc_words_valid B ->
  tm_guardb s t A B kact tile=true -> forall native,mma_tf32_operand_bits_conformance native ->
  forall rho gam sts seed final,(rho<gt_bm t)%nat -> (gam<gt_bn t)%nat ->
  tm_printed_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final.
Proof.
  intros s t A B kact tile AV BV Guard;apply tm_printed_chain_transfer_no_nan;
    [exact AV|exact BV|exact (tm_guard_a_not_nan s t A B kact tile Guard)|exact (tm_guard_b_not_nan s t A B kact tile Guard)].
Qed.

(** ** The guard-free kernel: every word of an in-range caller is finite (tf32-input-precondition) *)
Lemma tm_finite_not_nan : forall raw,(Z.land raw tf32_magnitude_mask<?tc_limit)=true -> tf32_nan_wordb raw=false.
Proof.
  intros raw Small;apply Z.ltb_lt in Small;unfold tf32_nan_wordb;apply Z.ltb_ge.
  unfold tc_limit,tf32_infinity_bits in *;lia.
Qed.
Theorem tm_printed_chain_transfer_in_range : forall s t A B kact tile,
  (forall i,tc_smallb (A i)=true) -> (forall i,tc_smallb (B i)=true) -> tc_words_valid A -> tc_words_valid B ->
  forall native,mma_tf32_operand_bits_conformance native ->
  forall rho gam sts seed final,(rho<gt_bm t)%nat -> (gam<gt_bn t)%nat ->
  tm_printed_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8) sts seed final.
Proof.
  intros s t A B kact tile AS BS AV BV;apply tm_printed_chain_transfer_no_nan;[exact AV|exact BV| |].
  - intros rho k _;unfold sg_a_raw;destruct (k<?kact)%nat;[apply tm_finite_not_nan,AS|exact tm_zero_not_nan].
  - intros gam k _;unfold sg_b_raw;destruct (k<?kact)%nat;[apply tm_finite_not_nan,BS|exact tm_zero_not_nan].
Qed.

(** ** Guard coverage of the lean printing
    Warp [w] of a block of [WM x WN] warps ([wq = w / WN], [wr = w mod WN]) reads the A rows
    [64*wq ..+64] and the B columns [WC*wr ..+WC]. It folds its A words when [wr = wq] and its B words
    otherwise. With [2 <= WM <= WN], every A row block and every B column block has a warp that folds it. *)
Definition tm_lean_checks_a (wq wr:nat) : bool := Nat.eqb wr wq.
Theorem tm_lean_checker_a : forall WM WN wq,(WM<=WN)%nat -> (wq<WM)%nat ->
  exists wr,(wr<WN)%nat /\ tm_lean_checks_a wq wr=true.
Proof. intros WM WN wq Le Wq;exists wq;split;[lia|apply Nat.eqb_refl]. Qed.
Theorem tm_lean_checker_b : forall WM WN wr,(2<=WM)%nat -> (wr<WN)%nat ->
  exists wq,(wq<WM)%nat /\ tm_lean_checks_a wq wr=false.
Proof.
  intros WM WN wr Two Wr;exists (if Nat.eqb wr 0 then 1 else 0)%nat;unfold tm_lean_checks_a.
  destruct (Nat.eqb_spec wr 0) as [->|Nz];split;try lia;apply Nat.eqb_neq;lia.
Qed.
(** The block vote over the warps' folds: if every warp's folded words are small, then every word a warp
    reads is small. [read_a wq rho] and [read_b wr gam] name the staged words (row [rho] of the A rows of warp
    row [wq], column [gam] of the B columns of warp column [wr]); [small] is the per-word guard. *)
Theorem tm_lean_guard_coverage : forall (WM WN:nat) (rows_a cols_b:nat) (small_a:nat->nat->bool) (small_b:nat->nat->bool),
  (2<=WM)%nat -> (WM<=WN)%nat ->
  (forall wq wr,(wq<WM)%nat -> (wr<WN)%nat ->
    if tm_lean_checks_a wq wr then forall rho,(rho<rows_a)%nat -> small_a wq rho=true
    else forall gam,(gam<cols_b)%nat -> small_b wr gam=true) ->
  (forall wq rho,(wq<WM)%nat -> (rho<rows_a)%nat -> small_a wq rho=true) /\
  (forall wr gam,(wr<WN)%nat -> (gam<cols_b)%nat -> small_b wr gam=true).
Proof.
  intros WM WN rows_a cols_b small_a small_b Two Le Votes;split.
  - intros wq rho Wq Rho;destruct (tm_lean_checker_a WM WN wq Le Wq) as [wr [Wr Checks]].
    specialize (Votes wq wr Wq Wr);rewrite Checks in Votes;exact (Votes rho Rho).
  - intros wr gam Wr Gam;destruct (tm_lean_checker_b WM WN wr Two Wr) as [wq [Wq Checks]].
    specialize (Votes wq wr Wq Wr);rewrite Checks in Votes;exact (Votes gam Gam).
Qed.
