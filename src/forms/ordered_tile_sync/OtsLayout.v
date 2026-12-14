(** * Operand layouts of the synchronous ordered tiled candidate (#1649, #1700, #1750).

    The candidate stages three operand layouts of the machine of
    spec/machine/OrderedTileGemm.v: the row-major GEMM, the batched GEMM
    whose [B] holds one [P x N] matrix per batch of [RB] rows, [SB] words
    apart (#1750), and the implicit-GEMM convolution of
    spec/machine/OrderedTileConv.v. The proofs index operand
    words by the machine's own indices [gt_a_index] and [gt_b_index]; a word of
    the machine's [B] lies at [ots_b_phys] of the caller's view, which is the
    identity for a GEMM and the im2col map for a convolution. *)
From Stdlib Require Import ZArith.ZArith Arith.Arith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvMachine ConvAddress.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized.
Open Scope nat_scope.

(** With these bounds no index computation of the kernel wraps. *)
Record ots_conv_ok (cs : oc_shape) (s : gt_shape) : Prop := {
  oco_shape : s = oc_gemm_shape cs (gt_rows_cap s);
  oco_facts : oc_shape_facts cs;
  oco_rows : (Z.of_nat (oc_out_channels cs) < 2^31)%Z;
  oco_batch : (Z.of_nat (oc_in_channels cs * oc_plane cs) < 2^31)%Z
}.

(** The batches of a batched GEMM's rows. *)
Definition ots_gemm_batches (s : gt_shape) : nat :=
  (gt_rows_cap s + gt_batch_rows (gt_operands s) - 1) / gt_batch_rows (gt_operands s).

(** A GEMM: row-major [A] and [B], or (#1750) row-major [A] over all rows and
    a batched row-major [B] whose batches hold a whole [P x N] matrix each,
    with the batch words below [2^60], or (#1750 S2) row-major [A] and an
    unbatched transposed [B] of [N] rows of [Q >= P] words below [2^60],
    whose tile's column passes divide [BN]. *)
Record ots_gemm_ok (s : gt_shape) (t : gt_tile) : Prop := {
  ogo_a_transposed : gt_a_transposed (gt_operands s) = false;
  ogo_bt : gt_b_transposed (gt_operands s) = true ->
    gt_batch_rows (gt_operands s) = 0 /\ gt_pitch s <= gt_b_pitch (gt_operands s) /\
    (Z.of_nat (gt_b_pitch (gt_operands s)) < 2^30)%Z /\
    (Z.of_nat (gt_columns s * gt_b_pitch (gt_operands s)) < 2^60)%Z /\
    gt_bn t mod ots_bt_cols t = 0;
  ogo_a_batched : gt_a_batched (gt_operands s) = false;
  ogo_shift : gt_batch_shift (gt_operands s) = false;
  ogo_batch : match gt_batch_rows (gt_operands s) with
    | O => True
    | S _ => gt_pitch s * gt_columns s <= gt_batch_stride (gt_operands s) /\
      (Z.of_nat (gt_batch_rows (gt_operands s)) < 2^31)%Z /\
      (Z.of_nat (ots_gemm_batches s * gt_batch_stride (gt_operands s)) < 2^60)%Z end
}.

Definition ots_layout_ok (plan : ots_plan) : Prop :=
  match ots_conv plan with
  | None => ots_gemm_ok (ots_shape plan) (ots_tile plan)
  | Some cs => ots_conv_ok cs (ots_shape plan)
  end.

Lemma ots_gemm_a_index : forall s t r k, ots_gemm_ok s t -> gt_a_index s r k = r * gt_pitch s + k.
Proof. intros s t r k Ok; unfold gt_a_index; rewrite (ogo_a_transposed _ _ Ok), (ogo_a_batched _ _ Ok); reflexivity. Qed.

(** The first word of the [B] batch of row [r]: [0] unless the GEMM is batched. *)
Definition ots_b_off (plan : ots_plan) (r : nat) : nat :=
  match ots_conv plan with
  | None => match gt_batch_rows (gt_operands (ots_shape plan)) with
    | O => 0
    | S _ => r / gt_batch_rows (gt_operands (ots_shape plan)) * gt_batch_stride (gt_operands (ots_shape plan)) end
  | Some _ => 0
  end.

(** The first weight row of a tile. *)
Definition ots_a_base (plan : ots_plan) (tile : nat) : nat :=
  match ots_conv plan with
  | None => gt_row_base (ots_shape plan) (ots_tile plan) tile
  | Some cs => gt_row_base (ots_shape plan) (ots_tile plan) tile mod oc_out_channels cs
  end.

(** The address of term [k] and column [p] for the tile rows starting at [r]. *)
Definition ots_b_addr (plan : ots_plan) (r k p : nat) : nat :=
  match ots_conv plan with
  | None => ots_b_off plan r +
    ots_b_lin (ots_btr plan) (gt_columns (ots_shape plan)) (gt_b_pitch (gt_operands (ots_shape plan))) k p
  | Some cs => oc_input_index cs (r / oc_out_channels cs) p k
  end.

(** The caller's word behind a word of the machine's [B] ([oc_im2col]). *)
Definition ots_b_phys (plan : ots_plan) (i : nat) : nat :=
  match ots_conv plan with
  | None => i
  | Some cs => oc_input_index cs (i / oc_span cs) (i mod oc_out_plane cs) ((i mod oc_span cs) / oc_out_plane cs)
  end.

Definition ots_batches (cs : oc_shape) (s : gt_shape) : nat :=
  (gt_rows_cap s + oc_out_channels cs - 1) / oc_out_channels cs.

(** Operand sizes: the words of [A], of the machine's [B], and of the caller's [B]. *)
Definition ots_a_words (plan : ots_plan) : nat :=
  match ots_conv plan with
  | None => gt_rows_cap (ots_shape plan) * gt_pitch (ots_shape plan)
  | Some cs => oc_out_channels cs * oc_terms cs
  end.
Definition ots_gemm_b_words (s : gt_shape) (kact : nat) : nat :=
  match gt_batch_rows (gt_operands s) with
  | O => if gt_b_transposed (gt_operands s) then gt_columns s * gt_b_pitch (gt_operands s) else kact * gt_columns s
  | S _ => ots_gemm_batches s * gt_batch_stride (gt_operands s) end.
Definition ots_b_words (plan : ots_plan) (kact : nat) : nat :=
  match ots_conv plan with
  | None => ots_gemm_b_words (ots_shape plan) kact
  | Some cs => ots_batches cs (ots_shape plan) * oc_span cs
  end.
Definition ots_b_size (plan : ots_plan) (kact : nat) : nat :=
  match ots_conv plan with
  | None => ots_gemm_b_words (ots_shape plan) kact
  | Some cs => ots_batches cs (ots_shape plan) * (oc_in_channels cs * oc_plane cs)
  end.

(** The reduction count of a GEMM is at most [P]; that of a convolution is the constant of its shape. *)
Definition ots_count_ok (plan : ots_plan) (kact : nat) : Prop :=
  match ots_conv plan with None => (kact <= gt_pitch (ots_shape plan))%nat | Some cs => kact = oc_terms cs end.

(** The caller's [B] words as the machine's operand. *)
Definition ots_b_operand (plan : ots_plan) {T : Type} (B : nat -> T) (i : nat) : T := B (ots_b_phys plan i).
Lemma ots_b_operand_conv : forall plan cs (X : nat -> Z) i, ots_conv plan = Some cs ->
  ots_b_operand plan X i = oc_im2col cs X i.
Proof. intros plan cs X i Conv; unfold ots_b_operand, ots_b_phys, oc_im2col; rewrite Conv; reflexivity. Qed.
Lemma ots_b_operand_gemm : forall plan (T : Type) (B : nat -> T) i, ots_conv plan = None ->
  ots_b_operand plan B i = B i.
Proof. intros plan T B i Conv; unfold ots_b_operand, ots_b_phys; rewrite Conv; reflexivity. Qed.

Section Layout.
Variable plan : ots_plan.
Let s := ots_shape plan.
Let t := ots_tile plan.
Hypothesis Layout : ots_layout_ok plan.

Lemma ots_layout_shift : gt_batch_shift (gt_operands s) = false.
Proof.
  unfold ots_layout_ok in Layout; fold s in Layout.
  destruct (ots_conv plan) as [cs|]; [rewrite (oco_shape _ _ Layout); reflexivity | exact (ogo_shift _ _ Layout)].
Qed.

(** A transposed [B] (#1750 S2) is that of an unbatched GEMM within its bounds. *)
Lemma ots_layout_bt : ots_btr plan = true ->
  ots_conv plan = None /\ gt_b_transposed (gt_operands s) = true /\ gt_batch_rows (gt_operands s) = 0 /\
  gt_pitch s <= gt_b_pitch (gt_operands s) /\ (Z.of_nat (gt_b_pitch (gt_operands s)) < 2^30)%Z /\
  (Z.of_nat (gt_columns s * gt_b_pitch (gt_operands s)) < 2^60)%Z /\ gt_bn t mod ots_bt_cols t = 0.
Proof.
  unfold ots_layout_ok in Layout; unfold ots_btr; fold s t in Layout |- *.
  destruct (ots_conv plan); [discriminate|]; intros Tr.
  destruct (ogo_bt _ _ Layout Tr) as (Rb & Q & Q30 & NQ & Cols); repeat split; assumption.
Qed.

Hypothesis Geometry : gt_geometry s t.

Lemma ots_a_base_le : forall tile, ots_a_base plan tile <= gt_row_base s t tile.
Proof.
  intros tile; unfold ots_a_base; fold s t; destruct (ots_conv plan); [apply Nat.Div0.mod_le | apply le_n].
Qed.

Lemma ots_a_index : forall tile rho k, rho < gt_bm t ->
  gt_a_index s (gt_row_base s t tile + rho) k = (ots_a_base plan tile + rho) * gt_pitch s + k.
Proof.
  intros tile rho k Rho; unfold ots_layout_ok in Layout; unfold ots_a_base; fold s t in Layout |- *.
  destruct (ots_conv plan) as [cs|].
  - pose proof (ocs_oc _ (oco_facts _ _ Layout)) as Channels; pose proof (oco_shape _ _ Layout) as Shape.
    assert (Row : (gt_row_base s t tile + rho) mod oc_out_channels cs = gt_row_base s t tile mod oc_out_channels cs + rho)
      by (rewrite Shape in Geometry |- *; exact (oc_tile_weight_row cs (gt_rows_cap s) t Channels Geometry tile rho Rho)).
    assert (Ops : gt_operands s = oc_layout cs) by (rewrite Shape; reflexivity).
    rewrite <- Row; unfold gt_a_index; rewrite Ops.
    cbn [oc_layout gt_a_transposed gt_a_batched gt_a_batch_stride gt_batch_rows].
    rewrite Nat.mul_0_r; reflexivity.
  - exact (ots_gemm_a_index s t _ k Layout).
Qed.

Lemma ots_a_index_bound : forall tile rho k, rho < gt_bm t -> k < gt_pitch s ->
  gt_a_index s (gt_row_base s t tile + rho) k < ots_a_words plan.
Proof.
  intros tile rho k Rho K; pose proof (gt_row_window s t Geometry tile) as [_ Window].
  rewrite ots_a_index by exact Rho.
  unfold ots_layout_ok in Layout; unfold ots_a_base, ots_a_words; fold s t in Layout |- *.
  destruct (ots_conv plan) as [cs|]; [|apply gt_mixed; lia].
  pose proof (ocs_oc _ (oco_facts _ _ Layout)) as Channels; pose proof (oco_shape _ _ Layout) as Shape.
  assert (Pitch : gt_pitch s = oc_terms cs) by (rewrite Shape; reflexivity).
  rewrite <- Pitch; apply gt_mixed; [|exact K].
  assert (Row : (gt_row_base s t tile + rho) mod oc_out_channels cs = gt_row_base s t tile mod oc_out_channels cs + rho)
    by (rewrite Shape in Geometry |- *; exact (oc_tile_weight_row cs (gt_rows_cap s) t Channels Geometry tile rho Rho)).
  rewrite <- Row; apply Nat.mod_upper_bound; lia.
Qed.

Lemma ots_b_index : forall r k p, k < gt_pitch s -> p < gt_columns s ->
  ots_b_phys plan (gt_b_index s r k p) = ots_b_addr plan r k p.
Proof.
  intros r k p K P; unfold ots_layout_ok in Layout; unfold ots_b_phys, ots_b_addr; fold s in Layout |- *.
  destruct (ots_conv plan) as [cs|] eqn:Conv;
    [|unfold gt_b_index, gt_b_inner, ots_b_off, ots_b_lin, ots_btr; rewrite Conv; fold s;
      destruct (gt_b_transposed (gt_operands s)), (gt_batch_rows (gt_operands s)); lia].
  pose proof (ocs_oc _ (oco_facts _ _ Layout)) as Channels; pose proof (oco_shape _ _ Layout) as Shape.
  rewrite Shape in K, P |- *; cbn [oc_gemm_shape gt_pitch gt_columns] in K, P.
  apply Nat2Z.inj; exact (oc_im2col_index cs Z.of_nat r k p Channels K P).
Qed.

Lemma ots_batch_bound : forall cs r, 0 < oc_out_channels cs -> r < gt_rows_cap s -> r / oc_out_channels cs < ots_batches cs s.
Proof.
  intros cs r Channels R; unfold ots_batches; set (C := oc_out_channels cs) in *.
  pose proof (Nat.div_mod_eq r C) as E; pose proof (Nat.mod_upper_bound r C ltac:(lia)) as B.
  apply Nat.lt_le_trans with (r / C + 1); [lia|]; apply Nat.div_le_lower_bound; [lia|].
  rewrite Nat.mul_add_distr_l, Nat.mul_1_r; lia.
Qed.

Lemma ots_gemm_batch_bound : forall r, 0 < gt_batch_rows (gt_operands s) -> r < gt_rows_cap s ->
  r / gt_batch_rows (gt_operands s) < ots_gemm_batches s.
Proof.
  intros r Rb R; unfold ots_gemm_batches; set (C := gt_batch_rows (gt_operands s)) in *.
  pose proof (Nat.div_mod_eq r C) as E; pose proof (Nat.mod_upper_bound r C ltac:(lia)) as B.
  apply Nat.lt_le_trans with (r / C + 1); [lia|]; apply Nat.div_le_lower_bound; [lia|].
  rewrite Nat.mul_add_distr_l, Nat.mul_1_r; lia.
Qed.

(** The batch base of a staged row and the constants of a batched GEMM stay below [2^60]. *)
Lemma ots_b_off_bound : forall r, r < gt_rows_cap s -> (Z.of_nat (ots_b_off plan r) < 2^60)%Z.
Proof.
  intros r R; unfold ots_layout_ok in Layout; unfold ots_b_off; fold s in Layout |- *.
  destruct (ots_conv plan) as [cs|]; [lia|].
  pose proof (ogo_batch _ _ Layout) as Batch.
  destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb; [lia|].
  destruct Batch as [_ [_ Words]]; rewrite <- Rb in *.
  pose proof (ots_gemm_batch_bound r ltac:(rewrite Rb; lia) R) as Q.
  assert (r / gt_batch_rows (gt_operands s) * gt_batch_stride (gt_operands s) <=
    ots_gemm_batches s * gt_batch_stride (gt_operands s)) by (apply Nat.mul_le_mono_r; lia).
  lia.
Qed.

Lemma ots_gemm_batch_constants : forall rb, ots_conv plan = None -> gt_batch_rows (gt_operands s) = S rb ->
  (Z.of_nat (S rb) < 2^31 /\ Z.of_nat (gt_batch_stride (gt_operands s)) < 2^60)%Z.
Proof.
  intros rb Conv Rb; unfold ots_layout_ok in Layout; rewrite Conv in Layout; fold s in Layout.
  pose proof (ogo_batch _ _ Layout) as Batch; rewrite Rb in Batch; destruct Batch as [_ [Rows Words]].
  split; [exact Rows|].
  assert (0 < ots_gemm_batches s).
  { unfold ots_gemm_batches; rewrite Rb; apply Nat.div_str_pos; pose proof (gg_rows _ _ Geometry); pose proof (gg_bm0 _ _ Geometry); lia. }
  assert (gt_batch_stride (gt_operands s) <= ots_gemm_batches s * gt_batch_stride (gt_operands s)) by nia.
  lia.
Qed.

Lemma ots_b_index_bound : forall kact r k p, ots_count_ok plan kact -> r < gt_rows_cap s -> k < kact -> p < gt_columns s ->
  gt_b_index s r k p < ots_b_words plan kact.
Proof.
  intros kact r k p Count R K P; unfold ots_layout_ok in Layout; unfold ots_count_ok in Count; unfold ots_b_words; fold s in Layout, Count |- *.
  destruct (ots_conv plan) as [cs|];
    [|unfold gt_b_index, gt_b_inner, ots_gemm_b_words;
      pose proof (ogo_batch _ _ Layout) as Batch; pose proof (ogo_bt _ _ Layout) as Bt; fold s in Batch, Bt |- *;
      destruct (gt_b_transposed (gt_operands s)) eqn:Tr;
      [destruct (Bt eq_refl) as (Rb & Q & _); rewrite Rb; apply gt_mixed; lia|];
      destruct (gt_batch_rows (gt_operands s)) as [|rb] eqn:Rb; [apply gt_mixed; assumption|];
      destruct Batch as [Span _]; rewrite <- Rb;
      apply gt_mixed; [apply ots_gemm_batch_bound; [rewrite Rb; lia | exact R] |];
      pose proof (gt_mixed k p (gt_pitch s) (gt_columns s) ltac:(lia) P); lia].
  pose proof (ocs_oc _ (oco_facts _ _ Layout)) as Channels; pose proof (oco_shape _ _ Layout) as Shape.
  pose proof (ots_batch_bound cs r Channels R) as Batch.
  assert (Index : gt_b_index s r k p = r / oc_out_channels cs * oc_span cs + (k * oc_out_plane cs + p)).
  { rewrite Shape; unfold gt_b_index, gt_b_inner; cbn [oc_gemm_shape gt_operands oc_layout gt_batch_rows gt_batch_stride gt_b_transposed gt_columns].
    destruct (oc_out_channels cs); [lia | reflexivity]. }
  rewrite Index; apply gt_mixed; [exact Batch|]; unfold oc_span.
  rewrite Shape in P; cbn [oc_gemm_shape gt_columns] in P; apply gt_mixed; lia.
Qed.

Lemma ots_b_phys_bound : forall kact i, i < ots_b_words plan kact -> ots_b_phys plan i < ots_b_size plan kact.
Proof.
  intros kact i I; unfold ots_layout_ok in Layout; unfold ots_b_words, ots_b_phys, ots_b_size in *; fold s in Layout, I |- *.
  destruct (ots_conv plan) as [cs|]; [|exact I].
  pose proof (oco_facts _ _ Layout) as Facts; pose proof (oc_terms_positive cs Facts) as T0; pose proof (oc_out_plane_positive cs Facts) as O0.
  assert (S0 : 0 < oc_span cs) by (unfold oc_span; apply Nat.mul_pos_pos; assumption).
  rewrite oc_input_index_batch; apply gt_mixed.
  - apply Nat.Div0.div_lt_upper_bound; rewrite Nat.mul_comm; exact I.
  - apply oc_input_index_bound; [exact Facts | apply Nat.mod_upper_bound; lia|].
    apply Nat.Div0.div_lt_upper_bound; rewrite Nat.mul_comm; change (oc_terms cs * oc_out_plane cs) with (oc_span cs).
    apply Nat.mod_upper_bound; lia.
Qed.
End Layout.

(** The constants of the address code are below [2^31]. *)
Lemma ots_conv_sizes : forall cs s, ots_conv_ok cs s ->
  (Z.of_nat (oc_in_channels cs * oc_plane cs) < 2^31 /\
  Z.of_nat (oc_out_w cs) < 2^31 /\ Z.of_nat (oc_width cs - oc_out_w cs) < 2^31 /\
  Z.of_nat (oc_out_w cs * oc_out_h cs) < 2^31 /\
  Z.of_nat (oc_height cs * oc_width cs - oc_out_h cs * oc_width cs) < 2^31 /\
  Z.of_nat (oc_kernel_w cs) < 2^31 /\ Z.of_nat (oc_width cs - oc_kernel_w cs) < 2^31 /\
  Z.of_nat (oc_kernel_w cs * oc_kernel_h cs) < 2^31 /\
  Z.of_nat (oc_height cs * oc_width cs - oc_kernel_h cs * oc_width cs) < 2^31 /\
  Z.of_nat (oc_taps cs) < 2^31 /\ Z.of_nat (oc_plane cs - oc_kernel_d cs * (oc_height cs * oc_width cs)) < 2^31)%Z.
Proof.
  intros cs s Ok; pose proof (oco_facts _ _ Ok) as Facts; pose proof (oco_batch _ _ Ok) as Batch.
  destruct Facts as [_ Ic [D0 D] [H0 H] [W0 W]].
  assert (Plane : oc_plane cs <= oc_in_channels cs * oc_plane cs) by (rewrite <- (Nat.mul_1_l (oc_plane cs)) at 1; apply Nat.mul_le_mono_r; lia).
  assert (Hw : oc_height cs * oc_width cs <= oc_plane cs).
  { unfold oc_plane; rewrite <- Nat.mul_assoc, <- (Nat.mul_1_l (oc_height cs * oc_width cs)) at 1; apply Nat.mul_le_mono_r; lia. }
  assert (Width : oc_width cs <= oc_height cs * oc_width cs) by (rewrite <- (Nat.mul_1_l (oc_width cs)) at 1; apply Nat.mul_le_mono_r; lia).
  assert (Ow : oc_out_w cs <= oc_width cs) by (unfold oc_out_w; lia).
  assert (Oh : oc_out_h cs <= oc_height cs) by (unfold oc_out_h; lia).
  assert (Owh : oc_out_w cs * oc_out_h cs <= oc_height cs * oc_width cs) by (rewrite Nat.mul_comm; apply Nat.mul_le_mono; assumption).
  assert (Kwh : oc_kernel_w cs * oc_kernel_h cs <= oc_height cs * oc_width cs) by (rewrite Nat.mul_comm; apply Nat.mul_le_mono; assumption).
  assert (Taps : oc_taps cs <= oc_plane cs) by (unfold oc_taps, oc_plane; repeat apply Nat.mul_le_mono; assumption).
  repeat split; lia.
Qed.
