(** Tile-local addresses of the implicit-GEMM convolution (#1700).

    The operands of [oc_gemm_shape] (spec/machine/OrderedTileConv.v) are
    addressed by a synchronous tiled kernel as follows:
    - an input word is a batch base plus a position part plus a term part
      ([oc_input_index_split]), so a thread computes the position part once;
    - the term part needs three divisions of the term and no remainder
      ([oc_term_offset_linear]);
    - a staged tile lies inside one batch, so its weight rows are consecutive
      ([oc_tile_weight_row]) and its input words share one batch
      ([oc_tile_batch]). *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
Open Scope nat_scope.

Definition oc_position_offset s p :=
  oc_pos_d s p*(oc_height s*oc_width s)+oc_pos_h s p*oc_width s+oc_pos_w s p.
Definition oc_term_offset s k :=
  oc_term_channel s k*oc_plane s+oc_term_kd s k*(oc_height s*oc_width s)+oc_term_kh s k*oc_width s+oc_term_kw s k.

Lemma oc_input_index_split : forall s b p k,
  oc_input_index s b p k=b*(oc_in_channels s*oc_plane s)+oc_position_offset s p+oc_term_offset s k.
Proof. intros;unfold oc_input_index,oc_position_offset,oc_term_offset;ring. Qed.

(** The term part with three divisions of [k]; every factor is a constant of the shape. *)
Lemma oc_term_offset_linear : forall s k,oc_shape_facts s ->
  oc_term_offset s k=
    k+k/oc_kernel_w s*(oc_width s-oc_kernel_w s)+
    k/(oc_kernel_w s*oc_kernel_h s)*(oc_height s*oc_width s-oc_kernel_h s*oc_width s)+
    k/oc_taps s*(oc_plane s-oc_kernel_d s*(oc_height s*oc_width s)).
Proof.
  intros s k Shape.
  destruct (ocs_kd _ Shape) as [Kd0 Kd];destruct (ocs_kh _ Shape) as [Kh0 Kh];destruct (ocs_kw _ Shape) as [Kw0 Kw].
  unfold oc_term_offset,oc_term_channel,oc_term_kd,oc_term_kh,oc_term_kw,oc_taps,oc_plane.
  set (KD:=oc_kernel_d s) in *;set (KH:=oc_kernel_h s) in *;set (KW:=oc_kernel_w s) in *.
  set (D:=oc_depth s) in *;set (H:=oc_height s) in *;set (W:=oc_width s) in *.
  replace (KD*KH*KW) with (KW*(KH*KD)) by ring.
  rewrite (Nat.Div0.mod_mul_r k KW (KH*KD)),(Nat.Div0.mod_mul_r (k/KW) KH KD).
  rewrite <-!Nat.Div0.div_div.
  set (a:=k/KW);set (b:=a/KH);set (c:=b/KD).
  assert (Kw1:k=KW*a+k mod KW) by apply Nat.div_mod_eq.
  assert (Kh1:a=KH*b+a mod KH) by apply Nat.div_mod_eq.
  assert (Kd1:b=KD*c+b mod KD) by apply Nat.div_mod_eq.
  pose proof (Nat.mod_upper_bound k KW ltac:(lia)) as Rw.
  pose proof (Nat.mod_upper_bound a KH ltac:(lia)) as Rh.
  set (kw:=k mod KW) in *;set (kh:=a mod KH) in *;set (kd:=b mod KD) in *.
  (* the remainder of the tap, and its quotients *)
  replace ((kw+KW*(kh+KH*kd)) mod KW) with kw
    by (rewrite Nat.add_comm,Nat.mul_comm,Nat.add_comm,Nat.Div0.mod_add;symmetry;apply Nat.mod_small;exact Rw).
  replace ((kw+KW*(kh+KH*kd))/KW) with (kh+KH*kd)
    by (apply Nat.div_unique with (r:=kw);lia).
  replace ((kh+KH*kd) mod KH) with kh by (apply Nat.mod_unique with (q:=kd);lia).
  replace ((kh+KH*kd)/KH) with kd by (apply Nat.div_unique with (r:=kh);lia).
  assert (EW:W=KW+(W-KW)) by lia;assert (EH:H=KH+(H-KH)) by lia;assert (ED:D=KD+(D-KD)) by lia.
  replace (H*W-KH*W) with ((H-KH)*W) by (rewrite Nat.mul_sub_distr_r;reflexivity).
  replace (D*H*W-KD*(H*W)) with ((D-KD)*(H*W)) by (rewrite Nat.mul_sub_distr_r;f_equal;ring).
  set (dw:=W-KW) in *;set (dh:=H-KH) in *;set (dd:=D-KD) in *.
  apply Nat2Z.inj;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_add.
  apply (f_equal Z.of_nat) in Kw1,Kh1,Kd1,EW,EH,ED.
  rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul in Kw1,Kh1,Kd1,EW,EH,ED.
  assert (Ew:Z.of_nat dw=(Z.of_nat W-Z.of_nat KW)%Z) by lia.
  assert (Eh:Z.of_nat dh=(Z.of_nat H-Z.of_nat KH)%Z) by lia.
  assert (Ed:Z.of_nat dd=(Z.of_nat D-Z.of_nat KD)%Z) by lia.
  assert (Xw:Z.of_nat kw=(Z.of_nat k-Z.of_nat KW*Z.of_nat a)%Z) by lia.
  assert (Xh:Z.of_nat kh=(Z.of_nat a-Z.of_nat KH*Z.of_nat b)%Z) by lia.
  assert (Xd:Z.of_nat kd=(Z.of_nat b-Z.of_nat KD*Z.of_nat c)%Z) by lia.
  rewrite Ew,Eh,Ed,Xw,Xh,Xd;ring.
Qed.

(** The position part with two divisions of [p]. *)
Lemma oc_position_offset_linear : forall s p,oc_shape_facts s ->
  oc_position_offset s p=
    p+p/oc_out_w s*(oc_width s-oc_out_w s)+
    p/(oc_out_w s*oc_out_h s)*(oc_height s*oc_width s-oc_out_h s*oc_width s).
Proof.
  intros s p Shape;destruct (oc_out_positive s Shape) as [_ [H0 W0]].
  assert (LW:oc_out_w s<=oc_width s) by (unfold oc_out_w;destruct (ocs_kw _ Shape);lia).
  assert (LH:oc_out_h s<=oc_height s) by (unfold oc_out_h;destruct (ocs_kh _ Shape);lia).
  unfold oc_position_offset,oc_pos_d,oc_pos_h,oc_pos_w.
  rewrite <-Nat.Div0.div_div.
  set (OW:=oc_out_w s) in *;set (OH:=oc_out_h s) in *;set (H:=oc_height s) in *;set (W:=oc_width s) in *.
  set (a:=p/OW);set (b:=a/OH).
  assert (E1:p=OW*a+p mod OW) by apply Nat.div_mod_eq.
  assert (E2:a=OH*b+a mod OH) by apply Nat.div_mod_eq.
  replace (H*W-OH*W) with ((H-OH)*W) by (rewrite Nat.mul_sub_distr_r;reflexivity).
  set (pw:=p mod OW) in *;set (ph:=a mod OH) in *.
  assert (EW:W=OW+(W-OW)) by lia;assert (EH:H=OH+(H-OH)) by lia.
  set (dw:=W-OW) in *;set (dh:=H-OH) in *.
  apply Nat2Z.inj;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_add.
  apply (f_equal Z.of_nat) in E1,E2,EW,EH.
  rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul in E1,E2,EW,EH.
  assert (Ew:Z.of_nat dw=(Z.of_nat W-Z.of_nat OW)%Z) by lia.
  assert (Eh:Z.of_nat dh=(Z.of_nat H-Z.of_nat OH)%Z) by lia.
  assert (Xw:Z.of_nat pw=(Z.of_nat p-Z.of_nat OW*Z.of_nat a)%Z) by lia.
  assert (Xh:Z.of_nat ph=(Z.of_nat a-Z.of_nat OH*Z.of_nat b)%Z) by lia.
  rewrite Ew,Eh,Xw,Xh;ring.
Qed.

(** Both parts stay inside one batch of the input. *)
Lemma oc_offsets_bound : forall s p k,oc_shape_facts s -> p<oc_out_plane s -> k<oc_terms s ->
  oc_position_offset s p+oc_term_offset s k<oc_in_channels s*oc_plane s.
Proof.
  intros s p k Shape P K;pose proof (oc_input_index_bound s Shape p k P K) as Bound.
  rewrite oc_input_index_split in Bound;exact Bound.
Qed.

(** ** Tiles and batches *)
Section Tile.
Variables (s:oc_shape) (cap:nat) (t:gt_tile).
Hypothesis Channels:0<oc_out_channels s.
Hypothesis Geometry:gt_geometry (oc_gemm_shape s cap) t.

(** The staged origin is a multiple of [BM], and [BM] divides a batch. *)
Lemma oc_tile_origin : forall tile,exists q m,
  gt_row_base (oc_gemm_shape s cap) t tile=q*gt_bm t /\ oc_out_channels s=m*gt_bm t.
Proof.
  intros tile;pose proof (gg_batch _ _ Geometry) as Batch;pose proof (gg_bm0 _ _ Geometry) as Bm0.
  unfold gt_batch_validb in Batch;cbn [oc_gemm_shape gt_operands oc_layout gt_batch_rows gt_batch_shift gt_rows_cap] in Batch.
  destruct (oc_out_channels s) as [|n] eqn:Oc;[lia|rewrite <-Oc in *].
  apply Bool.andb_true_iff in Batch as [Rows Cap];apply Nat.eqb_eq in Rows,Cap.
  pose proof (Nat.div_mod_eq (oc_out_channels s) (gt_bm t)) as Batches;pose proof (Nat.div_mod_eq cap (gt_bm t)) as Tiles.
  rewrite Rows,Nat.add_0_r,Nat.mul_comm in Batches;rewrite Cap,Nat.add_0_r,Nat.mul_comm in Tiles.
  unfold gt_row_base,gt_row0;cbn [oc_gemm_shape gt_operands oc_layout gt_batch_shift gt_rows_cap].
  exists (Nat.min (gt_tile_row (oc_gemm_shape s cap) t tile) (cap/gt_bm t-1)),(oc_out_channels s/gt_bm t);split;[|exact Batches].
  rewrite <-Nat.mul_min_distr_r,Nat.mul_sub_distr_r,Nat.mul_1_l,<-Tiles;reflexivity.
Qed.

Lemma oc_tile_batch : forall tile rho,rho<gt_bm t ->
  (gt_row_base (oc_gemm_shape s cap) t tile+rho)/oc_out_channels s=
  gt_row_base (oc_gemm_shape s cap) t tile/oc_out_channels s.
Proof.
  intros tile rho Rho;destruct (oc_tile_origin tile) as [q [m [Origin Rows]]];rewrite Origin.
  apply gt_batch_div;[lia|exact Channels| |exact Rho].
  rewrite Rows;apply Nat.Div0.mod_mul.
Qed.

Lemma oc_tile_weight_row : forall tile rho,rho<gt_bm t ->
  (gt_row_base (oc_gemm_shape s cap) t tile+rho) mod oc_out_channels s=
  gt_row_base (oc_gemm_shape s cap) t tile mod oc_out_channels s+rho.
Proof.
  intros tile rho Rho;pose proof (oc_tile_batch tile rho Rho) as Same.
  pose proof (Nat.div_mod_eq (gt_row_base (oc_gemm_shape s cap) t tile+rho) (oc_out_channels s)) as Whole.
  pose proof (Nat.div_mod_eq (gt_row_base (oc_gemm_shape s cap) t tile) (oc_out_channels s)) as Base.
  rewrite Same in Whole;lia.
Qed.
End Tile.
