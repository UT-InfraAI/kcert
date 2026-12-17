(** * Derived Soundness and Schedule Proofs for Trainium SBUF / PSUM Lifecycle.

    All theorems in this module are derived without axioms or admitted proofs:
    - Exact 2D axis-aligned rectangle disjointness equivalence ([sbuf_rect_disjointb_spec])
    - Lifecycle step and trace invariant preservation ([trn_lifecycle_checkb_sound])
    - Concrete 8-bank PSUM + 2-stage SBUF double-buffered GEMM schedule passing
      lifecycle, bank-rotation anti-stall, and stage-alternation checks
    - 4 negative-control theorems rejecting SBUF overlap, unseeded PSUM
      accumulation, NCv2 Scalar [TensorCopy], NCv2 Tensor bit-exact transpose,
      and GpSimd PSUM access. *)

From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TrnScratchpad TrnTileLifecycle.
Import ListNotations.
Open Scope Z_scope.

(** ** 2D axis-aligned SBUF rectangle disjointness specification *)

Definition sbuf_rect_contains (r : trn_sbuf_rect) (p f : Z) : Prop :=
  sbuf_p_start r <= p < sbuf_p_start r + sbuf_p_len r /\
  sbuf_f_byte_start r <= f < sbuf_f_byte_start r + sbuf_f_byte_len r.

Theorem sbuf_rect_disjointb_sym : forall r1 r2,
  sbuf_rect_disjointb r1 r2 = sbuf_rect_disjointb r2 r1.
Proof.
  intros r1 r2. unfold sbuf_rect_disjointb.
  destruct (sbuf_p_start r1 + sbuf_p_len r1 <=? sbuf_p_start r2),
           (sbuf_p_start r2 + sbuf_p_len r2 <=? sbuf_p_start r1),
           (sbuf_f_byte_start r1 + sbuf_f_byte_len r1 <=? sbuf_f_byte_start r2),
           (sbuf_f_byte_start r2 + sbuf_f_byte_len r2 <=? sbuf_f_byte_start r1);
    reflexivity.
Qed.

Theorem sbuf_rect_disjointb_spec : forall r1 r2,
  0 < sbuf_p_len r1 -> 0 < sbuf_f_byte_len r1 ->
  0 < sbuf_p_len r2 -> 0 < sbuf_f_byte_len r2 ->
  sbuf_rect_disjointb r1 r2 = true <->
  (forall p f, ~ (sbuf_rect_contains r1 p f /\ sbuf_rect_contains r2 p f)).
Proof.
  intros r1 r2 Hp1 Hf1 Hp2 Hf2.
  unfold sbuf_rect_disjointb, sbuf_rect_contains.
  split.
  - intros Hdisj p f [H1 H2].
    repeat rewrite Bool.orb_true_iff in Hdisj.
    repeat rewrite Z.leb_le in Hdisj.
    lia.
  - intros Hno.
    destruct (sbuf_p_start r1 + sbuf_p_len r1 <=? sbuf_p_start r2) eqn:E1; [reflexivity|].
    destruct (sbuf_p_start r2 + sbuf_p_len r2 <=? sbuf_p_start r1) eqn:E2; [reflexivity|].
    destruct (sbuf_f_byte_start r1 + sbuf_f_byte_len r1 <=? sbuf_f_byte_start r2) eqn:E3; [reflexivity|].
    destruct (sbuf_f_byte_start r2 + sbuf_f_byte_len r2 <=? sbuf_f_byte_start r1) eqn:E4; [reflexivity|].
    apply Z.leb_gt in E1, E2, E3, E4.
    exfalso.
    apply (Hno (Z.max (sbuf_p_start r1) (sbuf_p_start r2))
               (Z.max (sbuf_f_byte_start r1) (sbuf_f_byte_start r2))).
    lia.
Qed.

(** ** Lifecycle state invariant and trace soundness *)

Definition trn_lifecycle_inv (sbuf_part_bytes : Z) (st : trn_lifecycle_state) : Prop :=
  Forall (fun entry => match entry with (_, r, _) => trn_sbuf_rect_validb sbuf_part_bytes r = true end)
         (tls_sbuf_live st) /\
  ForallOrdPairs
    (fun e1 e2 =>
      match e1, e2 with
      | (i1, r1, _), (i2, r2, _) => i1 <> i2 /\ sbuf_rect_disjointb r1 r2 = true
      end)
    (tls_sbuf_live st).

Lemma trn_lifecycle_init_inv : forall sbuf_part_bytes,
  trn_lifecycle_inv sbuf_part_bytes trn_lifecycle_init.
Proof.
  intro sbuf_part_bytes. split; constructor.
Qed.

Local Lemma ForallOrdPairs_map_fst_snd : forall (f : nat * trn_sbuf_rect * bool -> nat * trn_sbuf_rect * bool) l,
  (forall i r z, exists z', f (i, r, z) = (i, r, z')) ->
  ForallOrdPairs
    (fun e1 e2 => match e1, e2 with (i1, r1, _), (i2, r2, _) => i1 <> i2 /\ sbuf_rect_disjointb r1 r2 = true end) l ->
  ForallOrdPairs
    (fun e1 e2 => match e1, e2 with (i1, r1, _), (i2, r2, _) => i1 <> i2 /\ sbuf_rect_disjointb r1 r2 = true end) (map f l).
Proof.
  intros f l Hf Hord.
  induction Hord as [| [[i1 r1] z1] rest Hall Hord IH]; cbn; constructor.
  - destruct (Hf i1 r1 z1) as [z1' ->].
    apply Forall_map. eapply Forall_impl; [|exact Hall].
    intros [[i2 r2] z2] Hpair. destruct (Hf i2 r2 z2) as [z2' ->]. exact Hpair.
  - exact IH.
Qed.

Local Lemma ForallOrdPairs_filter : forall A (P : A -> A -> Prop) (p : A -> bool) l,
  ForallOrdPairs P l ->
  ForallOrdPairs P (filter p l).
Proof.
  intros A P p l Hord.
  induction Hord as [| x rest Hall Hord IH]; cbn; [constructor|].
  destruct (p x); [|exact IH].
  constructor; [|exact IH].
  apply Forall_forall. intros y Hy.
  apply filter_In in Hy as [Hin _].
  eapply Forall_forall in Hall; eassumption.
Qed.

Theorem trn_lifecycle_stepb_preserves_inv : forall gen sbuf_part_bytes st op st',
  trn_lifecycle_inv sbuf_part_bytes st ->
  trn_lifecycle_stepb gen sbuf_part_bytes st op = Some st' ->
  trn_lifecycle_inv sbuf_part_bytes st'.
Proof.
  intros gen sbuf_part_bytes st op st' [Hval Hord] Hstep.
  destruct op as [id r zeroed | id | id | b | b | b eng pop]; cbn in Hstep.
  - destruct (trn_sbuf_rect_validb sbuf_part_bytes r) eqn:Hr;
    destruct (sbuf_id_liveb id (tls_sbuf_live st)) eqn:Hid;
    destruct (sbuf_disjoint_allb r (tls_sbuf_live st)) eqn:Hdisj;
    cbn in Hstep; try discriminate.
    injection Hstep as <-. split; cbn.
    + constructor; assumption.
    + constructor; [|exact Hord].
      apply Forall_forall. intros [[i2 r2] z2] Hin. split.
      * intro Heq. subst i2.
        unfold sbuf_id_liveb in Hid.
        assert (Hex : existsb (fun entry => match entry with (i, _, _) => Nat.eqb i id end) (tls_sbuf_live st) = true).
        { apply existsb_exists. exists (id, r2, z2). split; [exact Hin|apply Nat.eqb_refl]. }
        congruence.
      * unfold sbuf_disjoint_allb in Hdisj.
        rewrite forallb_forall in Hdisj.
        exact (Hdisj (i2, r2, z2) Hin).
  - destruct (sbuf_id_liveb id (tls_sbuf_live st)); [|discriminate].
    injection Hstep as <-. split; cbn.
    + unfold sbuf_mark_zeroed. apply Forall_map.
      eapply Forall_impl; [|exact Hval]. intros [[i r] z] H. exact H.
    + unfold sbuf_mark_zeroed. apply ForallOrdPairs_map_fst_snd; [|exact Hord].
      intros i r z. eexists. reflexivity.
  - destruct (sbuf_id_liveb id (tls_sbuf_live st)); [|discriminate].
    injection Hstep as <-. split; cbn.
    + unfold sbuf_remove_id. apply Forall_forall. intros x Hx.
      apply filter_In in Hx as [Hin _].
      eapply Forall_forall in Hval; eassumption.
    + unfold sbuf_remove_id. apply ForallOrdPairs_filter. exact Hord.
  - destruct (trn_psum_bank_validb b); [|discriminate].
    destruct (tls_psum_banks st b); [|discriminate].
    injection Hstep as <-. split; assumption.
  - destruct (trn_psum_bank_validb b); [|discriminate].
    destruct (tls_psum_banks st b); [discriminate|].
    injection Hstep as <-. split; assumption.
  - destruct (trn_psum_bank_validb b && trn_op_reads_psumb pop && trn_port_legalb gen eng pop); [|discriminate].
    destruct (tls_psum_banks st b); [discriminate|].
    injection Hstep as <-. split; assumption.
Qed.

Theorem trn_lifecycle_run_preserves_inv : forall gen sbuf_part_bytes ops st st',
  trn_lifecycle_inv sbuf_part_bytes st ->
  trn_lifecycle_run gen sbuf_part_bytes st ops = Some st' ->
  trn_lifecycle_inv sbuf_part_bytes st'.
Proof.
  intros gen sbuf_part_bytes ops.
  induction ops as [|op ops IH]; intros st st' Hinv Hrun; cbn in Hrun.
  - injection Hrun as <-. exact Hinv.
  - destruct (trn_lifecycle_stepb gen sbuf_part_bytes st op) as [st1|] eqn:Hstep; [|discriminate].
    eapply IH; [eapply trn_lifecycle_stepb_preserves_inv; eassumption | exact Hrun].
Qed.

Lemma trn_psum_all_emptyb_spec : forall banks,
  trn_psum_all_emptyb banks = true ->
  forall b, trn_psum_bank_validb b = true -> banks b = PsumEmpty.
Proof.
  intros banks Hall b Hb.
  unfold trn_psum_bank_validb, trn_psum_banks in Hb.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Hb.
  unfold trn_psum_all_emptyb in Hall.
  rewrite forallb_forall in Hall.
  assert (Hin : In b [0; 1; 2; 3; 4; 5; 6; 7]) by (cbn; lia).
  specialize (Hall b Hin).
  destruct (banks b); [reflexivity | discriminate].
Qed.

Theorem trn_lifecycle_checkb_sound : forall gen sbuf_part_bytes ops,
  trn_lifecycle_checkb gen sbuf_part_bytes trn_lifecycle_init ops = true ->
  exists st',
    trn_lifecycle_run gen sbuf_part_bytes trn_lifecycle_init ops = Some st' /\
    trn_lifecycle_inv sbuf_part_bytes st' /\
    (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).
Proof.
  intros gen sbuf_part_bytes ops Hchk.
  unfold trn_lifecycle_checkb in Hchk.
  destruct (trn_lifecycle_run gen sbuf_part_bytes trn_lifecycle_init ops) as [st'|] eqn:Hrun; [|discriminate].
  exists st'. split; [reflexivity | split].
  - eapply trn_lifecycle_run_preserves_inv; [apply trn_lifecycle_init_inv | exact Hrun].
  - eapply trn_psum_all_emptyb_spec; exact Hchk.
Qed.

(** ** Concrete 8-bank PSUM + 2-stage SBUF double-buffered GEMM schedule *)

Definition trn1_gemm_rect_a0 : trn_sbuf_rect :=
  {| sbuf_p_start := 0; sbuf_p_len := 128; sbuf_f_byte_start := 0; sbuf_f_byte_len := 256 |}.
Definition trn1_gemm_rect_b0 : trn_sbuf_rect :=
  {| sbuf_p_start := 0; sbuf_p_len := 128; sbuf_f_byte_start := 256; sbuf_f_byte_len := 1024 |}.
Definition trn1_gemm_rect_a1 : trn_sbuf_rect :=
  {| sbuf_p_start := 0; sbuf_p_len := 128; sbuf_f_byte_start := 1280; sbuf_f_byte_len := 256 |}.
Definition trn1_gemm_rect_b1 : trn_sbuf_rect :=
  {| sbuf_p_start := 0; sbuf_p_len := 128; sbuf_f_byte_start := 1536; sbuf_f_byte_len := 1024 |}.
Definition trn1_gemm_rect_c : trn_sbuf_rect :=
  {| sbuf_p_start := 0; sbuf_p_len := 128; sbuf_f_byte_start := 2560; sbuf_f_byte_len := 2048 |}.

Definition trn1_gemm_tile_ops (bank : Z) : list trn_lifecycle_op :=
  [ OpPsumOverwrite bank;
    OpPsumAccum bank;
    OpPsumDrain bank TrnVector TrnOpTensorCopy ].

Definition trn1_gemm_double_buf_trace : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat trn1_gemm_rect_a0 true;
    OpSbufAlloc 1%nat trn1_gemm_rect_b0 true;
    OpSbufAlloc 2%nat trn1_gemm_rect_a1 true;
    OpSbufAlloc 3%nat trn1_gemm_rect_b1 true;
    OpSbufAlloc 4%nat trn1_gemm_rect_c false ] ++
  trn1_gemm_tile_ops 0 ++
  trn1_gemm_tile_ops 1 ++
  trn1_gemm_tile_ops 2 ++
  trn1_gemm_tile_ops 3 ++
  trn1_gemm_tile_ops 4 ++
  trn1_gemm_tile_ops 5 ++
  trn1_gemm_tile_ops 6 ++
  trn1_gemm_tile_ops 7 ++
  [ OpSbufFree 4%nat; OpSbufFree 3%nat; OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Definition trn1_gemm_banks : list Z := [0; 1; 2; 3; 4; 5; 6; 7].
Definition trn1_gemm_stages : list Z := [0; 1; 0; 1; 0; 1; 0; 1].

Theorem trn1_gemm_double_buf_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn1_gemm_double_buf_trace = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn1_gemm_bank_rotation_ok :
  trn_bank_rotation_anti_stallb trn1_gemm_banks = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn1_gemm_stage_alternates_ok :
  trn_stage_alternatesb trn1_gemm_stages = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Negative-control theorems *)

(** (a) Overlapping 2D SBUF rectangles are rejected. *)
Theorem neg_sbuf_overlap_rejected :
  let r1 := {| sbuf_p_start := 0; sbuf_p_len := 64; sbuf_f_byte_start := 0; sbuf_f_byte_len := 512 |} in
  let r2 := {| sbuf_p_start := 32; sbuf_p_len := 64; sbuf_f_byte_start := 256; sbuf_f_byte_len := 512 |} in
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [OpSbufAlloc 0%nat r1 true; OpSbufAlloc 1%nat r2 true] = false.
Proof. vm_compute. reflexivity. Qed.

(** (b) Accumulating into an empty PSUM bank is rejected (prevents trn2 UB). *)
Theorem neg_psum_accum_on_empty_rejected :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init [OpPsumAccum 0] = false.
Proof. vm_compute. reflexivity. Qed.

(** (c) Scalar Engine [TrnOpTensorCopy] is rejected on [TrnNCv2] and accepted on [TrnNCv3]. *)
Theorem neg_scalar_tensor_copy_ncv2_rejected_ncv3_accepted :
  trn_port_legalb TrnNCv2 TrnScalar TrnOpTensorCopy = false /\
  trn_port_legalb TrnNCv3 TrnScalar TrnOpTensorCopy = true /\
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [OpPsumOverwrite 0; OpPsumDrain 0 TrnScalar TrnOpTensorCopy] = false /\
  trn_lifecycle_checkb TrnNCv3 196608 trn_lifecycle_init
    [OpPsumOverwrite 0; OpPsumDrain 0 TrnScalar TrnOpTensorCopy] = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** (d) Tensor Engine bit-exact transpose is rejected on [TrnNCv2] (while Vector
    Engine bit-exact transpose is accepted), and GpSimd PSUM access is rejected. *)
Theorem neg_tensor_bitexact_transpose_ncv2_and_gpsimd_psum_rejected :
  trn_port_legalb TrnNCv2 TrnTensor (TrnOpTranspose true) = false /\
  trn_port_legalb TrnNCv2 TrnVector (TrnOpTranspose true) = true /\
  trn_port_legalb TrnNCv2 TrnGpSimd (TrnOpTensorScalar TrnPsum TrnSbuf) = false /\
  trn_port_legalb TrnNCv2 TrnGpSimd (TrnOpTensorTensor TrnPsum TrnSbuf TrnSbuf) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** (e) Leaving a PSUM bank undrained at the end of a trace is rejected. *)
Theorem neg_undrained_psum_rejected :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init [OpPsumOverwrite 0] = false.
Proof. vm_compute. reflexivity. Qed.

(** (f) Draining a PSUM bank with an op that does not read PSUM is rejected. *)
Theorem neg_non_psum_drain_ops_rejected :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [OpPsumOverwrite 0; OpPsumDrain 0 TrnGpSimd (TrnOpTensorScalar TrnSbuf TrnSbuf)] = false /\
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [OpPsumOverwrite 0; OpPsumDrain 0 TrnDma TrnOpDmaLoad] = false.
Proof. vm_compute. split; reflexivity. Qed.
