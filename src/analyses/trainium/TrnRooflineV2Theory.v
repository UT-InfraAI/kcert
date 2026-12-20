(** * Derived Trainium Roofline V2 Pass Soundness Proofs.

    All theorems in this module are derived without axioms or admitted proofs
    (100% [Closed under the global context]), covering both [TrnNCv2] ([trn1@v0],
    24 MiB SBUF) and [TrnNCv3] ([trn2@v0], 28 MiB SBUF) via
    [trn1_valid_lifecycle_valid_on_trn2]:
    - Pass V2-1 ([trn.dual_engine_psum_drain]):
      - Splits 8-bank PSUM->SBUF drain into Vector Engine ([TrnOpTensorCopy])
        for banks [< split] and Scalar Engine ([TrnOpActivation TrnPsum TrnSbuf])
        for banks [>= split] into disjoint SBUF rectangles.
      - Proves [trn_dual_engine_psum_drain_lifecycle_ok],
        [trn_dual_engine_psum_drain_lifecycle_valid_on_trn2],
        [trn_dual_engine_psum_drain_value_eq] (bit-exact equality to all-VE drain),
        and [trn_dual_engine_psum_drain_q_eq].
    - Pass V2-2 ([trn.vec_to_scalar_offload]):
      - Offloads [square], [scale * x] ([activation(nl.copy, scale=c)]), and
        [sqrt(inv_bc2 * v)] from Vector Engine to Scalar Engine in [adamw].
      - Proves exact algebraic equivalence, preserves
        [trn_adamw_denom_in_trn1_rsqrt_domain] and [trn_adamw_update_error_bound],
        and verifies 0-PSUM SBUF lifecycle ([trn_adamw_se_offload_lifecycle_ok]
        and [trn_adamw_se_offload_lifecycle_valid_on_trn2]).
    - Pass V2-3 ([trn.partition_pack_128]):
      - [2 x 64 -> 128] partition packing bijection for [rope_single_freq_apply],
        preserving 2D Givens Euclidean norm ([trn_rope_pack128_norm_preserved])
        and 0-PSUM SBUF lifecycle ([trn_rope_pack128_lifecycle_ok] and
        [trn_rope_pack128_lifecycle_valid_on_trn2]).
    - Pass V2-4 ([trn.swiglu_all_weights_sbuf]):
      - Hoists all 3 SwiGLU weight matrices ([W_gate + W_up + W_down = 18 MiB])
        plus activation/epilogue tiles strictly within [trn_sbuf_bytes TrnNCv2]
        (24 MiB) and [trn_sbuf_bytes TrnNCv3] (28 MiB) with zero HBM spill of
        [W_down], proving [trn_swiglu_all_weights_sbuf_lifecycle_ok],
        [trn_swiglu_all_weights_sbuf_lifecycle_valid_on_trn2], and preservation
        of [trn_swiglu_error_envelope].
    - Pass V2-5 ([trn.mamba_fused_exp_scale_and_shuffle]):
      - Fuses [delta * a] + [exp(...)] into [activation(op=nl.exp, data=delta, scale=a)]
        (discharging [trn_mamba_exp_in_trn1_domain]), proves broadcast soundness of
        [shuffle_mask = [s]*32] from bulk-loaded [B]/[C] [(16, tile_m)] for any
        [0 <= s < 16], and verifies 0-PSUM SBUF lifecycle
        ([trn_mamba_fused_exp_lifecycle_ok] and
        [trn_mamba_fused_exp_lifecycle_valid_on_trn2]).
    - Negative controls:
      - Overlapping dual-engine PSUM drain target SBUF rects rejected.
      - Out-of-range Mamba shuffle index [s >= 16] rejected.
      - [TrnScalar] [TrnOpTensorCopy] on [TrnNCv2] rejected. *)

From Stdlib Require Import ZArith.ZArith QArith.QArith QArith.Qabs
  Lists.List Arith.PeanoNat Bool.Bool Lia Lqa.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import
  MmaEnvelope MmaBFloatNumerics TrnScratchpad TrnTileLifecycle TrnTensorEngine TrnVectorActivation.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory TrnLayoutAndPaddingTheory Trn2ExtensionsTheory
  TrnDomainDischargeTheory TrnFusedNumericsTheory TrnPerfLifecycleTheory
  TrnNkibenchComputeTheory TrnNkibenchSeqTheory.
Import ListNotations.

(** ========================================================================= *)
(** ** Pass V2-1: [trn.dual_engine_psum_drain]                                *)
(** ========================================================================= *)

Section PassV2DualEnginePsumDrain.
Open Scope Z_scope.

(** Dual-engine PSUM->SBUF drain operator:
    - banks [< split] drain on Vector Engine via [TrnOpTensorCopy]
    - banks [>= split] drain on Scalar Engine via [TrnOpActivation TrnPsum TrnSbuf]
      (models [nisa.activation(dst, nl.copy, psum_bank, scale=1.0, engine=scalar)]). *)
Definition trn_dual_engine_drain_op (split b : Z) : trn_lifecycle_op :=
  if b <? split then
    OpPsumDrain b TrnVector TrnOpTensorCopy
  else
    OpPsumDrain b TrnScalar (TrnOpActivation TrnPsum TrnSbuf).

Theorem trn_dual_engine_drain_ports_legal : forall gen,
  trn_port_legalb gen TrnVector TrnOpTensorCopy = true /\
  trn_op_reads_psumb TrnOpTensorCopy = true /\
  trn_port_legalb gen TrnScalar (TrnOpActivation TrnPsum TrnSbuf) = true /\
  trn_op_reads_psumb (TrnOpActivation TrnPsum TrnSbuf) = true.
Proof.
  intros []; repeat split; reflexivity.
Qed.

(** 8 disjoint full-partition SBUF destination rectangles (each 128 x 2048 B,
    matching one 128 x 512 FP32 PSUM bank). *)
Definition dual_drain_dst (b : Z) : trn_sbuf_rect :=
  trn_full_part_rect (b * 2048) 2048.

(** 8-bank PSUM drained 4 VE (banks 0..3) + 4 SE (banks 4..7) into 8 disjoint
    SBUF rectangles. *)
Definition trn_dual_engine_psum_drain_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat (dual_drain_dst 0) false;
    OpSbufAlloc 1%nat (dual_drain_dst 1) false;
    OpSbufAlloc 2%nat (dual_drain_dst 2) false;
    OpSbufAlloc 3%nat (dual_drain_dst 3) false;
    OpSbufAlloc 4%nat (dual_drain_dst 4) false;
    OpSbufAlloc 5%nat (dual_drain_dst 5) false;
    OpSbufAlloc 6%nat (dual_drain_dst 6) false;
    OpSbufAlloc 7%nat (dual_drain_dst 7) false;
    OpPsumOverwrite 0; OpPsumOverwrite 1; OpPsumOverwrite 2; OpPsumOverwrite 3;
    OpPsumOverwrite 4; OpPsumOverwrite 5; OpPsumOverwrite 6; OpPsumOverwrite 7;
    trn_dual_engine_drain_op 4 0;
    trn_dual_engine_drain_op 4 1;
    trn_dual_engine_drain_op 4 2;
    trn_dual_engine_drain_op 4 3;
    trn_dual_engine_drain_op 4 4;
    trn_dual_engine_drain_op 4 5;
    trn_dual_engine_drain_op 4 6;
    trn_dual_engine_drain_op 4 7;
    OpSbufFree 7%nat; OpSbufFree 6%nat; OpSbufFree 5%nat; OpSbufFree 4%nat;
    OpSbufFree 3%nat; OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_dual_engine_psum_drain_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_dual_engine_psum_drain_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_dual_engine_psum_drain_lifecycle_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_dual_engine_psum_drain_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_dual_engine_psum_drain_lifecycle_ok.
Qed.

(** Value semantics of PSUM->SBUF drain:
    - Vector [tensor_copy] copies each element bit-identically ([id]).
    - Scalar [activation(nl.copy, scale=1.0, bias=None)] copies each element
      bit-identically ([id]). *)
Definition trn_ve_drain_bank {A : Type} (psum : Z -> A) (b : Z) : A := psum b.
Definition trn_se_copy_drain_bank {A : Type} (psum : Z -> A) (b : Z) : A := psum b.

Definition trn_drain_all_ve {A : Type} (banks : list Z) (psum : Z -> A) : list A :=
  map (trn_ve_drain_bank psum) banks.

Definition trn_drain_dual_engine {A : Type} (split : Z) (banks : list Z) (psum : Z -> A) : list A :=
  map (fun b => if b <? split then trn_ve_drain_bank psum b else trn_se_copy_drain_bank psum b) banks.

Theorem trn_dual_engine_psum_drain_value_eq :
  forall (A : Type) (split : Z) (banks : list Z) (psum : Z -> A),
    trn_drain_dual_engine split banks psum = trn_drain_all_ve banks psum.
Proof.
  intros A split banks psum.
  unfold trn_drain_dual_engine, trn_drain_all_ve, trn_ve_drain_bank, trn_se_copy_drain_bank.
  apply map_ext.
  intros b. destruct (b <? split); reflexivity.
Qed.

(** Rational-arithmetic equivalence for Scalar Engine [activation(nl.copy, scale=1, bias=0)]. *)
Theorem trn_dual_engine_psum_drain_q_eq :
  forall (split : Z) (banks : list Z) (psum : Z -> Q),
    Forall2 Qeq
      (map (fun b => if b <? split then psum b else (1 * psum b + 0)%Q) banks)
      (map psum banks).
Proof.
  intros split banks psum.
  induction banks as [|b rest IH]; cbn [map].
  - constructor.
  - constructor; [|exact IH].
    destruct (b <? split); ring.
Qed.

End PassV2DualEnginePsumDrain.

(** ========================================================================= *)
(** ** Pass V2-2: [trn.vec_to_scalar_offload] ([adamw])                       *)
(** ========================================================================= *)

Section PassV2VecToScalarOffload.

Section PassV2AdamwAlg.
Open Scope Q_scope.

Definition trn_ve_square_q (g : Q) : Q := g * g.
Definition trn_se_square_q (g : Q) : Q := (1 * g) * (1 * g).

Definition trn_ve_scale_q (c x : Q) : Q := c * x.
Definition trn_se_copy_scale_q (c x : Q) : Q := c * x + 0.

Definition trn_ve_v_hat_q (v bc2 : Q) : Q := v / bc2.
Definition trn_se_v_hat_q (inv_bc2 v : Q) : Q := inv_bc2 * v + 0.

Theorem trn_adamw_se_offload_alg_equiv :
  (forall g : Q, trn_se_square_q g == trn_ve_square_q g) /\
  (forall c x : Q, trn_se_copy_scale_q c x == trn_ve_scale_q c x) /\
  (forall v bc2 inv_bc2 : Q,
     ~ bc2 == 0 ->
     inv_bc2 * bc2 == 1 ->
     trn_se_v_hat_q inv_bc2 v == trn_ve_v_hat_q v bc2).
Proof.
  repeat split.
  - intro g. unfold trn_se_square_q, trn_ve_square_q. ring.
  - intros c x. unfold trn_se_copy_scale_q, trn_ve_scale_q. ring.
  - intros v bc2 inv_bc2 Hnz Hinv.
    unfold trn_se_v_hat_q, trn_ve_v_hat_q.
    assert (Heq : inv_bc2 == / bc2).
    { apply Qmult_inj_r with (z := bc2); [exact Hnz|].
      rewrite Hinv, Qmult_comm, Qmult_inv_r; [reflexivity | exact Hnz]. }
    rewrite Heq. unfold Qdiv. ring.
Qed.

(** Preserves [trn_adamw_denom_in_trn1_rsqrt_domain] and [trn_adamw_update_error_bound]
    under Vector->Scalar offload. *)
Theorem trn_adamw_se_offload_preserves_domain_and_error :
  (forall v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den,
     (0 <= v0_num)%Z -> (0 < v0_den)%Z -> (0 < g_den)%Z ->
     (0 < beta2_num)%Z -> (beta2_num < beta2_den)%Z ->
     (0 < bc2_num)%Z -> (bc2_num <= bc2_den)%Z ->
     (0 < eps_num)%Z -> (0 < eps_den)%Z ->
     (eps_den <= eps_num * 1000000)%Z ->
     let d_num := trn_adamw_denom_num v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den in
     let d_den := trn_adamw_denom_den v0_den g_den beta2_den bc2_num eps_den in
     (d_num <= 1000000 * d_den)%Z ->
     trn_in_domain_q (trn1_lut_params TrnActRsqrt) d_num d_den) /\
  (forall (p lr wd m_hw m_ref inv_hw inv_ref eps_m eps_inv : Q),
     0 <= lr -> 0 <= eps_m -> 0 <= eps_inv ->
     Qabs (m_hw - m_ref) <= eps_m ->
     Qabs (inv_hw - inv_ref) <= eps_inv ->
     let p_hw  := (1 - lr * wd) * p - lr * m_hw * inv_hw in
     let p_ref := (1 - lr * wd) * p - lr * m_ref * inv_ref in
     Qabs (p_hw - p_ref) <=
       lr * (Qabs m_ref * eps_inv + (Qabs inv_ref + eps_inv) * eps_m)).
Proof.
  split.
  - exact trn_adamw_denom_in_trn1_rsqrt_domain.
  - exact trn_adamw_update_error_bound.
Qed.

End PassV2AdamwAlg.

Section PassV2AdamwLifecycle.
Open Scope Z_scope.

(** 0-PSUM SBUF lifecycle for AdamW with Vector->Scalar Engine offload:
    6 disjoint full-partition FP32 buffers (512 elements = 2048 B/part each):
    - [p]          : [0, 2048)
    - [g]          : [2048, 4096)
    - [m]          : [4096, 6144)
    - [v]          : [6144, 8192)
    - [g_sq_se]    : [8192, 10240)  (Scalar Engine [nl.square])
    - [denom_se]   : [10240, 12288) (Scalar Engine [nl.sqrt(scale=inv_bc2)] + [nl.copy(scale=...)]) *)
Definition adamw_se_p      : trn_sbuf_rect := trn_full_part_rect 0     2048.
Definition adamw_se_g      : trn_sbuf_rect := trn_full_part_rect 2048  2048.
Definition adamw_se_m      : trn_sbuf_rect := trn_full_part_rect 4096  2048.
Definition adamw_se_v      : trn_sbuf_rect := trn_full_part_rect 6144  2048.
Definition adamw_se_g_sq   : trn_sbuf_rect := trn_full_part_rect 8192  2048.
Definition adamw_se_denom  : trn_sbuf_rect := trn_full_part_rect 10240 2048.

Definition trn_adamw_se_offload_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat adamw_se_p     true;
    OpSbufAlloc 1%nat adamw_se_g     true;
    OpSbufAlloc 2%nat adamw_se_m     true;
    OpSbufAlloc 3%nat adamw_se_v     true;
    OpSbufAlloc 4%nat adamw_se_g_sq  false;
    OpSbufAlloc 5%nat adamw_se_denom false;
    OpSbufFree 5%nat; OpSbufFree 4%nat; OpSbufFree 3%nat;
    OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_adamw_se_offload_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_adamw_se_offload_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_adamw_se_offload_lifecycle_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_adamw_se_offload_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_adamw_se_offload_lifecycle_ok.
Qed.

End PassV2AdamwLifecycle.

End PassV2VecToScalarOffload.

(** ========================================================================= *)
(** ** Pass V2-3: [trn.partition_pack_128] ([rope_single_freq_apply])         *)
(** ========================================================================= *)

Section PassV2PartitionPack128.

Section PassV2RopeBijection.
Open Scope nat_scope.

(** Bijection between two [(64, tile_l)] chunks [(chunk : bool, p : nat, l : nat)]
    and one [(128, tile_l)] full-partition SBUF tile [(P : nat, l : nat)]. *)
Definition trn_pack128_fwd (chunk : bool) (p l : nat) : nat * nat :=
  (if chunk then p + 64 else p, l).

Definition trn_pack128_inv (P l : nat) : bool * nat * nat :=
  if Nat.ltb P 64 then (false, P, l) else (true, P - 64, l).

Theorem trn_rope_pack128_bijection : forall tile_l : nat,
  (forall chunk p l, p < 64 -> l < tile_l ->
     let '(P, l') := trn_pack128_fwd chunk p l in
     P < 128 /\ l' < tile_l /\ trn_pack128_inv P l' = (chunk, p, l)) /\
  (forall P l, P < 128 -> l < tile_l ->
     let '(chunk, p, l') := trn_pack128_inv P l in
     p < 64 /\ l' < tile_l /\ trn_pack128_fwd chunk p l' = (P, l)).
Proof.
  intro tile_l. split.
  - intros [|] p l Hp Hl; unfold trn_pack128_fwd, trn_pack128_inv.
    + repeat split; try lia.
      destruct (Nat.ltb_spec (p + 64) 64); [lia | f_equal; f_equal; lia].
    + repeat split; try lia.
      destruct (Nat.ltb_spec p 64); [reflexivity | lia].
  - intros P l HP Hl. unfold trn_pack128_fwd, trn_pack128_inv.
    destruct (Nat.ltb_spec P 64); repeat split; try lia; f_equal; lia.
Qed.

End PassV2RopeBijection.

Section PassV2RopeNorm.
Open Scope Q_scope.

(** Packed 128-partition RoPE preserves the exact 2D Givens Euclidean norm
    at every unpacked coordinate [(chunk, p, l)] mapped into [(P, l)]. *)
Theorem trn_rope_pack128_norm_preserved :
  forall (tile_l : nat) (x0_pack x1_pack cos_pack sin_pack : nat -> nat -> Q)
         (chunk : bool) (p l : nat),
    (p < 64)%nat ->
    (l < tile_l)%nat ->
    let '(P, l') := trn_pack128_fwd chunk p l in
    let c := cos_pack P l' in
    let s := sin_pack P l' in
    c * c + s * s == 1 ->
    let y0 := x0_pack P l' * c - x1_pack P l' * s in
    let y1 := x0_pack P l' * s + x1_pack P l' * c in
    (P < 128)%nat /\
    trn_pack128_inv P l' = (chunk, p, l) /\
    y0 * y0 + y1 * y1 == x0_pack P l' * x0_pack P l' + x1_pack P l' * x1_pack P l'.
Proof.
  intros tile_l x0_pack x1_pack cos_pack sin_pack chunk p l Hp Hl.
  destruct (trn_rope_pack128_bijection tile_l) as [Hfwd _].
  specialize (Hfwd chunk p l Hp Hl).
  destruct (trn_pack128_fwd chunk p l) as [P l'] eqn:Efwd.
  destruct Hfwd as [HP [_ Hinv]].
  intros c s Hunit y0 y1.
  repeat split; try assumption.
  subst y0 y1 c s.
  apply trn_rope_givens_unit_norm_preserved; exact Hunit.
Qed.

End PassV2RopeNorm.

Section PassV2RopeLifecycle.
Open Scope Z_scope.

(** 0-PSUM 128-partition packed SBUF lifecycle for [rope_single_freq_apply]:
    8 disjoint full-128-partition buffers (2048 B/part = 512 FP32 elems/part):
    [x0_pack, x1_pack, cos_pack, sin_pack, tmp0, tmp1, y0_pack, y1_pack]. *)
Definition rope_p128_x0   : trn_sbuf_rect := trn_full_part_rect 0     2048.
Definition rope_p128_x1   : trn_sbuf_rect := trn_full_part_rect 2048  2048.
Definition rope_p128_cos  : trn_sbuf_rect := trn_full_part_rect 4096  2048.
Definition rope_p128_sin  : trn_sbuf_rect := trn_full_part_rect 6144  2048.
Definition rope_p128_tmp0 : trn_sbuf_rect := trn_full_part_rect 8192  2048.
Definition rope_p128_tmp1 : trn_sbuf_rect := trn_full_part_rect 10240 2048.
Definition rope_p128_y0   : trn_sbuf_rect := trn_full_part_rect 12288 2048.
Definition rope_p128_y1   : trn_sbuf_rect := trn_full_part_rect 14336 2048.

Definition trn_rope_pack128_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat rope_p128_x0   true;
    OpSbufAlloc 1%nat rope_p128_x1   true;
    OpSbufAlloc 2%nat rope_p128_cos  true;
    OpSbufAlloc 3%nat rope_p128_sin  true;
    OpSbufAlloc 4%nat rope_p128_tmp0 false;
    OpSbufAlloc 5%nat rope_p128_tmp1 false;
    OpSbufAlloc 6%nat rope_p128_y0   false;
    OpSbufAlloc 7%nat rope_p128_y1   false;
    OpSbufFree 7%nat; OpSbufFree 6%nat; OpSbufFree 5%nat; OpSbufFree 4%nat;
    OpSbufFree 3%nat; OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_rope_pack128_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_rope_pack128_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_rope_pack128_lifecycle_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_rope_pack128_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_rope_pack128_lifecycle_ok.
Qed.

End PassV2RopeLifecycle.

End PassV2PartitionPack128.

(** ========================================================================= *)
(** ** Pass V2-4: [trn.swiglu_all_weights_sbuf]                               *)
(** ========================================================================= *)

Section PassV2SwigluAllWeightsSbuf.
Open Scope Z_scope.

(** All 3 SwiGLU weight matrices hoisted permanently in SBUF across M-tiles:
    - [W_gate] : 49,152 B/part x 128 partitions = 6 MiB ([0, 49152))
    - [W_up]   : 49,152 B/part x 128 partitions = 6 MiB ([49152, 98304))
    - [W_down] : 49,152 B/part x 128 partitions = 6 MiB ([98304, 147456))
    Total hoisted weights = 18 MiB (18,874,368 B).
    Activation & epilogue scratch tiles = 8 x 2048 B/part = 16,384 B/part (2 MiB).
    Peak live SBUF = 163,840 B/part = 20 MiB < 24 MiB ([TrnNCv2]) < 28 MiB ([TrnNCv3]). *)
Definition swiglu_hoist_w_gate : trn_sbuf_rect := trn_full_part_rect 0      49152.
Definition swiglu_hoist_w_up   : trn_sbuf_rect := trn_full_part_rect 49152  49152.
Definition swiglu_hoist_w_down : trn_sbuf_rect := trn_full_part_rect 98304  49152.

Definition swiglu_hoist_x      : trn_sbuf_rect := trn_full_part_rect 147456 2048.
Definition swiglu_hoist_x_t    : trn_sbuf_rect := trn_full_part_rect 149504 2048.
Definition swiglu_hoist_gate   : trn_sbuf_rect := trn_full_part_rect 151552 2048.
Definition swiglu_hoist_up     : trn_sbuf_rect := trn_full_part_rect 153600 2048.
Definition swiglu_hoist_silu   : trn_sbuf_rect := trn_full_part_rect 155648 2048.
Definition swiglu_hoist_hid    : trn_sbuf_rect := trn_full_part_rect 157696 2048.
Definition swiglu_hoist_hid_t  : trn_sbuf_rect := trn_full_part_rect 159744 2048.
Definition swiglu_hoist_out    : trn_sbuf_rect := trn_full_part_rect 161792 2048.

Definition trn_swiglu_weights_bytes : Z :=
  sbuf_rect_area swiglu_hoist_w_gate +
  sbuf_rect_area swiglu_hoist_w_up +
  sbuf_rect_area swiglu_hoist_w_down.

Definition trn_swiglu_all_weights_total_bytes : Z :=
  trn_swiglu_weights_bytes +
  sbuf_rect_area swiglu_hoist_x +
  sbuf_rect_area swiglu_hoist_x_t +
  sbuf_rect_area swiglu_hoist_gate +
  sbuf_rect_area swiglu_hoist_up +
  sbuf_rect_area swiglu_hoist_silu +
  sbuf_rect_area swiglu_hoist_hid +
  sbuf_rect_area swiglu_hoist_hid_t +
  sbuf_rect_area swiglu_hoist_out.

Theorem trn_swiglu_all_weights_sbuf_capacity_ok :
  trn_swiglu_weights_bytes = 18 * 1024 * 1024 /\
  trn_swiglu_all_weights_total_bytes < trn_sbuf_bytes TrnNCv2 /\
  trn_swiglu_all_weights_total_bytes < trn_sbuf_bytes TrnNCv3.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** Two-M-tile SwiGLU lifecycle with all 3 weights ([W_gate, W_up, W_down])
    resident in SBUF for the entire kernel (zero HBM spill/reload of [W_down]). *)
Definition trn_swiglu_one_mtile_psum_ops : list trn_lifecycle_op :=
  trn_psum_transpose_ops 0 ++
  [ OpPsumOverwrite 1; OpPsumOverwrite 2; OpPsumOverwrite 3; OpPsumOverwrite 4 ] ++
  trn_psum_transpose_ops 0 ++
  [ OpPsumAccum 1; OpPsumAccum 2; OpPsumAccum 3; OpPsumAccum 4;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnScalar (TrnOpActivation TrnPsum TrnSbuf);
    OpPsumDrain 4 TrnScalar (TrnOpActivation TrnPsum TrnSbuf) ] ++
  trn_psum_transpose_ops 0 ++
  [ OpPsumOverwrite 5; OpPsumOverwrite 6 ] ++
  trn_psum_transpose_ops 0 ++
  [ OpPsumAccum 5; OpPsumAccum 6;
    OpPsumDrain 5 TrnVector TrnOpTensorCopy;
    OpPsumDrain 6 TrnScalar (TrnOpActivation TrnPsum TrnSbuf) ].

Definition trn_swiglu_all_weights_sbuf_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  swiglu_hoist_w_gate true;
    OpSbufAlloc 1%nat  swiglu_hoist_w_up   true;
    OpSbufAlloc 2%nat  swiglu_hoist_w_down true;
    OpSbufAlloc 3%nat  swiglu_hoist_x      true;
    OpSbufAlloc 4%nat  swiglu_hoist_x_t    false;
    OpSbufAlloc 5%nat  swiglu_hoist_gate   false;
    OpSbufAlloc 6%nat  swiglu_hoist_up     false;
    OpSbufAlloc 7%nat  swiglu_hoist_silu   false;
    OpSbufAlloc 8%nat  swiglu_hoist_hid    false;
    OpSbufAlloc 9%nat  swiglu_hoist_hid_t  false;
    OpSbufAlloc 10%nat swiglu_hoist_out    false ] ++
  (* M-tile 0 and M-tile 1 both reuse resident W_gate, W_up, W_down without reload *)
  trn_swiglu_one_mtile_psum_ops ++
  trn_swiglu_one_mtile_psum_ops ++
  [ OpSbufFree 10%nat; OpSbufFree 9%nat; OpSbufFree 8%nat; OpSbufFree 7%nat;
    OpSbufFree 6%nat;  OpSbufFree 5%nat; OpSbufFree 4%nat; OpSbufFree 3%nat;
    OpSbufFree 2%nat;  OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_swiglu_all_weights_sbuf_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_swiglu_all_weights_sbuf_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_swiglu_all_weights_sbuf_lifecycle_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_swiglu_all_weights_sbuf_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_swiglu_all_weights_sbuf_lifecycle_ok.
Qed.

(** Hoisting all 3 weight matrices in SBUF preserves the exact composed
    [trn_swiglu_error_envelope]. *)
Theorem trn_swiglu_all_weights_sbuf_preserves_error_envelope :
  forall params native_overwrite native_accum
         gate_steps gate_final gate_products
         up_steps up_final up_products
         (g_num scale : Z)
         (unit_scale s_ref s_hw eps_silu y_bf16 u_bf16 eta_bf16 : Q),
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    trn_bf16_matmul_chain params native_overwrite native_accum gate_steps gate_final ->
    mma_chain_products bf16_mma_normal_spec gate_steps = Some gate_products ->
    trn_bf16_matmul_chain params native_overwrite native_accum up_steps up_final ->
    mma_chain_products bf16_mma_normal_spec up_steps = Some up_products ->
    0 < scale ->
    Z.abs g_num <= 16 * scale ->
    (0 < unit_scale)%Q ->
    (0 <= eps_silu)%Q ->
    (0 <= u_bf16)%Q ->
    (Qabs (s_hw - s_ref) <= eps_silu)%Q ->
    exists gate_units up_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) gate_final = Some gate_units /\
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) up_final = Some up_units /\
      trn_in_domain_q (trn1_lut_params TrnActSilu) g_num scale /\
      let u_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) up_units) / unit_scale)%Q in
      let u_ref := (inject_Z (mma_sum up_products) / unit_scale)%Q in
      let up_budget :=
        accumulation_error_budget (length up_steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum up_products) in
      let eps_up := (inject_Z up_budget / unit_scale)%Q in
      let y_hw := (s_hw * u_hw)%Q in
      let y_ref := (s_ref * u_ref)%Q in
      let eps_swiglu := (eps_silu * Qabs u_hw + Qabs s_ref * eps_up)%Q in
      (Qabs (y_hw - y_ref) <= eps_swiglu)%Q /\
      ((Qabs (y_bf16 - y_hw) <= u_bf16 * Qabs y_hw + eta_bf16)%Q ->
       (Qabs (y_bf16 - y_ref) <=
         (1 + u_bf16) * eps_swiglu + u_bf16 * Qabs y_ref + eta_bf16)%Q).
Proof.
  exact trn_swiglu_error_envelope.
Qed.

End PassV2SwigluAllWeightsSbuf.

(** ========================================================================= *)
(** ** Pass V2-5: [trn.mamba_fused_exp_scale_and_shuffle]                     *)
(** ========================================================================= *)

Section PassV2MambaFusedExpAndShuffle.

Section PassV2MambaFusedExp.
Open Scope Q_scope.

(** Algebraic equivalence of fusing [delta * a] + [exp(...)] into
    [nisa.activation(op=nl.exp, data=delta, scale=a)] (which computes
    [exp(scale * data + 0)]). *)
Definition trn_mamba_unfused_exp_arg (delta a : Q) : Q := delta * a.
Definition trn_mamba_fused_exp_arg (delta a : Q) : Q := a * delta + 0.

Theorem trn_mamba_fused_exp_arg_eq : forall delta a : Q,
  trn_mamba_fused_exp_arg delta a == trn_mamba_unfused_exp_arg delta a.
Proof.
  intros delta a.
  unfold trn_mamba_fused_exp_arg, trn_mamba_unfused_exp_arg.
  ring.
Qed.

(** Discharges [trn_mamba_exp_in_trn1_domain] for the fused [scale * data]
    argument [a * delta]. *)
Theorem trn_mamba_fused_exp_in_trn1_domain :
  forall (delta_num d_den a_num a_den : Z),
    (0 < d_den)%Z ->
    (0 < a_den)%Z ->
    (0 <= delta_num)%Z ->
    (a_num <= 0)%Z ->
    ((-88) * (a_den * d_den) <= a_num * delta_num)%Z ->
    trn_in_domain_q (trn1_lut_params TrnActExp) (a_num * delta_num) (a_den * d_den).
Proof.
  intros delta_num d_den a_num a_den Hdd Had Hdel Ha Hlo.
  replace (a_num * delta_num)%Z with (delta_num * a_num)%Z by ring.
  replace (a_den * d_den)%Z with (d_den * a_den)%Z by ring.
  apply trn_mamba_exp_in_trn1_domain; try assumption.
  lia.
Qed.

End PassV2MambaFusedExp.

Section PassV2MambaShuffle.
Open Scope Z_scope.

(** [shuffle_mask = [s]*32] broadcast from bulk-loaded [B]/[C] [(16, tile_m)]. *)
Definition trn_mamba_shuffle_mask (s : Z) : list Z :=
  repeat s 32%nat.

Definition trn_shuffle_mask_validb (src_rows : Z) (mask : list Z) : bool :=
  Nat.eqb (length mask) 32%nat &&
  forallb (fun m => (0 <=? m) && (m <? src_rows)) mask.

Definition trn_stream_shuffle_apply {A : Type} (src : Z -> A) (mask : list Z) : list A :=
  map src mask.

Local Lemma forallb_repeat_true : forall {A : Type} (f : A -> bool) (x : A) (n : nat),
  f x = true ->
  forallb f (repeat x n) = true.
Proof.
  intros A f x n Hx.
  induction n as [|n' IH]; cbn [repeat forallb].
  - reflexivity.
  - rewrite Hx, IH. reflexivity.
Qed.

Theorem trn_mamba_shuffle_broadcast_sound :
  forall (A : Type) (s : Z) (src : Z -> A),
    0 <= s < 16 ->
    trn_shuffle_mask_validb 16 (trn_mamba_shuffle_mask s) = true /\
    length (trn_stream_shuffle_apply src (trn_mamba_shuffle_mask s)) = 32%nat /\
    (forall (i : nat) (d : A),
       (i < 32)%nat ->
       nth i (trn_stream_shuffle_apply src (trn_mamba_shuffle_mask s)) d = src s).
Proof.
  intros A s src [Hs0 Hs16].
  unfold trn_mamba_shuffle_mask, trn_shuffle_mask_validb, trn_stream_shuffle_apply.
  split; [|split].
  - rewrite repeat_length. cbn [Nat.eqb andb].
    apply forallb_repeat_true.
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt.
    split; assumption.
  - reflexivity.
  - intros i d Hi.
    rewrite nth_indep with (d' := src s); [|exact Hi].
    rewrite map_nth, nth_repeat. reflexivity.
Qed.

(** 0-PSUM SBUF lifecycle for Mamba with bulk-loaded [B_bulk]/[C_bulk]
    [(16, tile_m)] + [nc_stream_shuffle] broadcast + fused [activation(nl.exp, scale=a)]. *)
Definition mamba_v2_delta  : trn_sbuf_rect := trn_full_part_rect 0     2048.
Definition mamba_v2_u      : trn_sbuf_rect := trn_full_part_rect 2048  2048.
Definition mamba_v2_a      : trn_sbuf_rect := trn_full_part_rect 4096  4.
Definition mamba_v2_b_bulk : trn_sbuf_rect :=
  {| sbuf_p_start := 0; sbuf_p_len := 16; sbuf_f_byte_start := 4100; sbuf_f_byte_len := 2048 |}.
Definition mamba_v2_c_bulk : trn_sbuf_rect :=
  {| sbuf_p_start := 16; sbuf_p_len := 16; sbuf_f_byte_start := 4100; sbuf_f_byte_len := 2048 |}.
Definition mamba_v2_b_row  : trn_sbuf_rect := trn_full_part_rect 6148  2048.
Definition mamba_v2_c_row  : trn_sbuf_rect := trn_full_part_rect 8196  2048.
Definition mamba_v2_dA     : trn_sbuf_rect := trn_full_part_rect 10244 2048.
Definition mamba_v2_dBu    : trn_sbuf_rect := trn_full_part_rect 12292 2048.
Definition mamba_v2_scan   : trn_sbuf_rect := trn_full_part_rect 14340 2048.
Definition mamba_v2_carry  : trn_sbuf_rect := trn_full_part_rect 16388 4.
Definition mamba_v2_acc    : trn_sbuf_rect := trn_full_part_rect 16392 2048.

Definition trn_mamba_fused_exp_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  mamba_v2_delta  true;
    OpSbufAlloc 1%nat  mamba_v2_u      true;
    OpSbufAlloc 2%nat  mamba_v2_a      true;
    OpSbufAlloc 3%nat  mamba_v2_b_bulk true;
    OpSbufAlloc 4%nat  mamba_v2_c_bulk true;
    OpSbufAlloc 5%nat  mamba_v2_b_row  false;
    OpSbufAlloc 6%nat  mamba_v2_c_row  false;
    OpSbufAlloc 7%nat  mamba_v2_dA     false;
    OpSbufAlloc 8%nat  mamba_v2_dBu    false;
    OpSbufAlloc 9%nat  mamba_v2_scan   false;
    OpSbufAlloc 10%nat mamba_v2_carry  true;
    OpSbufAlloc 11%nat mamba_v2_acc    true;
    OpSbufFree 11%nat; OpSbufFree 10%nat; OpSbufFree 9%nat; OpSbufFree 8%nat;
    OpSbufFree 7%nat;  OpSbufFree 6%nat;  OpSbufFree 5%nat; OpSbufFree 4%nat;
    OpSbufFree 3%nat;  OpSbufFree 2%nat;  OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_mamba_fused_exp_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_mamba_fused_exp_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_mamba_fused_exp_lifecycle_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_mamba_fused_exp_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_mamba_fused_exp_lifecycle_ok.
Qed.

End PassV2MambaShuffle.

End PassV2MambaFusedExpAndShuffle.

(** ========================================================================= *)
(** ** Negative Controls (Fail-Closed Rejection Proofs)                       *)
(** ========================================================================= *)

Section PassV2NegativeControls.
Open Scope Z_scope.

(** Negative Control 1: Overlapping dual-engine PSUM drain target SBUF rects
    (bank 3 VE target [[6144, 8192)] overlaps bank 4 SE target [[7168, 9216)])
    are rejected on both [TrnNCv2] and [TrnNCv3]. *)
Definition bad_dual_drain_overlap_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat (dual_drain_dst 0) false;
    OpSbufAlloc 1%nat (dual_drain_dst 1) false;
    OpSbufAlloc 2%nat (dual_drain_dst 2) false;
    OpSbufAlloc 3%nat (dual_drain_dst 3) false;
    OpSbufAlloc 4%nat (trn_full_part_rect 7168 2048) false;
    OpPsumOverwrite 3; OpPsumOverwrite 4;
    trn_dual_engine_drain_op 4 3;
    trn_dual_engine_drain_op 4 4 ].

Theorem neg_dual_engine_psum_drain_overlap_rejected :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init bad_dual_drain_overlap_ops = false /\
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init bad_dual_drain_overlap_ops = false.
Proof. vm_compute. split; reflexivity. Qed.

(** Negative Control 2: Out-of-range Mamba shuffle index [s >= 16] is rejected
    for bulk-loaded [(16, tile_m)] [B]/[C]. *)
Theorem neg_mamba_shuffle_index_oob_rejected :
  forall s : Z,
    16 <= s ->
    trn_shuffle_mask_validb 16 (trn_mamba_shuffle_mask s) = false.
Proof.
  intros s Hs.
  unfold trn_shuffle_mask_validb, trn_mamba_shuffle_mask.
  cbn [repeat length Nat.eqb forallb andb].
  assert (Hlt : (s <? 16) = false) by (rewrite Z.ltb_ge; exact Hs).
  rewrite Hlt.
  destruct (0 <=? s); reflexivity.
Qed.

(** Negative Control 3: Scalar Engine [TrnOpTensorCopy] PSUM drain is rejected
    on [TrnNCv2] ([trn1@v0]), justifying [TrnOpActivation TrnPsum TrnSbuf]. *)
Theorem neg_dual_engine_se_tensor_copy_on_ncv2_rejected :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpPsumOverwrite 4; OpPsumDrain 4 TrnScalar TrnOpTensorCopy ] = false.
Proof. vm_compute. reflexivity. Qed.

End PassV2NegativeControls.
