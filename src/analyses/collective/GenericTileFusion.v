(** * Generic Algebraic Tile-Axis Compute–Communication Fusion (Layer 1 — 0 TCB)

    Replaces bespoke per-operator fusion enums with a generic algebraic
    tile-axis fusion pass and machine-checked soundness proofs over
    [Kcert.Spec.ir.ShardedPipelineProgram]:

    1. **Algebraic Axis Roles & Execution Modes**:
       - [AxisIndependent]: output along the axis is a pure map over tiles
         ([f_full (concat chunks) = concat (map f_tile chunks)]). Bit-exact
         under producer pipelining ([AllGather], [AllToAll], [ReduceScatter],
         [AllReduce]) and consumer pipelining ([AllGather], [ReduceScatter],
         [AllToAll]).
       - [AxisHomomorphic rop]: output along the axis contracts via reduction
         operator [rop] ([GfSum], [GfMax], [GfMin]). Compatible with
         [ReduceScatter] and [AllReduce] ONLY when [rop] matches [gcd_rop].
       - [AxisOnlineMonoid is_commutative]: online monoid accumulation step.
         Compatible with cyclic ring pipelining ([CollP2PExchange],
         [CollRingAttentionKV]) ONLY when [is_commutative = true], because
         cyclic ring rotation [[r, (r+1) mod W, ...]] is invariant only for
         commutative monoids (strictly rejecting non-commutative scans such
         as DeltaNet/RNN recurrences).
       - [AxisCoupled]: coupled reduction/normalization along the axis (e.g.,
         RMSNorm hidden dim). Strictly rejected from fusion along that axis.

       Note on finite-precision floating-point arithmetic:
       [AxisIndependent] pipelines, [GfMax], and [GfMin] preserve bit-exact
       equality, whereas finite-precision floating-point [GfSum] reductions
       incur the standard [(W - 1) * u] rounding envelope proved in
       [Kcert.Analyses.collective.CollectiveFloatBounds].

    2. **Decidable Legality Guards & Peephole Pass**:
       - [can_fuse_producer_pipe], [can_fuse_consumer_pipe],
         [can_fuse_monoid_ring], [fuse_generic_stages], [fuse_generic_pipeline],
         [unfuse_generic_stages], [fused_generic_stage_ok],
         [generic_fusion_plan_ok], [generic_fusion_ok].

    3. **Machine-Checked Soundness Theorems (0 Axioms)**:
       - [fuse_generic_unfuse_roundtrip]
       - [fuse_generic_stages_all_valid]
       - [generic_producer_pipe_independent_value_sound]
       - [generic_producer_pipe_homomorphic_value_sound]
       - [generic_consumer_pipe_value_sound]
       - [generic_monoid_ring_value_sound]
       - Executable negative controls ([gf_neg_coupled_axis_producer],
         [gf_neg_coupled_axis_consumer], [gf_neg_mismatched_hom_op],
         [gf_neg_non_commutative_monoid_ring]).

    Strictly Layer 1 ([Kcert.Analyses], 0 TCB). 100% [Reals]-free and
    [Stdlib]-only. Zero imports from [Kcert.Emit], [Flocq], or hardware
    premises. Zero custom axioms. Zero [Admitted]. *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool Arith.PeanoNat
  ZArith.BinInt Lia.
From Kcert.Spec.ir Require Import ShardedPipelineProgram.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Core Algebraic Types *)

Inductive gf_reduce_op : Type :=
  | GfSum
  | GfMax
  | GfMin.

Definition gf_reduce_op_eqb (a b : gf_reduce_op) : bool :=
  match a, b with
  | GfSum, GfSum => true
  | GfMax, GfMax => true
  | GfMin, GfMin => true
  | _, _ => false
  end.

Lemma gf_reduce_op_eqb_spec : forall a b,
  gf_reduce_op_eqb a b = true <-> a = b.
Proof.
  intros [] []; cbn; split; intro H; try reflexivity; try discriminate.
Qed.

Inductive tile_axis_role : Type :=
  | AxisIndependent
  | AxisHomomorphic (rop : gf_reduce_op)
  | AxisOnlineMonoid (is_commutative : bool)
  | AxisCoupled.

Definition tile_axis_role_eqb (a b : tile_axis_role) : bool :=
  match a, b with
  | AxisIndependent, AxisIndependent => true
  | AxisHomomorphic r1, AxisHomomorphic r2 => gf_reduce_op_eqb r1 r2
  | AxisOnlineMonoid c1, AxisOnlineMonoid c2 => Bool.eqb c1 c2
  | AxisCoupled, AxisCoupled => true
  | _, _ => false
  end.

Lemma tile_axis_role_eqb_spec : forall a b,
  tile_axis_role_eqb a b = true <-> a = b.
Proof.
  intros [|r1|c1|] [|r2|c2|]; cbn; split; intro H;
    try reflexivity; try discriminate.
  - apply gf_reduce_op_eqb_spec in H. subst. reflexivity.
  - inversion H; subst. apply gf_reduce_op_eqb_spec. reflexivity.
  - apply Bool.eqb_prop in H. subst. reflexivity.
  - inversion H; subst. apply Bool.eqb_reflx.
Qed.

Inductive fusion_exec_mode : Type :=
  | ModeInKernelRegion
  | ModeDualStreamChunk.

Definition fusion_exec_mode_eqb (a b : fusion_exec_mode) : bool :=
  match a, b with
  | ModeInKernelRegion, ModeInKernelRegion => true
  | ModeDualStreamChunk, ModeDualStreamChunk => true
  | _, _ => false
  end.

Lemma fusion_exec_mode_eqb_spec : forall a b,
  fusion_exec_mode_eqb a b = true <-> a = b.
Proof.
  intros [] []; cbn; split; intro H; try reflexivity; try discriminate.
Qed.

Inductive region_combinator_tag : Type :=
  | RcIdentity
  | RcAffineScaleBias
  | RcUnaryAct
  | RcRoPEPair
  | RcBlockFp8Dequant
  | RcFusedAdamStep.

Record compute_tile_sig : Type := {
  cts_stage_id : string;
  cts_rank : nat;
  cts_axis_roles : list tile_axis_role;
  cts_supports_in_kernel : bool;
  cts_region_tag : region_combinator_tag;
  cts_in_buf : nat;
  cts_out_buf : nat;
}.

Record generic_coll_desc : Type := {
  gcd_id : string;
  gcd_kind : collective_stage_kind;
  gcd_axis : nat;
  gcd_rop : gf_reduce_op;
  gcd_num_chunks : nat;
  gcd_in_buf : nat;
  gcd_out_buf : nat;
}.

Inductive generic_stage : Type :=
  | GsCompute (c : compute_tile_sig)
  | GsCollective (k : generic_coll_desc).

Inductive fused_generic_stage : Type :=
  | FgsUnfused (s : generic_stage)
  | FgsProducerPipe (prod : compute_tile_sig) (coll : generic_coll_desc)
      (axis num_chunks : nat) (mode : fusion_exec_mode)
  | FgsConsumerPipe (coll : generic_coll_desc) (consumer : compute_tile_sig)
      (axis num_chunks : nat) (mode : fusion_exec_mode)
  | FgsMonoidRing (p2p : generic_coll_desc) (step : compute_tile_sig)
      (axis world_size : nat).

(** ** 2. Decidable Legality Guards & Peephole Pass *)

(** Safe axis-role lookup defaulting out-of-range axes to [AxisCoupled]. *)
Definition axis_role_at (c : compute_tile_sig) (ax : nat) : tile_axis_role :=
  nth ax (cts_axis_roles c) AxisCoupled.

Definition mode_legalb (c : compute_tile_sig) (mode : fusion_exec_mode) : bool :=
  match mode with
  | ModeInKernelRegion => cts_supports_in_kernel c
  | ModeDualStreamChunk => true
  end.

Lemma mode_legalb_spec : forall c mode,
  mode_legalb c mode = true <->
  (mode = ModeInKernelRegion -> cts_supports_in_kernel c = true).
Proof.
  intros c []; cbn; split; intro H.
  - intros _. exact H.
  - apply H. reflexivity.
  - discriminate.
  - reflexivity.
Qed.

Definition select_fusion_mode (c : compute_tile_sig) : fusion_exec_mode :=
  if cts_supports_in_kernel c then ModeInKernelRegion else ModeDualStreamChunk.

Lemma select_fusion_mode_legal : forall c,
  mode_legalb c (select_fusion_mode c) = true.
Proof.
  intro c. unfold select_fusion_mode.
  destruct (cts_supports_in_kernel c) eqn:Hs; cbn; [exact Hs | reflexivity].
Qed.

Definition coll_dist_okb (dists : list buffer_distribution)
    (coll : generic_coll_desc) : bool :=
  match nth_error dists (gcd_in_buf coll), nth_error dists (gcd_out_buf coll) with
  | Some d_in, Some d_out =>
      is_non_scratch_distb d_in &&
      is_non_scratch_distb d_out &&
      collective_transition_validb (gcd_kind coll) d_in d_out
  | _, _ => false
  end.

Definition producer_axis_compatibleb (kind : collective_stage_kind)
    (rop : gf_reduce_op) (role : tile_axis_role) : bool :=
  match kind with
  | CollAllGather | CollAllToAll | CollReduceScatter =>
      match role with
      | AxisIndependent => true
      | _ => false
      end
  | CollAllReduce =>
      match role with
      | AxisIndependent => true
      | AxisHomomorphic r => gf_reduce_op_eqb r rop
      | _ => false
      end
  | _ => false
  end.

Definition can_fuse_producer_pipe (W : nat) (dists : list buffer_distribution)
    (prod : compute_tile_sig) (coll : generic_coll_desc)
    (mode : fusion_exec_mode) : bool :=
  (2 <=? W) &&
  (1 <=? gcd_num_chunks coll) &&
  (cts_out_buf prod =? gcd_in_buf coll) &&
  negb (cts_out_buf prod =? cts_in_buf prod) &&
  negb (gcd_out_buf coll =? cts_in_buf prod) &&
  (cts_rank prod =? length (cts_axis_roles prod)) &&
  (gcd_axis coll <? length (cts_axis_roles prod)) &&
  mode_legalb prod mode &&
  local_buf_okb dists (cts_in_buf prod) &&
  coll_dist_okb dists coll &&
  producer_axis_compatibleb (gcd_kind coll) (gcd_rop coll)
    (axis_role_at prod (gcd_axis coll)).

Definition consumer_coll_kind_okb (kind : collective_stage_kind) : bool :=
  match kind with
  | CollAllGather | CollReduceScatter | CollAllToAll => true
  | _ => false
  end.

Definition consumer_axis_compatibleb (role : tile_axis_role) : bool :=
  match role with
  | AxisIndependent => true
  | _ => false
  end.

Definition can_fuse_consumer_pipe (W : nat) (dists : list buffer_distribution)
    (coll : generic_coll_desc) (consumer : compute_tile_sig)
    (mode : fusion_exec_mode) : bool :=
  (2 <=? W) &&
  (1 <=? gcd_num_chunks coll) &&
  (gcd_out_buf coll =? cts_in_buf consumer) &&
  negb (cts_out_buf consumer =? cts_in_buf consumer) &&
  negb (cts_out_buf consumer =? gcd_in_buf coll) &&
  (cts_rank consumer =? length (cts_axis_roles consumer)) &&
  (gcd_axis coll <? length (cts_axis_roles consumer)) &&
  mode_legalb consumer mode &&
  coll_dist_okb dists coll &&
  local_buf_okb dists (cts_out_buf consumer) &&
  consumer_coll_kind_okb (gcd_kind coll) &&
  consumer_axis_compatibleb (axis_role_at consumer (gcd_axis coll)).

Definition monoid_ring_coll_kind_okb (kind : collective_stage_kind) : bool :=
  match kind with
  | CollP2PExchange | CollRingAttentionKV => true
  | _ => false
  end.

Definition monoid_ring_axis_compatibleb (role : tile_axis_role) : bool :=
  match role with
  | AxisOnlineMonoid true => true
  | _ => false
  end.

Definition can_fuse_monoid_ring (W : nat) (dists : list buffer_distribution)
    (p2p : generic_coll_desc) (step : compute_tile_sig) : bool :=
  (2 <=? W) &&
  (1 <=? gcd_num_chunks p2p) &&
  (gcd_out_buf p2p =? cts_in_buf step) &&
  negb (cts_out_buf step =? cts_in_buf step) &&
  negb (cts_out_buf step =? gcd_in_buf p2p) &&
  (cts_rank step =? length (cts_axis_roles step)) &&
  (gcd_axis p2p <? length (cts_axis_roles step)) &&
  coll_dist_okb dists p2p &&
  local_buf_okb dists (cts_out_buf step) &&
  monoid_ring_coll_kind_okb (gcd_kind p2p) &&
  monoid_ring_axis_compatibleb (axis_role_at step (gcd_axis p2p)).

(** Peephole fusion pass over a generic stage sequence. *)
Fixpoint fuse_generic_stages (W : nat) (dists : list buffer_distribution)
    (stages : list generic_stage) : list fused_generic_stage :=
  match stages with
  | [] => []
  | s1 :: tail =>
      match s1, tail with
      | GsCompute prod, GsCollective coll :: rest =>
          let m := select_fusion_mode prod in
          if can_fuse_producer_pipe W dists prod coll m then
            FgsProducerPipe prod coll (gcd_axis coll) (gcd_num_chunks coll) m
            :: fuse_generic_stages W dists rest
          else
            FgsUnfused (GsCompute prod)
            :: fuse_generic_stages W dists tail
      | GsCollective coll, GsCompute consumer :: rest =>
          if can_fuse_monoid_ring W dists coll consumer then
            FgsMonoidRing coll consumer (gcd_axis coll) W
            :: fuse_generic_stages W dists rest
          else
            let m := select_fusion_mode consumer in
            if can_fuse_consumer_pipe W dists coll consumer m then
              FgsConsumerPipe coll consumer (gcd_axis coll) (gcd_num_chunks coll) m
              :: fuse_generic_stages W dists rest
            else
              FgsUnfused (GsCollective coll)
              :: fuse_generic_stages W dists tail
      | _, _ =>
          FgsUnfused s1 :: fuse_generic_stages W dists tail
      end
  end.

Definition fuse_generic_pipeline (W : nat) (dists : list buffer_distribution)
    (stages : list generic_stage) : list fused_generic_stage :=
  fuse_generic_stages W dists stages.

Definition unfuse_generic_stage (fs : fused_generic_stage) : list generic_stage :=
  match fs with
  | FgsUnfused s => [s]
  | FgsProducerPipe prod coll _ _ _ => [GsCompute prod; GsCollective coll]
  | FgsConsumerPipe coll consumer _ _ _ => [GsCollective coll; GsCompute consumer]
  | FgsMonoidRing p2p step _ _ => [GsCollective p2p; GsCompute step]
  end.

Definition unfuse_generic_stages (fstages : list fused_generic_stage)
    : list generic_stage :=
  concat (map unfuse_generic_stage fstages).

Definition fused_generic_stage_ok (W : nat) (dists : list buffer_distribution)
    (fs : fused_generic_stage) : bool :=
  match fs with
  | FgsUnfused _ => true
  | FgsProducerPipe prod coll axis num_chunks mode =>
      (axis =? gcd_axis coll) &&
      (num_chunks =? gcd_num_chunks coll) &&
      can_fuse_producer_pipe W dists prod coll mode
  | FgsConsumerPipe coll consumer axis num_chunks mode =>
      (axis =? gcd_axis coll) &&
      (num_chunks =? gcd_num_chunks coll) &&
      can_fuse_consumer_pipe W dists coll consumer mode
  | FgsMonoidRing p2p step axis world_size =>
      (axis =? gcd_axis p2p) &&
      (world_size =? W) &&
      can_fuse_monoid_ring W dists p2p step
  end.

Definition generic_fusion_plan_ok (W : nat) (dists : list buffer_distribution)
    (fstages : list fused_generic_stage) : bool :=
  forallb (fused_generic_stage_ok W dists) fstages.

Definition generic_fusion_ok (W : nat) (dists : list buffer_distribution)
    (stages : list generic_stage) : bool :=
  generic_fusion_plan_ok W dists (fuse_generic_stages W dists stages).

(** ** 3. Structural Roundtrip & Legality Soundness Theorems *)

Lemma unfuse_generic_stages_cons : forall fs rest,
  unfuse_generic_stages (fs :: rest) =
  unfuse_generic_stage fs ++ unfuse_generic_stages rest.
Proof.
  intros fs rest. reflexivity.
Qed.

Lemma fuse_generic_unfuse_roundtrip_len : forall n W dists stages,
  length stages <= n ->
  unfuse_generic_stages (fuse_generic_stages W dists stages) = stages.
Proof.
  induction n as [|n IH]; intros W dists stages Hlen.
  - destruct stages; [reflexivity | cbn in *; lia].
  - destruct stages as [|s1 [|s2 rest]].
    + reflexivity.
    + destruct s1; reflexivity.
    + destruct s1 as [prod|coll], s2 as [consumer|coll2].
      * change (fuse_generic_stages W dists (GsCompute prod :: GsCompute consumer :: rest))
          with (FgsUnfused (GsCompute prod) :: fuse_generic_stages W dists (GsCompute consumer :: rest)).
        rewrite unfuse_generic_stages_cons. cbn [unfuse_generic_stage app].
        f_equal. apply IH. cbn in *. lia.
      * change (fuse_generic_stages W dists (GsCompute prod :: GsCollective coll2 :: rest))
          with (let m := select_fusion_mode prod in
                if can_fuse_producer_pipe W dists prod coll2 m then
                  FgsProducerPipe prod coll2 (gcd_axis coll2) (gcd_num_chunks coll2) m
                  :: fuse_generic_stages W dists rest
                else
                  FgsUnfused (GsCompute prod)
                  :: fuse_generic_stages W dists (GsCollective coll2 :: rest)).
        cbv zeta.
        destruct (can_fuse_producer_pipe W dists prod coll2 (select_fusion_mode prod)).
        -- rewrite unfuse_generic_stages_cons. cbn [unfuse_generic_stage app].
           f_equal; f_equal. apply IH. cbn in *. lia.
        -- rewrite unfuse_generic_stages_cons. cbn [unfuse_generic_stage app].
           f_equal. apply IH. cbn in *. lia.
      * change (fuse_generic_stages W dists (GsCollective coll :: GsCompute consumer :: rest))
          with (if can_fuse_monoid_ring W dists coll consumer then
                  FgsMonoidRing coll consumer (gcd_axis coll) W
                  :: fuse_generic_stages W dists rest
                else
                  let m := select_fusion_mode consumer in
                  if can_fuse_consumer_pipe W dists coll consumer m then
                    FgsConsumerPipe coll consumer (gcd_axis coll) (gcd_num_chunks coll) m
                    :: fuse_generic_stages W dists rest
                  else
                    FgsUnfused (GsCollective coll)
                    :: fuse_generic_stages W dists (GsCompute consumer :: rest)).
        destruct (can_fuse_monoid_ring W dists coll consumer).
        -- rewrite unfuse_generic_stages_cons. cbn [unfuse_generic_stage app].
           f_equal; f_equal. apply IH. cbn in *. lia.
        -- cbv zeta.
           destruct (can_fuse_consumer_pipe W dists coll consumer (select_fusion_mode consumer)).
           ++ rewrite unfuse_generic_stages_cons. cbn [unfuse_generic_stage app].
              f_equal; f_equal. apply IH. cbn in *. lia.
           ++ rewrite unfuse_generic_stages_cons. cbn [unfuse_generic_stage app].
              f_equal. apply IH. cbn in *. lia.
      * change (fuse_generic_stages W dists (GsCollective coll :: GsCollective coll2 :: rest))
          with (FgsUnfused (GsCollective coll) :: fuse_generic_stages W dists (GsCollective coll2 :: rest)).
        rewrite unfuse_generic_stages_cons. cbn [unfuse_generic_stage app].
        f_equal. apply IH. cbn in *. lia.
Qed.

Theorem fuse_generic_unfuse_roundtrip : forall W dists stages,
  unfuse_generic_stages (fuse_generic_stages W dists stages) = stages.
Proof.
  intros W dists stages.
  eapply fuse_generic_unfuse_roundtrip_len. apply le_n.
Qed.

Lemma fuse_generic_stages_all_valid_len : forall n W dists stages,
  length stages <= n ->
  Forall (fun fs => fused_generic_stage_ok W dists fs = true)
         (fuse_generic_stages W dists stages).
Proof.
  induction n as [|n IH]; intros W dists stages Hlen.
  - destruct stages; [constructor | cbn in *; lia].
  - destruct stages as [|s1 [|s2 rest]].
    + constructor.
    + destruct s1; (constructor; [reflexivity | constructor]).
    + destruct s1 as [prod|coll], s2 as [consumer|coll2].
      * change (fuse_generic_stages W dists (GsCompute prod :: GsCompute consumer :: rest))
          with (FgsUnfused (GsCompute prod) :: fuse_generic_stages W dists (GsCompute consumer :: rest)).
        constructor; [reflexivity | apply IH; cbn in *; lia].
      * change (fuse_generic_stages W dists (GsCompute prod :: GsCollective coll2 :: rest))
          with (let m := select_fusion_mode prod in
                if can_fuse_producer_pipe W dists prod coll2 m then
                  FgsProducerPipe prod coll2 (gcd_axis coll2) (gcd_num_chunks coll2) m
                  :: fuse_generic_stages W dists rest
                else
                  FgsUnfused (GsCompute prod)
                  :: fuse_generic_stages W dists (GsCollective coll2 :: rest)).
        cbv zeta.
        destruct (can_fuse_producer_pipe W dists prod coll2 (select_fusion_mode prod)) eqn:Hok.
        -- constructor.
           ++ cbn [fused_generic_stage_ok].
              rewrite !Nat.eqb_refl, Hok. reflexivity.
           ++ apply IH. cbn in *. lia.
        -- constructor; [reflexivity | apply IH; cbn in *; lia].
      * change (fuse_generic_stages W dists (GsCollective coll :: GsCompute consumer :: rest))
          with (if can_fuse_monoid_ring W dists coll consumer then
                  FgsMonoidRing coll consumer (gcd_axis coll) W
                  :: fuse_generic_stages W dists rest
                else
                  let m := select_fusion_mode consumer in
                  if can_fuse_consumer_pipe W dists coll consumer m then
                    FgsConsumerPipe coll consumer (gcd_axis coll) (gcd_num_chunks coll) m
                    :: fuse_generic_stages W dists rest
                  else
                    FgsUnfused (GsCollective coll)
                    :: fuse_generic_stages W dists (GsCompute consumer :: rest)).
        destruct (can_fuse_monoid_ring W dists coll consumer) eqn:Hring.
        -- constructor.
           ++ cbn [fused_generic_stage_ok].
              rewrite !Nat.eqb_refl, Hring. reflexivity.
           ++ apply IH. cbn in *. lia.
        -- cbv zeta.
           destruct (can_fuse_consumer_pipe W dists coll consumer (select_fusion_mode consumer)) eqn:Hcons.
           ++ constructor.
              ** cbn [fused_generic_stage_ok].
                 rewrite !Nat.eqb_refl, Hcons. reflexivity.
              ** apply IH. cbn in *. lia.
           ++ constructor; [reflexivity | apply IH; cbn in *; lia].
      * change (fuse_generic_stages W dists (GsCollective coll :: GsCollective coll2 :: rest))
          with (FgsUnfused (GsCollective coll) :: fuse_generic_stages W dists (GsCollective coll2 :: rest)).
        constructor; [reflexivity | apply IH; cbn in *; lia].
Qed.

Theorem fuse_generic_stages_all_valid : forall W dists stages,
  Forall (fun fs => fused_generic_stage_ok W dists fs = true)
         (fuse_generic_stages W dists stages).
Proof.
  intros W dists stages.
  eapply fuse_generic_stages_all_valid_len. apply le_n.
Qed.

Theorem generic_fusion_ok_always_true : forall W dists stages,
  generic_fusion_ok W dists stages = true.
Proof.
  intros W dists stages.
  unfold generic_fusion_ok, generic_fusion_plan_ok.
  apply forallb_forall. intros fs Hin.
  pose proof (fuse_generic_stages_all_valid W dists stages) as Hall.
  rewrite Forall_forall in Hall. apply Hall. exact Hin.
Qed.

(** Propositional reflection of the three fusion legality guards. *)
Theorem can_fuse_producer_pipe_sound : forall W dists prod coll mode,
  can_fuse_producer_pipe W dists prod coll mode = true ->
  2 <= W /\
  1 <= gcd_num_chunks coll /\
  cts_out_buf prod = gcd_in_buf coll /\
  cts_out_buf prod <> cts_in_buf prod /\
  gcd_out_buf coll <> cts_in_buf prod /\
  cts_rank prod = length (cts_axis_roles prod) /\
  gcd_axis coll < length (cts_axis_roles prod) /\
  (mode = ModeInKernelRegion -> cts_supports_in_kernel prod = true) /\
  local_buf_okb dists (cts_in_buf prod) = true /\
  coll_dist_okb dists coll = true /\
  ((gcd_kind coll = CollAllGather \/
    gcd_kind coll = CollAllToAll \/
    gcd_kind coll = CollReduceScatter) /\
     axis_role_at prod (gcd_axis coll) = AxisIndependent \/
   gcd_kind coll = CollAllReduce /\
     (axis_role_at prod (gcd_axis coll) = AxisIndependent \/
      axis_role_at prod (gcd_axis coll) = AxisHomomorphic (gcd_rop coll))).
Proof.
  intros W dists prod coll mode Hok.
  unfold can_fuse_producer_pipe in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[[[[[[[[HW Hch] Hbuf] Hnoalias] Hnoalias_out] Hrank] Hax] Hmode] Hloc] Hdist] Hcompat].
  apply Nat.leb_le in HW.
  apply Nat.leb_le in Hch.
  apply Nat.eqb_eq in Hbuf.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hnoalias.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hnoalias_out.
  apply Nat.eqb_eq in Hrank.
  apply Nat.ltb_lt in Hax.
  rewrite mode_legalb_spec in Hmode.
  split; [exact HW |].
  split; [exact Hch |].
  split; [exact Hbuf |].
  split; [exact Hnoalias |].
  split; [exact Hnoalias_out |].
  split; [exact Hrank |].
  split; [exact Hax |].
  split; [exact Hmode |].
  split; [exact Hloc |].
  split; [exact Hdist |].
  unfold producer_axis_compatibleb in Hcompat.
  destruct (gcd_kind coll) eqn:Ek;
    destruct (axis_role_at prod (gcd_axis coll)) as [|r|c|] eqn:Er;
    try discriminate.
  - right. split; [reflexivity | left; reflexivity].
  - apply gf_reduce_op_eqb_spec in Hcompat. subst r.
    right. split; [reflexivity | right; reflexivity].
  - left. split; [right; right; reflexivity | reflexivity].
  - left. split; [left; reflexivity | reflexivity].
  - left. split; [right; left; reflexivity | reflexivity].
Qed.

Theorem can_fuse_consumer_pipe_sound : forall W dists coll consumer mode,
  can_fuse_consumer_pipe W dists coll consumer mode = true ->
  2 <= W /\
  1 <= gcd_num_chunks coll /\
  gcd_out_buf coll = cts_in_buf consumer /\
  cts_out_buf consumer <> cts_in_buf consumer /\
  cts_out_buf consumer <> gcd_in_buf coll /\
  cts_rank consumer = length (cts_axis_roles consumer) /\
  gcd_axis coll < length (cts_axis_roles consumer) /\
  (mode = ModeInKernelRegion -> cts_supports_in_kernel consumer = true) /\
  coll_dist_okb dists coll = true /\
  local_buf_okb dists (cts_out_buf consumer) = true /\
  (gcd_kind coll = CollAllGather \/
   gcd_kind coll = CollReduceScatter \/
   gcd_kind coll = CollAllToAll) /\
  axis_role_at consumer (gcd_axis coll) = AxisIndependent.
Proof.
  intros W dists coll consumer mode Hok.
  unfold can_fuse_consumer_pipe in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[[[[[[[[[HW Hch] Hbuf] Hnoalias_in] Hnoalias_coll] Hrank] Hax] Hmode] Hdist] Hloc] Hkind] Hrole].
  apply Nat.leb_le in HW.
  apply Nat.leb_le in Hch.
  apply Nat.eqb_eq in Hbuf.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hnoalias_in.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hnoalias_coll.
  apply Nat.eqb_eq in Hrank.
  apply Nat.ltb_lt in Hax.
  rewrite mode_legalb_spec in Hmode.
  repeat split; try assumption.
  - destruct (gcd_kind coll); cbn in Hkind; try discriminate.
    + right; left; reflexivity.
    + left; reflexivity.
    + right; right; reflexivity.
  - destruct (axis_role_at consumer (gcd_axis coll)); cbn in Hrole;
      try discriminate; reflexivity.
Qed.

Theorem can_fuse_monoid_ring_sound : forall W dists p2p step,
  can_fuse_monoid_ring W dists p2p step = true ->
  2 <= W /\
  1 <= gcd_num_chunks p2p /\
  gcd_out_buf p2p = cts_in_buf step /\
  cts_out_buf step <> cts_in_buf step /\
  cts_out_buf step <> gcd_in_buf p2p /\
  cts_rank step = length (cts_axis_roles step) /\
  gcd_axis p2p < length (cts_axis_roles step) /\
  coll_dist_okb dists p2p = true /\
  local_buf_okb dists (cts_out_buf step) = true /\
  (gcd_kind p2p = CollP2PExchange \/ gcd_kind p2p = CollRingAttentionKV) /\
  axis_role_at step (gcd_axis p2p) = AxisOnlineMonoid true.
Proof.
  intros W dists p2p step Hok.
  unfold can_fuse_monoid_ring in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[[[[[[[[HW Hch] Hbuf] Hnoalias_in] Hnoalias_p2p] Hrank] Hax] Hdist] Hloc] Hkind] Hrole].
  apply Nat.leb_le in HW.
  apply Nat.leb_le in Hch.
  apply Nat.eqb_eq in Hbuf.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hnoalias_in.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hnoalias_p2p.
  apply Nat.eqb_eq in Hrank.
  apply Nat.ltb_lt in Hax.
  repeat split; try assumption.
  - destruct (gcd_kind p2p); cbn in Hkind; try discriminate.
    + right; reflexivity.
    + left; reflexivity.
  - destruct (axis_role_at step (gcd_axis p2p)) as [| |[]|]; cbn in Hrole;
      try discriminate; reflexivity.
Qed.

(** ** 4. Polymorphic Algebraic Value-Preservation Theorems (0 Axioms) *)

(** *** 4.1 Producer Pipeline ([AxisIndependent]) — Bit-Exact Equivalence *)

Theorem generic_producer_pipe_independent_value_sound :
  forall (A B C : Type)
    (f_full : list A -> list B)
    (f_tile : list A -> list B)
    (coll_full : list B -> C)
    (coll_stream : list (list B) -> C)
    (chunks : list (list A)),
    f_full (concat chunks) = concat (map f_tile chunks) ->
    (forall bs, coll_stream bs = coll_full (concat bs)) ->
    coll_stream (map f_tile chunks) = coll_full (f_full (concat chunks)).
Proof.
  intros A B C f_full f_tile coll_full coll_stream chunks Hind Hcoll.
  rewrite Hcoll, Hind. reflexivity.
Qed.

(** Multi-rank AllGather instantiation of [AxisIndependent] producer pipelining. *)
Definition allgather_from_full {B : Type} (W : nat)
    (rank_full : nat -> list B) : list B :=
  concat (map rank_full (seq 0 W)).

Definition allgather_from_chunks {B : Type} (W : nat)
    (rank_chunks : nat -> list (list B)) : list B :=
  concat (map (fun r => concat (rank_chunks r)) (seq 0 W)).

Theorem generic_producer_pipe_allgather_value_sound :
  forall (A B : Type) (W : nat)
    (f_full : list A -> list B)
    (f_tile : list A -> list B)
    (rank_chunks : nat -> list (list A)),
    (forall r, r < W ->
       f_full (concat (rank_chunks r)) = concat (map f_tile (rank_chunks r))) ->
    allgather_from_chunks W (fun r => map f_tile (rank_chunks r)) =
    allgather_from_full W (fun r => f_full (concat (rank_chunks r))).
Proof.
  intros A B W f_full f_tile rank_chunks Hind.
  unfold allgather_from_chunks, allgather_from_full.
  f_equal. apply map_ext_in. intros r Hin.
  apply in_seq in Hin. symmetry. apply Hind. lia.
Qed.

(** *** 4.2 Producer Pipeline ([AxisHomomorphic]) — Commutative Monoid Soundness *)

(** Note: For exact commutative monoids (integers, exact reals, [GfMax],
    [GfMin]), tile-wise reduction and chunk-rank reduction interchange are
    bit-exact. For finite-precision floating-point [GfSum], the rounding
    deviation relative to exact summation is bounded by the standard
    [(W - 1) * u] envelope in [Kcert.Analyses.collective.CollectiveFloatBounds]. *)

Fixpoint zip_with_op {M : Type} (op : M -> M -> M) (id : M)
    (xs ys : list M) : list M :=
  match xs with
  | [] => map (op id) ys
  | x :: xs' =>
      match ys with
      | [] => op x id :: zip_with_op op id xs' []
      | y :: ys' => op x y :: zip_with_op op id xs' ys'
      end
  end.

Lemma zip_with_op_length : forall {M : Type} (op : M -> M -> M) (id : M) xs ys,
  length (zip_with_op op id xs ys) = Nat.max (length xs) (length ys).
Proof.
  intros M op id xs. induction xs as [|x xs IH]; intros [|y ys]; cbn.
  - reflexivity.
  - rewrite length_map. reflexivity.
  - rewrite IH. cbn. lia.
  - rewrite IH. reflexivity.
Qed.

Lemma zip_with_op_app : forall {M : Type} (op : M -> M -> M) (id : M)
    xs1 xs2 ys1 ys2,
  length xs1 = length ys1 ->
  zip_with_op op id (xs1 ++ xs2) (ys1 ++ ys2) =
  zip_with_op op id xs1 ys1 ++ zip_with_op op id xs2 ys2.
Proof.
  intros M op id xs1. induction xs1 as [|x xs1 IH]; intros xs2 [|y ys1] ys2 Hlen;
    cbn in *; try lia; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

Lemma zip_with_op_concat_map : forall {M : Type} (op : M -> M -> M) (id : M)
    (len : nat) (tiles : list nat) (f g : nat -> list M),
  (forall t, In t tiles -> length (f t) = len) ->
  (forall t, In t tiles -> length (g t) = len) ->
  zip_with_op op id (concat (map f tiles)) (concat (map g tiles)) =
  concat (map (fun t => zip_with_op op id (f t) (g t)) tiles).
Proof.
  intros M op id len tiles.
  induction tiles as [|t ts IH]; intros f g Hf Hg; [reflexivity |].
  cbn [map concat].
  rewrite zip_with_op_app.
  - f_equal. apply IH.
    + intros t' Ht'. apply Hf. right; exact Ht'.
    + intros t' Ht'. apply Hg. right; exact Ht'.
  - rewrite Hf, Hg; [reflexivity | left; reflexivity | left; reflexivity].
Qed.

Lemma repeat_mul_concat : forall {M : Type} (x : M) (T len : nat),
  repeat x (T * len) = concat (map (fun _ => repeat x len) (seq 0 T)).
Proof.
  intros M x T len.
  assert (Hgen : forall start,
    repeat x (T * len) = concat (map (fun _ => repeat x len) (seq start T))).
  { induction T as [|T IH]; intro start; [reflexivity |].
    cbn [Nat.mul seq map concat].
    rewrite repeat_app. f_equal. apply IH. }
  apply Hgen.
Qed.

Definition reduce_vec_ranks {M : Type} (op : M -> M -> M) (id : M)
    (W len : nat) (rank_vec : nat -> list M) : list M :=
  fold_left (fun acc r => zip_with_op op id acc (rank_vec r))
            (seq 0 W) (repeat id len).

Lemma fold_left_zip_concat : forall {M : Type} (op : M -> M -> M) (id : M)
    (tile_len : nat) (ranks tiles : list nat)
    (f_r : nat -> nat -> list M) (init : nat -> list M),
  (forall t, In t tiles -> length (init t) = tile_len) ->
  (forall r t, In r ranks -> In t tiles -> length (f_r r t) = tile_len) ->
  fold_left
    (fun acc r => zip_with_op op id acc (concat (map (f_r r) tiles)))
    ranks (concat (map init tiles)) =
  concat (map (fun t =>
    fold_left (fun acc r => zip_with_op op id acc (f_r r t)) ranks (init t))
    tiles).
Proof.
  intros M op id tile_len ranks.
  induction ranks as [|r rs IH]; intros tiles f_r init Hinit Hfr.
  - reflexivity.
  - cbn [fold_left].
    rewrite (zip_with_op_concat_map op id tile_len tiles init (f_r r)).
    + apply IH.
      * intros t Ht. rewrite zip_with_op_length, Hinit, Hfr;
          [lia | left; reflexivity | exact Ht | exact Ht].
      * intros r' t Hr' Ht. apply Hfr; [right; exact Hr' | exact Ht].
    + exact Hinit.
    + intros t Ht. apply Hfr; [left; reflexivity | exact Ht].
Qed.

(** Tile-wise reduction as tiles are produced equals reducing full outputs
    across all [W] ranks (also establishing commutative-monoid rank-vs-chunk
    interchange below). *)
Lemma fold_left_monoid_shift : forall {M : Type} (op : M -> M -> M) (id : M)
    (op_assoc : forall x y z, op (op x y) z = op x (op y z))
    (op_id_l : forall x, op id x = x)
    (op_id_r : forall x, op x id = x)
    (xs : list M) (a : M),
  fold_left op xs a = op a (fold_left op xs id).
Proof.
  intros M op id op_assoc op_id_l op_id_r xs.
  induction xs as [|x xs IH]; intro a; cbn [fold_left].
  - symmetry. apply op_id_r.
  - rewrite IH. rewrite (IH (op id x)).
    rewrite op_id_l, op_assoc. reflexivity.
Qed.

Lemma fold_left_monoid_op_distrib : forall {M : Type} (op : M -> M -> M) (id : M)
    (op_assoc : forall x y z, op (op x y) z = op x (op y z))
    (op_comm : forall x y, op x y = op y x)
    (op_id_l : forall x, op id x = x)
    (op_id_r : forall x, op x id = x)
    (A : Type) (xs : list A) (f g : A -> M),
  fold_left op (map (fun x => op (f x) (g x)) xs) id =
  op (fold_left op (map f xs) id) (fold_left op (map g xs) id).
Proof.
  intros M op id op_assoc op_comm op_id_l op_id_r A xs f g.
  induction xs as [|x xs IH]; cbn [map fold_left].
  - symmetry. apply op_id_l.
  - rewrite !op_id_l.
    rewrite (fold_left_monoid_shift op id op_assoc op_id_l op_id_r _ (op (f x) (g x))).
    rewrite (fold_left_monoid_shift op id op_assoc op_id_l op_id_r _ (f x)).
    rewrite (fold_left_monoid_shift op id op_assoc op_id_l op_id_r _ (g x)).
    rewrite IH.
    rewrite !op_assoc. f_equal.
    rewrite <- op_assoc, (op_comm (g x) (fold_left op (map f xs) id)), op_assoc.
    reflexivity.
Qed.

Lemma fold_left_monoid_interchange : forall {M : Type} (op : M -> M -> M) (id : M)
    (op_assoc : forall x y z, op (op x y) z = op x (op y z))
    (op_comm : forall x y, op x y = op y x)
    (op_id_l : forall x, op id x = x)
    (op_id_r : forall x, op x id = x)
    (A B : Type) (xs : list A) (ys : list B) (f : A -> B -> M),
  fold_left op (map (fun x => fold_left op (map (fun y => f x y) ys) id) xs) id =
  fold_left op (map (fun y => fold_left op (map (fun x => f x y) xs) id) ys) id.
Proof.
  intros M op id op_assoc op_comm op_id_l op_id_r A B xs.
  induction xs as [|x xs IH]; intros ys f; cbn [map fold_left].
  - induction ys as [|y ys' IHy]; cbn [map fold_left]; [reflexivity |].
    rewrite op_id_l. exact IHy.
  - rewrite op_id_l.
    rewrite (fold_left_monoid_shift op id op_assoc op_id_l op_id_r).
    rewrite IH.
    rewrite <- (fold_left_monoid_op_distrib op id op_assoc op_comm op_id_l op_id_r
                  B ys (fun y => f x y)
                  (fun y => fold_left op (map (fun x0 => f x0 y) xs) id)).
    f_equal. apply map_ext. intro y.
    rewrite op_id_l.
    symmetry. apply (fold_left_monoid_shift op id op_assoc op_id_l op_id_r).
Qed.

Theorem generic_producer_pipe_homomorphic_value_sound :
  forall {M : Type} (op : M -> M -> M) (id : M)
    (op_assoc : forall x y z, op (op x y) z = op x (op y z))
    (op_comm : forall x y, op x y = op y x)
    (op_id_l : forall x, op id x = x)
    (op_id_r : forall x, op x id = x)
    (W T tile_len : nat)
    (f_tile : nat -> nat -> list M)
    (f_chunk : nat -> nat -> M),
    (forall r t, r < W -> t < T -> length (f_tile r t) = tile_len) ->
    (* 1. Spatial tile-streaming reduction equals full-output reduction across W ranks *)
    concat (map (fun t => reduce_vec_ranks op id W tile_len (fun r => f_tile r t))
                (seq 0 T)) =
    reduce_vec_ranks op id W (T * tile_len)
      (fun r => concat (map (fun t => f_tile r t) (seq 0 T))) /\
    (* 2. Homomorphic contraction across chunks and W ranks commutes arbitrarily *)
    fold_left op
      (map (fun t => fold_left op (map (fun r => f_chunk r t) (seq 0 W)) id) (seq 0 T)) id =
    fold_left op
      (map (fun r => fold_left op (map (fun t => f_chunk r t) (seq 0 T)) id) (seq 0 W)) id.
Proof.
  intros M op id op_assoc op_comm op_id_l op_id_r W T tile_len f_tile f_chunk Hlen.
  split.
  - unfold reduce_vec_ranks.
    rewrite (repeat_mul_concat id T tile_len).
    symmetry.
    apply (fold_left_zip_concat op id tile_len (seq 0 W) (seq 0 T) f_tile
             (fun _ => repeat id tile_len)).
    + intros t _. apply repeat_length.
    + intros r t Hr Ht. apply in_seq in Hr. apply in_seq in Ht.
      apply Hlen; lia.
  - apply (fold_left_monoid_interchange op id op_assoc op_comm op_id_l op_id_r
             nat nat (seq 0 T) (seq 0 W) (fun t r => f_chunk r t)).
Qed.

(** *** 4.3 Consumer Pipeline ([AxisIndependent]) — Bit-Exact Equivalence *)

Theorem generic_consumer_pipe_value_sound :
  forall (A B : Type)
    (g_full : list A -> list B)
    (g_tile : list A -> list B)
    (shards : list (list A))
    (out_shards : list (list B)),
    g_full (concat shards) = concat (map g_tile shards) ->
    length out_shards = length shards ->
    (forall s, s < length shards ->
       nth s out_shards [] = g_tile (nth s shards [])) ->
    concat out_shards = g_full (concat shards).
Proof.
  intros A B g_full g_tile shards out_shards Hind Hlen Hslot.
  rewrite Hind. f_equal.
  eapply nth_ext with (d := []) (d' := []).
  - rewrite length_map. exact Hlen.
  - intros s Hs.
    rewrite Hlen in Hs.
    rewrite (Hslot s Hs).
    rewrite nth_indep with (d' := g_tile []) by (rewrite length_map; exact Hs).
    rewrite (map_nth g_tile shards [] s).
    reflexivity.
Qed.

(** Concrete local-first cyclic arrival execution: rank [r] computes its local
    shard [r] first, then each remote shard [(r + step) mod W] as it arrives,
    storing each computed tile at output slot [s]. *)
Definition place_consumer_shards {A B : Type} (g_tile : list A -> list B)
    (shards : list (list A)) : list (list B) :=
  map (fun s => g_tile (nth s shards [])) (seq 0 (length shards)).

Theorem generic_consumer_pipe_local_first_sound :
  forall (A B : Type) (r : nat)
    (g_full : list A -> list B)
    (g_tile : list A -> list B)
    (shards : list (list A)),
    r < length shards ->
    g_full (concat shards) = concat (map g_tile shards) ->
    nth r (place_consumer_shards g_tile shards) [] = g_tile (nth r shards []) /\
    concat (place_consumer_shards g_tile shards) = g_full (concat shards).
Proof.
  intros A B r g_full g_tile shards Hr Hind.
  assert (Hslot : forall s, s < length shards ->
    nth s (place_consumer_shards g_tile shards) [] = g_tile (nth s shards [])).
  { intros s Hs. unfold place_consumer_shards.
    rewrite nth_indep with (d' := (fun k => g_tile (nth k shards [])) 0)
      by (rewrite length_map, length_seq; exact Hs).
    rewrite (map_nth (fun k => g_tile (nth k shards []))).
    rewrite seq_nth by exact Hs. reflexivity. }
  split.
  - apply Hslot. exact Hr.
  - eapply generic_consumer_pipe_value_sound; [exact Hind | | exact Hslot].
    unfold place_consumer_shards. rewrite length_map, length_seq. reflexivity.
Qed.

(** *** 4.4 Commutative Monoid Ring Rotation — Bit-Exact Equivalence *)

Definition ring_rotate {M : Type} (r : nat) (xs : list M) : list M :=
  skipn r xs ++ firstn r xs.

Theorem generic_monoid_ring_value_sound :
  forall {M : Type} (op : M -> M -> M) (id : M)
    (op_assoc : forall x y z, op (op x y) z = op x (op y z))
    (op_comm : forall x y, op x y = op y x)
    (op_id_l : forall x, op id x = x)
    (op_id_r : forall x, op x id = x)
    (r : nat) (xs : list M),
    fold_left op (ring_rotate r xs) id = fold_left op xs id.
Proof.
  intros M op id op_assoc op_comm op_id_l op_id_r r xs.
  unfold ring_rotate.
  rewrite fold_left_app.
  rewrite (fold_left_monoid_shift op id op_assoc op_id_l op_id_r
             (firstn r xs) (fold_left op (skipn r xs) id)).
  rewrite op_comm.
  rewrite <- (fold_left_monoid_shift op id op_assoc op_id_l op_id_r
                (skipn r xs) (fold_left op (firstn r xs) id)).
  rewrite <- fold_left_app.
  rewrite firstn_skipn.
  reflexivity.
Qed.

(** Counterexample demonstrating why non-commutative monoids (e.g., list
    concatenation / linear recurrence state composition) are NOT invariant
    under cyclic ring rotation: *)
Theorem neg_non_commutative_ring_rotation_changes_value :
  fold_left (@app nat) (ring_rotate 1 [[1]; [2]]) [] <>
  fold_left (@app nat) [[1]; [2]] [].
Proof.
  cbn. discriminate.
Qed.

(** ** 5. Executable Negative & Positive Controls ([vm_compute]) *)

Definition gf_example_dists : list buffer_distribution :=
  [ DistReplicated;              (* 0: input / replicated tensor *)
    DistPartialSum;              (* 1: partial sum tensor *)
    DistSharded 0%nat 1024%Z;    (* 2: sharded on axis 0 *)
    DistSharded 1%nat 1024%Z;    (* 3: sharded on axis 1 *)
    DistReplicated               (* 4: replicated output *)
  ].

(** Negative Control 1: [RMSNorm] ([AxisCoupled] on hidden dim 1) |>
    [ReduceScatter] on hidden dim 1 MUST be rejected. *)
Definition gf_rmsnorm_coupled : compute_tile_sig :=
  {| cts_stage_id := "rmsnorm_hidden"%string;
     cts_rank := 2;
     cts_axis_roles := [AxisIndependent; AxisCoupled];
     cts_supports_in_kernel := true;
     cts_region_tag := RcIdentity;
     cts_in_buf := 0;
     cts_out_buf := 1 |}.

Definition gf_rs_hidden : generic_coll_desc :=
  {| gcd_id := "rs_hidden"%string;
     gcd_kind := CollReduceScatter;
     gcd_axis := 1;
     gcd_rop := GfSum;
     gcd_num_chunks := 4;
     gcd_in_buf := 1;
     gcd_out_buf := 3 |}.

Theorem gf_neg_coupled_axis_producer :
  can_fuse_producer_pipe 8 gf_example_dists gf_rmsnorm_coupled gf_rs_hidden
    ModeInKernelRegion = false /\
  can_fuse_producer_pipe 8 gf_example_dists gf_rmsnorm_coupled gf_rs_hidden
    ModeDualStreamChunk = false.
Proof.
  vm_compute; split; reflexivity.
Qed.

(** Negative Control 2: [AllGather] on K-dim (axis 1) |> [GEMM]
    ([AxisHomomorphic GfSum] / [AxisCoupled] on K-dim, NOT [AxisIndependent])
    MUST be rejected. *)
Definition gf_ag_kdim : generic_coll_desc :=
  {| gcd_id := "ag_kdim"%string;
     gcd_kind := CollAllGather;
     gcd_axis := 1;
     gcd_rop := GfSum;
     gcd_num_chunks := 4;
     gcd_in_buf := 3;
     gcd_out_buf := 0 |}.

Definition gf_gemm_kdim_hom : compute_tile_sig :=
  {| cts_stage_id := "gemm_kdim_hom"%string;
     cts_rank := 2;
     cts_axis_roles := [AxisIndependent; AxisHomomorphic GfSum];
     cts_supports_in_kernel := false;
     cts_region_tag := RcIdentity;
     cts_in_buf := 0;
     cts_out_buf := 4 |}.

Definition gf_gemm_kdim_coupled : compute_tile_sig :=
  {| cts_stage_id := "gemm_kdim_coupled"%string;
     cts_rank := 2;
     cts_axis_roles := [AxisIndependent; AxisCoupled];
     cts_supports_in_kernel := false;
     cts_region_tag := RcIdentity;
     cts_in_buf := 0;
     cts_out_buf := 4 |}.

Theorem gf_neg_coupled_axis_consumer :
  can_fuse_consumer_pipe 8 gf_example_dists gf_ag_kdim gf_gemm_kdim_hom
    ModeDualStreamChunk = false /\
  can_fuse_consumer_pipe 8 gf_example_dists gf_ag_kdim gf_gemm_kdim_coupled
    ModeDualStreamChunk = false.
Proof.
  vm_compute; split; reflexivity.
Qed.

(** Negative Control 3: [AxisHomomorphic GfSum] |> [AllReduce GfMax]
    (mismatched reduction operator) MUST be rejected. *)
Definition gf_gemm_row_sum : compute_tile_sig :=
  {| cts_stage_id := "gemm_row_sum"%string;
     cts_rank := 2;
     cts_axis_roles := [AxisIndependent; AxisHomomorphic GfSum];
     cts_supports_in_kernel := true;
     cts_region_tag := RcAffineScaleBias;
     cts_in_buf := 0;
     cts_out_buf := 1 |}.

Definition gf_ar_max : generic_coll_desc :=
  {| gcd_id := "ar_max"%string;
     gcd_kind := CollAllReduce;
     gcd_axis := 1;
     gcd_rop := GfMax;
     gcd_num_chunks := 4;
     gcd_in_buf := 1;
     gcd_out_buf := 4 |}.

Theorem gf_neg_mismatched_hom_op :
  can_fuse_producer_pipe 8 gf_example_dists gf_gemm_row_sum gf_ar_max
    ModeInKernelRegion = false /\
  can_fuse_producer_pipe 8 gf_example_dists gf_gemm_row_sum gf_ar_max
    ModeDualStreamChunk = false.
Proof.
  vm_compute; split; reflexivity.
Qed.

(** Negative Control 4: [P2PExchange] |> [AxisOnlineMonoid false]
    (associative non-commutative scan like DeltaNet/RNN) MUST be rejected. *)
Definition gf_p2p_ring : generic_coll_desc :=
  {| gcd_id := "p2p_kv_ring"%string;
     gcd_kind := CollP2PExchange;
     gcd_axis := 1;
     gcd_rop := GfSum;
     gcd_num_chunks := 8;
     gcd_in_buf := 3;
     gcd_out_buf := 3 |}.

Definition gf_deltanet_noncomm_scan : compute_tile_sig :=
  {| cts_stage_id := "deltanet_scan"%string;
     cts_rank := 2;
     cts_axis_roles := [AxisIndependent; AxisOnlineMonoid false];
     cts_supports_in_kernel := false;
     cts_region_tag := RcIdentity;
     cts_in_buf := 3;
     cts_out_buf := 4 |}.

Theorem gf_neg_non_commutative_monoid_ring :
  can_fuse_monoid_ring 8 gf_example_dists gf_p2p_ring
    gf_deltanet_noncomm_scan = false.
Proof.
  vm_compute; reflexivity.
Qed.

(** Positive Controls: valid producer pipe, consumer pipe, and commutative
    online monoid ring (Ring Attention softmax) all fuse cleanly. *)
Definition gf_ar_sum : generic_coll_desc :=
  {| gcd_id := "ar_sum"%string;
     gcd_kind := CollAllReduce;
     gcd_axis := 1;
     gcd_rop := GfSum;
     gcd_num_chunks := 4;
     gcd_in_buf := 1;
     gcd_out_buf := 4 |}.

Definition gf_ag_batch : generic_coll_desc :=
  {| gcd_id := "ag_batch"%string;
     gcd_kind := CollAllGather;
     gcd_axis := 0;
     gcd_rop := GfSum;
     gcd_num_chunks := 4;
     gcd_in_buf := 2;
     gcd_out_buf := 0 |}.

Definition gf_ring_attn_step : compute_tile_sig :=
  {| cts_stage_id := "ring_attn_online_softmax"%string;
     cts_rank := 2;
     cts_axis_roles := [AxisIndependent; AxisOnlineMonoid true];
     cts_supports_in_kernel := false;
     cts_region_tag := RcIdentity;
     cts_in_buf := 3;
     cts_out_buf := 4 |}.

Theorem gf_pos_valid_fusions_accepted :
  can_fuse_producer_pipe 8 gf_example_dists gf_gemm_row_sum gf_ar_sum
    ModeInKernelRegion = true /\
  can_fuse_consumer_pipe 8 gf_example_dists gf_ag_batch gf_gemm_kdim_hom
    ModeDualStreamChunk = true /\
  can_fuse_monoid_ring 8 gf_example_dists gf_p2p_ring
    gf_ring_attn_step = true.
Proof.
  vm_compute; repeat split; reflexivity.
Qed.

(** ** 6. Subgraph Splicing Soundness *)

(** Splice a fused interior region [mid] between unfused prefix [pre] and
    unfused suffix [suf] of an enclosing graph/pipeline. *)
Definition splice_fused_region (W : nat) (dists : list buffer_distribution)
    (pre mid suf : list generic_stage) : list fused_generic_stage :=
  map FgsUnfused pre ++ fuse_generic_stages W dists mid ++ map FgsUnfused suf.

(** Multi-segment subgraph splicing: fuse every [(true, seg)] segment while
    preserving every [(false, seg)] segment unfused. *)
Definition splice_fused_regions (W : nat) (dists : list buffer_distribution)
    (segments : list (bool * list generic_stage)%type) : list fused_generic_stage :=
  concat
    (map (fun seg : (bool * list generic_stage)%type =>
       if fst seg
       then fuse_generic_stages W dists (snd seg)
       else map FgsUnfused (snd seg))
     segments).

Lemma unfuse_generic_stages_app : forall fs1 fs2,
  unfuse_generic_stages (fs1 ++ fs2) =
  unfuse_generic_stages fs1 ++ unfuse_generic_stages fs2.
Proof.
  intros fs1 fs2. unfold unfuse_generic_stages.
  rewrite map_app, concat_app. reflexivity.
Qed.

Lemma unfuse_generic_stages_map_unfused : forall stages,
  unfuse_generic_stages (map FgsUnfused stages) = stages.
Proof.
  induction stages as [|s rest IH]; [reflexivity |].
  cbn [map]. rewrite unfuse_generic_stages_cons.
  cbn [unfuse_generic_stage app]. f_equal. exact IH.
Qed.

Lemma generic_fusion_plan_ok_app : forall W dists fs1 fs2,
  generic_fusion_plan_ok W dists (fs1 ++ fs2) =
  generic_fusion_plan_ok W dists fs1 && generic_fusion_plan_ok W dists fs2.
Proof.
  intros W dists fs1 fs2. unfold generic_fusion_plan_ok.
  apply forallb_app.
Qed.

Lemma generic_fusion_plan_ok_map_unfused : forall W dists stages,
  generic_fusion_plan_ok W dists (map FgsUnfused stages) = true.
Proof.
  intros W dists stages. unfold generic_fusion_plan_ok.
  apply forallb_forall. intros fs Hin.
  apply in_map_iff in Hin as [s [<- _]]. reflexivity.
Qed.

Theorem splice_fused_region_unfuse_roundtrip :
  forall W dists pre mid suf,
    unfuse_generic_stages (splice_fused_region W dists pre mid suf) =
    pre ++ mid ++ suf.
Proof.
  intros W dists pre mid suf.
  unfold splice_fused_region.
  rewrite !unfuse_generic_stages_app,
          !unfuse_generic_stages_map_unfused,
          fuse_generic_unfuse_roundtrip.
  reflexivity.
Qed.

Theorem splice_fused_region_plan_ok :
  forall W dists pre mid suf,
    generic_fusion_plan_ok W dists (splice_fused_region W dists pre mid suf) = true.
Proof.
  intros W dists pre mid suf.
  unfold splice_fused_region.
  rewrite !generic_fusion_plan_ok_app,
          !generic_fusion_plan_ok_map_unfused.
  change (generic_fusion_plan_ok W dists (fuse_generic_stages W dists mid))
    with (generic_fusion_ok W dists mid).
  rewrite generic_fusion_ok_always_true.
  reflexivity.
Qed.

Theorem splice_fused_regions_unfuse_roundtrip :
  forall W dists segments,
    unfuse_generic_stages (splice_fused_regions W dists segments) =
    concat (map snd segments).
Proof.
  intros W dists segments.
  induction segments as [|[flag seg] rest IH]; [reflexivity |].
  unfold splice_fused_regions in *.
  cbn [map concat fst snd].
  rewrite unfuse_generic_stages_app, IH.
  f_equal. destruct flag.
  - apply fuse_generic_unfuse_roundtrip.
  - apply unfuse_generic_stages_map_unfused.
Qed.

Theorem splice_fused_regions_plan_ok :
  forall W dists segments,
    generic_fusion_plan_ok W dists (splice_fused_regions W dists segments) = true.
Proof.
  intros W dists segments.
  induction segments as [|[flag seg] rest IH]; [reflexivity |].
  unfold splice_fused_regions in *.
  cbn [map concat fst snd].
  rewrite generic_fusion_plan_ok_app, IH.
  destruct flag.
  - change (generic_fusion_plan_ok W dists (fuse_generic_stages W dists seg))
      with (generic_fusion_ok W dists seg).
    rewrite generic_fusion_ok_always_true. reflexivity.
  - rewrite generic_fusion_plan_ok_map_unfused. reflexivity.
Qed.

Lemma fold_left_fstep_eq_unfuse :
  forall (St : Type) (W : nat) (dists : list buffer_distribution)
    (step : St -> generic_stage -> St)
    (fstep : St -> fused_generic_stage -> St)
    (fstages : list fused_generic_stage) (init : St),
    generic_fusion_plan_ok W dists fstages = true ->
    (forall st fs,
       fused_generic_stage_ok W dists fs = true ->
       fstep st fs = fold_left step (unfuse_generic_stage fs) st) ->
    fold_left fstep fstages init =
    fold_left step (unfuse_generic_stages fstages) init.
Proof.
  intros St W dists step fstep fstages.
  induction fstages as [|fs rest IH]; intros init Hok Hlocal; [reflexivity |].
  unfold generic_fusion_plan_ok in Hok.
  cbn [forallb] in Hok.
  apply Bool.andb_true_iff in Hok as [Hfs Hrest].
  rewrite unfuse_generic_stages_cons, fold_left_app.
  cbn [fold_left].
  rewrite Hlocal by exact Hfs.
  apply IH; [exact Hrest | exact Hlocal].
Qed.

(** Single-region subgraph splicing semantic congruence: replacing [mid] by
    [fuse_generic_stages W dists mid] inside [pre ++ mid ++ suf] preserves the
    end-to-end state transition for any locally sound fused-stage semantics. *)
Theorem splice_fused_region_semantic_congruence :
  forall (St : Type) (W : nat) (dists : list buffer_distribution)
    (step : St -> generic_stage -> St)
    (fstep : St -> fused_generic_stage -> St)
    (pre mid suf : list generic_stage) (init : St),
    (forall st fs,
       fused_generic_stage_ok W dists fs = true ->
       fstep st fs = fold_left step (unfuse_generic_stage fs) st) ->
    fold_left fstep (splice_fused_region W dists pre mid suf) init =
    fold_left step (pre ++ mid ++ suf) init.
Proof.
  intros St W dists step fstep pre mid suf init Hlocal.
  rewrite (fold_left_fstep_eq_unfuse St W dists step fstep
             (splice_fused_region W dists pre mid suf) init
             (splice_fused_region_plan_ok W dists pre mid suf) Hlocal).
  rewrite splice_fused_region_unfuse_roundtrip.
  reflexivity.
Qed.

(** Multi-segment subgraph splicing semantic congruence: fusing any subset of
    contiguous segments while keeping all remaining segments unfused preserves
    the exact end-to-end graph state transition. *)
Theorem splice_fused_regions_semantic_congruence :
  forall (St : Type) (W : nat) (dists : list buffer_distribution)
    (step : St -> generic_stage -> St)
    (fstep : St -> fused_generic_stage -> St)
    (segments : list (bool * list generic_stage)%type) (init : St),
    (forall st fs,
       fused_generic_stage_ok W dists fs = true ->
       fstep st fs = fold_left step (unfuse_generic_stage fs) st) ->
    fold_left fstep (splice_fused_regions W dists segments) init =
    fold_left step (concat (map snd segments)) init.
Proof.
  intros St W dists step fstep segments init Hlocal.
  rewrite (fold_left_fstep_eq_unfuse St W dists step fstep
             (splice_fused_regions W dists segments) init
             (splice_fused_regions_plan_ok W dists segments) Hlocal).
  rewrite splice_fused_regions_unfuse_roundtrip.
  reflexivity.
Qed.
