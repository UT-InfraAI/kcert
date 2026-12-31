(** * [pipeline.online_attention]: three-stage attention rewritten as tiled online attention.
    A target-agnostic pipeline numerical source pass. Its source is the plain three-stage
    attention [three-stage-attention/v1] (max, sum of exp + reciprocal + normalized weights,
    then ordered FMA PV contraction) over [q_rows] query rows, [kv_len] key/value positions,
    [head_dim] value channels, [q_heads] query heads, and [kv_heads] key/value heads (with
    GQA group size [q_heads / kv_heads]), under either declared exponential
    ([fp32-exp-approx/v1] or [fp32-exp-software/v2]) and optional causal masking.

    Its candidate is tiled online attention [tiled-online-attention/v1] (OnlineAttention.v)
    with uniform KV tile width [tile_kv] (clamped on the final partial tile and, when causal,
    either on each query row's live prefix [live = min(kv_len, q + 1)] or via fixed uniform
    [tile_kv] diagonal-clamped / full-KV [-inf]-masked tiles). Both forms are bounded against
    the exact real attention mean under [fp32-online-attention/v1], with no bounded logit-span
    restriction and arbitrary integer value radius [value_radius >= 1].

    Scope boundary: this module is a Rocq-only target-agnostic numerical decision procedure
    and refinement proof library ([online_attention_validate], [online_attention_validate_sound],
    [online_attention_pass_refines], [online_attention_causal_masked_pass_refines]) cataloged
    in [PipelinePassCatalog.v]. Unlike [OnlineSoftmaxRegisteredPass.v] (whose validator is
    consumed by the Layer-7 GPU kernel emitter [OnlineSoftmaxKernel.v] and exposed in
    [source_core] under the subgraph lowering [attention.online_softmax]),
    [pipeline.online_attention] is not extracted in [Export.v] or wired into [source_core] /
    [kcert]; runtime attention lowering is handled by [attention.fused_online_sdpa] on GPU
    and [tile.compile] on Trainium/TPU. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz Strings.String Bool.Bool.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail
 ThreePass RescaledSignedSum OnlineAttention.
From Kcert.Numerics.registry Require Import OnlineSoftmaxRegisteredPass.
Open Scope Z_scope.

Definition online_attention_entry_name : string := "pipeline.online_attention".
Definition online_attention_entry_version : nat := 1.
Definition online_attention_policy_name : string := "fp32-online-attention/v1".
Definition online_attention_source_algorithm : string := "three-stage-attention/v1".
Definition online_attention_candidate_algorithm : string := "tiled-online-attention/v1".

Record online_attention_request := {
  oa_req_exp : online_softmax_exp;
  oa_req_q_rows : Z;
  oa_req_kv_len : Z;
  oa_req_tile_kv : Z;
  oa_req_head_dim : Z;
  oa_req_q_heads : Z;
  oa_req_kv_heads : Z;
  oa_req_causal : bool;
  oa_req_value_radius : Z
}.

Inductive online_attention_refusal :=
  | OARefusedDims
  | OARefusedHeads
  | OARefusedTileKv
  | OARefusedValueRadius
  | OARefusedWidthBound
  | OARefusedOnlineLoad
  | OARefusedOverflow.

Definition online_attention_refusal_name (r : online_attention_refusal) : string :=
  match r with
  | OARefusedDims => "dims"
  | OARefusedHeads => "heads"
  | OARefusedTileKv => "tile-kv"
  | OARefusedValueRadius => "value-radius"
  | OARefusedWidthBound => "width-bound"
  | OARefusedOnlineLoad => "online-load"
  | OARefusedOverflow => "overflow"
  end.

Record online_attention_plan := {
  oa_plan_q_rows : nat;
  oa_plan_kv_len : nat;
  oa_plan_tile_kv : nat;
  oa_plan_tiles : nat;
  oa_plan_head_dim : nat;
  oa_plan_q_heads : nat;
  oa_plan_kv_heads : nat;
  oa_plan_gqa_group : nat;
  oa_plan_causal : bool;
  oa_plan_value_radius : Z;
  oa_plan_kappa : nat
}.

Inductive online_attention_verdict :=
  | OAAccepted (plan : online_attention_plan)
  | OARefused (reason : online_attention_refusal).

(** ** Decidable integer checks *)
(** Exact integer limit for [policy_overflow = 2^127]. *)
Definition oa_overflow_limit : Z := 170141183460469231731687303715884105728.

(** Integer check for [oa_online_load eps tiles kv_len <= 1/8], using
    [fp32_u = 2^-24], [exp_sub_abs eps + policy_tiny <= (3/8) * fp32_u],
    [policy_exp_relative = 16 * fp32_u], and [software_exp_relative = 1/10000]. *)
Definition oa_online_load_ok (e : online_softmax_exp) (tiles kv_len : Z) : bool :=
  match e with
  | DeclaredExpApprox =>
      128 * tiles + 8 * (tiles + kv_len) + 3 * tiles * (1 + kv_len) <=? 16777216
  | DeclaredExpSoftware =>
      16777216 * tiles + 1250 * (8 * (tiles + kv_len) + 3 * tiles * (1 + kv_len)) <=? 1250 * 16777216
  end.

Definition oa_overflow_ok (kv_len radius : Z) : bool :=
  8 * kv_len * radius <=? oa_overflow_limit.

Definition online_attention_validate (q : online_attention_request) : online_attention_verdict :=
  let q_rows := oa_req_q_rows q in
  let kv_len := oa_req_kv_len q in
  let tile_kv := oa_req_tile_kv q in
  let head_dim := oa_req_head_dim q in
  let q_heads := oa_req_q_heads q in
  let kv_heads := oa_req_kv_heads q in
  let radius := oa_req_value_radius q in
  if negb ((1 <=? q_rows) && (1 <=? kv_len) && (1 <=? head_dim)) then OARefused OARefusedDims
  else if negb ((1 <=? q_heads) && (1 <=? kv_heads) && (q_heads mod kv_heads =? 0)) then OARefused OARefusedHeads
  else if negb (1 <=? tile_kv) then OARefused OARefusedTileKv
  else if negb (1 <=? radius) then OARefused OARefusedValueRadius
  else match online_softmax_kappa kv_len with
  | None => OARefused OARefusedWidthBound
  | Some kappa =>
      let tiles := (kv_len + tile_kv - 1) / tile_kv in
      let gqa_group := q_heads / kv_heads in
      if negb (oa_online_load_ok (oa_req_exp q) tiles kv_len) then OARefused OARefusedOnlineLoad
      else if negb (oa_overflow_ok kv_len radius) then OARefused OARefusedOverflow
      else OAAccepted {|
        oa_plan_q_rows := Z.to_nat q_rows;
        oa_plan_kv_len := Z.to_nat kv_len;
        oa_plan_tile_kv := Z.to_nat tile_kv;
        oa_plan_tiles := Z.to_nat tiles;
        oa_plan_head_dim := Z.to_nat head_dim;
        oa_plan_q_heads := Z.to_nat q_heads;
        oa_plan_kv_heads := Z.to_nat kv_heads;
        oa_plan_gqa_group := Z.to_nat gqa_group;
        oa_plan_causal := oa_req_causal q;
        oa_plan_value_radius := radius;
        oa_plan_kappa := kappa
      |}
  end.

(** ** Soundness of the integer checks *)
Local Open Scope R_scope.

Lemma oa_online_load_sound : forall e tiles kv_len,
  (1 <= tiles)%nat ->
  oa_online_load_ok e (Z.of_nat tiles) (Z.of_nat kv_len) = true ->
  oa_online_load (online_softmax_exp_epsilon e) tiles kv_len <= 1 / 8.
Proof.
  intros e tiles kv_len T1 Check.
  pose proof (online_softmax_exp_contract e) as Contract.
  pose proof (contract_eps _ _ Contract) as EpsRange.
  pose proof (exp_sub_abs_bound _ EpsRange) as EtaTiny.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  pose proof (exp_sub_abs_nonneg _ (proj1 EpsRange)) as Eta0.
  assert (TReal : 1 <= INR tiles) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact T1).
  pose proof (pos_INR kv_len) as K0.
  assert (Absorb :
    INR tiles * exp_sub_abs (online_softmax_exp_epsilon e) +
    INR tiles * INR kv_len * exp_sub_abs (online_softmax_exp_epsilon e) +
    INR (tiles + kv_len) * policy_tiny
    <= INR tiles * (1 + INR kv_len) * ((3 / 8) * fp32_u)).
  { rewrite plus_INR.
    assert (H1 : INR tiles + INR kv_len <= INR tiles * (1 + INR kv_len)) by nra.
    assert (H2 : (INR tiles + INR kv_len) * policy_tiny <= INR tiles * (1 + INR kv_len) * policy_tiny)
      by (apply Rmult_le_compat_r; lra).
    assert (H3 : INR tiles * exp_sub_abs (online_softmax_exp_epsilon e) +
                 INR tiles * INR kv_len * exp_sub_abs (online_softmax_exp_epsilon e) =
                 INR tiles * (1 + INR kv_len) * exp_sub_abs (online_softmax_exp_epsilon e)) by ring.
    assert (H4 : 0 <= INR tiles * (1 + INR kv_len)) by nra.
    assert (H5 : INR tiles * (1 + INR kv_len) * (exp_sub_abs (online_softmax_exp_epsilon e) + policy_tiny)
      <= INR tiles * (1 + INR kv_len) * ((3 / 8) * fp32_u)) by (apply Rmult_le_compat_l; lra).
    lra. }
  unfold oa_online_load.
  assert (Split :
    INR tiles * (online_softmax_exp_epsilon e + exp_sub_abs (online_softmax_exp_epsilon e)) +
    INR (tiles + kv_len) * fp32_u +
    INR tiles * INR kv_len * exp_sub_abs (online_softmax_exp_epsilon e) +
    INR (tiles + kv_len) * policy_tiny =
    INR tiles * online_softmax_exp_epsilon e + INR (tiles + kv_len) * fp32_u +
    (INR tiles * exp_sub_abs (online_softmax_exp_epsilon e) +
     INR tiles * INR kv_len * exp_sub_abs (online_softmax_exp_epsilon e) +
     INR (tiles + kv_len) * policy_tiny)) by ring.
  rewrite Split; rewrite plus_INR in *.
  destruct e; cbn [oa_online_load_ok online_softmax_exp_epsilon] in *;
    apply Z.leb_le, IZR_le in Check;
    repeat (rewrite plus_IZR in Check || rewrite mult_IZR in Check);
    rewrite <- !INR_IZR_INZ in Check;
    unfold policy_exp_relative, software_exp_relative in *;
    rewrite fp32_u_value in *;
    lra.
Qed.

Lemma online_softmax_kappa_from_bound : forall fuel k W kappa,
  online_softmax_kappa_from fuel k W = Some kappa ->
  (kappa < k + fuel)%nat.
Proof.
  induction fuel as [|fuel IH]; intros k W kappa Found;
    cbn [online_softmax_kappa_from] in Found; [discriminate |].
  destruct (W * 10000 ^ Z.of_nat k <=? 27182 ^ Z.of_nat k)%Z.
  - injection Found as <-; lia.
  - pose proof (IH (S k) W kappa Found); lia.
Qed.

Lemma oa_online_load_implies_reference_load : forall e tiles kv_len kappa,
  (1 <= tiles)%Z -> (1 <= kv_len)%Z -> (kappa <= 40)%nat ->
  oa_online_load_ok e tiles kv_len = true ->
  reference_load_ok e (kv_len - 1) (Z.of_nat kappa) = true.
Proof.
  intros e tiles kv_len kappa T1 KV1 K40 Check.
  destruct e; cbn [oa_online_load_ok reference_load_ok] in *;
    apply Z.leb_le in Check; apply Z.leb_le; nia.
Qed.

Lemma oa_overflow_sound : forall kv_len radius,
  oa_overflow_ok (Z.of_nat kv_len) radius = true ->
  8 * INR kv_len * IZR radius <= policy_overflow.
Proof.
  intros kv_len radius Check.
  apply Z.leb_le, IZR_le in Check.
  repeat rewrite mult_IZR in Check.
  rewrite <- INR_IZR_INZ in Check.
  unfold oa_overflow_limit in Check; unfold policy_overflow.
  exact Check.
Qed.

(** What acceptance establishes. *)
Definition online_attention_accepted (q : online_attention_request) (p : online_attention_plan) : Prop :=
  Z.of_nat (oa_plan_q_rows p) = oa_req_q_rows q /\
  Z.of_nat (oa_plan_kv_len p) = oa_req_kv_len q /\
  Z.of_nat (oa_plan_tile_kv p) = oa_req_tile_kv q /\
  Z.of_nat (oa_plan_head_dim p) = oa_req_head_dim q /\
  Z.of_nat (oa_plan_q_heads p) = oa_req_q_heads q /\
  Z.of_nat (oa_plan_kv_heads p) = oa_req_kv_heads q /\
  oa_plan_causal p = oa_req_causal q /\
  oa_plan_value_radius p = oa_req_value_radius q /\
  (0 < oa_plan_q_rows p)%nat /\
  (0 < oa_plan_kv_len p)%nat /\
  (0 < oa_plan_tile_kv p)%nat /\
  (0 < oa_plan_head_dim p)%nat /\
  (0 < oa_plan_q_heads p)%nat /\
  (0 < oa_plan_kv_heads p)%nat /\
  (0 < oa_plan_gqa_group p)%nat /\
  oa_plan_q_heads p = (oa_plan_gqa_group p * oa_plan_kv_heads p)%nat /\
  oa_plan_tiles p = oa_tile_count (oa_plan_kv_len p) (oa_plan_tile_kv p) /\
  (1 <= oa_plan_value_radius p)%Z /\
  INR (oa_plan_kv_len p) <= exp (INR (oa_plan_kappa p)) /\
  oa_online_load (online_softmax_exp_epsilon (oa_req_exp q)) (oa_plan_tiles p) (oa_plan_kv_len p) <= 1 / 8 /\
  three_load (online_softmax_exp_epsilon (oa_req_exp q)) (oa_plan_kv_len p) (oa_plan_kappa p) <= 1 / 4 /\
  8 * INR (oa_plan_kv_len p) * IZR (oa_plan_value_radius p) <= policy_overflow.

Theorem online_attention_validate_sound : forall q p,
  online_attention_validate q = OAAccepted p ->
  online_attention_accepted q p.
Proof.
  intros [e q_rows kv_len tile_kv head_dim q_heads kv_heads causal radius] p Valid.
  unfold online_attention_validate in Valid;
    cbn [oa_req_exp oa_req_q_rows oa_req_kv_len oa_req_tile_kv oa_req_head_dim
         oa_req_q_heads oa_req_kv_heads oa_req_causal oa_req_value_radius] in Valid.
  destruct ((1 <=? q_rows)%Z && (1 <=? kv_len)%Z && (1 <=? head_dim)%Z) eqn:Dims;
    cbn [negb] in Valid; [| discriminate].
  destruct ((1 <=? q_heads)%Z && (1 <=? kv_heads)%Z && (q_heads mod kv_heads =? 0)%Z) eqn:Heads;
    cbn [negb] in Valid; [| discriminate].
  destruct (1 <=? tile_kv)%Z eqn:Tile; cbn [negb] in Valid; [| discriminate].
  destruct (1 <=? radius)%Z eqn:Rad; cbn [negb] in Valid; [| discriminate].
  destruct (online_softmax_kappa kv_len) as [kappa |] eqn:Kappa; [| discriminate].
  set (tiles_z := ((kv_len + tile_kv - 1) / tile_kv)%Z) in *.
  set (gqa_z := (q_heads / kv_heads)%Z) in *.
  destruct (oa_online_load_ok e tiles_z kv_len) eqn:OLoad; cbn [negb] in Valid; [| discriminate].
  destruct (oa_overflow_ok kv_len radius) eqn:Over; cbn [negb] in Valid; [| discriminate].
  injection Valid as <-.
  apply andb_true_iff in Dims as [[Q1 KV1]%andb_true_iff HD1]; apply Z.leb_le in Q1, KV1, HD1.
  apply andb_true_iff in Heads as [[QH1 KVH1]%andb_true_iff HMod]; apply Z.leb_le in QH1, KVH1; apply Z.eqb_eq in HMod.
  apply Z.leb_le in Tile, Rad.
  pose proof (Z.div_mod q_heads kv_heads ltac:(lia)) as HDiv; rewrite HMod, Z.add_0_r in HDiv; fold gqa_z in HDiv.
  assert (GqaPos : (1 <= gqa_z)%Z) by nia.
  assert (TilesPos : (1 <= tiles_z)%Z).
  { unfold tiles_z; apply Z.div_le_lower_bound; lia. }
  assert (Kappa40 : (kappa <= 40)%nat).
  { pose proof (online_softmax_kappa_from_bound 41 0 kv_len kappa Kappa); lia. }
  pose proof (oa_online_load_implies_reference_load e tiles_z kv_len kappa TilesPos KV1 Kappa40 OLoad) as RLoad.
  set (q_rows_n := Z.to_nat q_rows).
  set (kv_len_n := Z.to_nat kv_len).
  set (tile_kv_n := Z.to_nat tile_kv).
  set (tiles_n := Z.to_nat tiles_z).
  set (head_dim_n := Z.to_nat head_dim).
  set (q_heads_n := Z.to_nat q_heads).
  set (kv_heads_n := Z.to_nat kv_heads).
  set (gqa_n := Z.to_nat gqa_z).
  assert (EQ_q : Z.of_nat q_rows_n = q_rows) by (unfold q_rows_n; lia).
  assert (EQ_kv : Z.of_nat kv_len_n = kv_len) by (unfold kv_len_n; lia).
  assert (EQ_tkv : Z.of_nat tile_kv_n = tile_kv) by (unfold tile_kv_n; lia).
  assert (EQ_t : Z.of_nat tiles_n = tiles_z) by (unfold tiles_n; lia).
  assert (EQ_hd : Z.of_nat head_dim_n = head_dim) by (unfold head_dim_n; lia).
  assert (EQ_qh : Z.of_nat q_heads_n = q_heads) by (unfold q_heads_n; lia).
  assert (EQ_kvh : Z.of_nat kv_heads_n = kv_heads) by (unfold kv_heads_n; lia).
  assert (EQ_g : Z.of_nat gqa_n = gqa_z) by (unfold gqa_n; lia).
  assert (TilesMatch : tiles_n = oa_tile_count kv_len_n tile_kv_n).
  { apply Nat2Z.inj; rewrite EQ_t; unfold oa_tile_count, tiles_z.
    rewrite Nat2Z.inj_div, Nat2Z.inj_sub, Nat2Z.inj_add by lia.
    rewrite EQ_kv, EQ_tkv; reflexivity. }
  assert (HeadsMul : q_heads_n = (gqa_n * kv_heads_n)%nat).
  { apply Nat2Z.inj; rewrite Nat2Z.inj_mul, EQ_qh, EQ_g, EQ_kvh; lia. }
  rewrite <- EQ_t, <- EQ_kv in OLoad.
  rewrite <- EQ_kv in RLoad, Over.
  unfold online_attention_accepted;
    cbn [oa_req_exp oa_req_q_rows oa_req_kv_len oa_req_tile_kv oa_req_head_dim
         oa_req_q_heads oa_req_kv_heads oa_req_causal oa_req_value_radius
         oa_plan_q_rows oa_plan_kv_len oa_plan_tile_kv oa_plan_tiles oa_plan_head_dim
         oa_plan_q_heads oa_plan_kv_heads oa_plan_gqa_group oa_plan_causal
         oa_plan_value_radius oa_plan_kappa];
    fold q_rows_n kv_len_n tile_kv_n tiles_n head_dim_n q_heads_n kv_heads_n gqa_n.
  repeat split; try assumption; try lia.
  - rewrite INR_IZR_INZ, EQ_kv.
    exact (online_softmax_kappa_sound 41 0 kv_len kappa ltac:(lia) Kappa).
  - apply oa_online_load_sound; [lia | exact OLoad].
  - apply reference_load_sound; [lia | exact RLoad].
  - apply oa_overflow_sound; exact Over.
Qed.

(** ** Refinement under [fp32-online-attention/v1] (SDPA and GQA, causal and non-causal) *)
Theorem online_attention_pass_refines : forall req plan,
  online_attention_validate req = OAAccepted plan ->
  let E := online_softmax_exp_word (oa_req_exp req) in
  let eps := online_softmax_exp_epsilon (oa_req_exp req) in
  let kv := oa_plan_kv_len plan in
  let tkv := oa_plan_tile_kv plan in
  let g := oa_plan_gqa_group plan in
  let kappa := oa_plan_kappa plan in
  let rad := IZR (oa_plan_value_radius plan) in
  forall (score value : nat -> nat -> nat -> Z) (qh q d : nat),
    (qh < oa_plan_q_heads plan)%nat ->
    (q < oa_plan_q_rows plan)%nat ->
    (d < oa_plan_head_dim plan)%nat ->
    let kvh := (qh / g)%nat in
    let live := if oa_plan_causal plan then Nat.min kv (S q) else kv in
    let tiles := oa_tile_count live tkv in
    let width := oa_tile_width live tkv in
    let s := fun k => score qh q k in
    let v := fun k => value kvh k d in
    row_finite live s ->
    (forall k, (k < live)%nat -> policy_finite (v k) /\ Rabs (fp32_word_real (v k)) <= rad) ->
    let online := oa_output E width s v tiles in
    let staged := oa_three_stage_reference E live s v in
    let exact :=
      if oa_plan_causal plan
      then oa_causal_exact_mean kv live s (fun k => fp32_word_real (v k))
      else oa_exact_mean kv s (fun k => fp32_word_real (v k)) in
    let ro := oa_online_relative (oa_online_load eps tiles live) in
    let rr := oa_three_stage_relative eps live kappa in
    let ar := oa_three_stage_absolute live in
    (kvh < oa_plan_kv_heads plan)%nat /\
    (0 < live <= kv)%nat /\
    oa_count width tiles = live /\
    policy_finite online /\
    policy_finite staged /\
    Rabs (fp32_word_real online - exact) <= ro * rad + policy_tiny /\
    Rabs (fp32_word_real staged - exact) <= rr * rad + ar /\
    Rabs (fp32_word_real online - fp32_word_real staged) <= (ro + rr) * rad + (policy_tiny + ar) /\
    ro <= oa_online_relative (oa_online_load eps (oa_plan_tiles plan) kv) /\
    rr <= oa_three_stage_relative eps kv kappa /\
    ar <= oa_three_stage_absolute kv.
Proof.
  intros req plan Valid E eps kv tkv g kappa rad score value qh q d QhLt QLt DLt
    kvh live tiles width s v ScoreFin ValFin online staged exact ro rr ar.
  destruct (online_attention_validate_sound req plan Valid) as
    [_ [_ [_ [_ [_ [_ [_ [_ [QPos [KVPos [TKVPos [HDPos [QHPos [KVHPos [GPos
     [HeadsMul [TilesEq [Rad1 [KappaBound [OLoad [RLoad OverRoom]]]]]]]]]]]]]]]]]]]]].
  fold kv tkv g kappa eps rad in KVPos, TKVPos, GPos, HeadsMul, TilesEq, Rad1, KappaBound, OLoad, RLoad, OverRoom.
  pose proof (online_softmax_exp_contract (oa_req_exp req)) as Contract; fold E eps in Contract.
  pose proof (contract_eps _ _ Contract) as [Eps0 Eps1].
  assert (KvhLt : (kvh < oa_plan_kv_heads plan)%nat).
  { unfold kvh; apply Nat.Div0.div_lt_upper_bound; rewrite HeadsMul in QhLt; lia. }
  assert (LiveRange : (0 < live <= kv)%nat).
  { unfold live; destruct (oa_plan_causal plan); lia. }
  assert (TilesPos : (0 < tiles)%nat) by (apply oa_tile_count_pos; lia).
  assert (TilesLe : (tiles <= oa_plan_tiles plan)%nat)
    by (rewrite TilesEq; apply oa_tile_count_mono; lia).
  assert (WidthPos : forall t, (t < tiles)%nat -> (0 < width t)%nat)
    by (intros t Ht; apply oa_tile_width_pos; lia).
  assert (CountEq : oa_count width tiles = live) by (apply oa_count_uniform; lia).
  assert (RadR : 1 <= rad) by (unfold rad; replace 1 with (IZR 1) by reflexivity; apply IZR_le; exact Rad1).
  assert (LiveOLoadLe : oa_online_load eps tiles live <= oa_online_load eps (oa_plan_tiles plan) kv)
    by (apply oa_online_load_mono; [exact Eps0 | exact TilesLe | lia]).
  assert (LiveOLoad : oa_online_load eps tiles live <= 1 / 8) by lra.
  assert (RoMono : ro <= oa_online_relative (oa_online_load eps (oa_plan_tiles plan) kv)).
  { apply oa_online_relative_mono; [apply oa_online_load_nonneg; exact Eps0 | exact LiveOLoadLe | lra]. }
  assert (RrMono : rr <= oa_three_stage_relative eps kv kappa).
  { apply oa_three_stage_relative_mono; [split; assumption | lia | exact RLoad]. }
  assert (ArMono : ar <= oa_three_stage_absolute kv)
    by (apply oa_three_stage_absolute_mono; lia).
  assert (ExactEq : exact = oa_exact_mean live s (fun k => fp32_word_real (v k))).
  { unfold exact, live; destruct (oa_plan_causal plan).
    - apply oa_exact_mean_causal_prefix; lia.
    - reflexivity. }
  destruct (oa_causal_prefix_refines E eps kv live width s v tiles kappa rad
    Contract LiveRange TilesPos WidthPos CountEq KappaBound RadR LiveOLoad RLoad OverRoom ScoreFin ValFin)
    as [OFin [SFin [OErr [SErr Dist]]]].
  cbv zeta in OFin, SFin, OErr, SErr, Dist.
  rewrite oa_exact_mean_causal_prefix in OErr, SErr by lia.
  fold online staged ro rr ar in OFin, SFin, OErr, SErr, Dist.
  rewrite ExactEq.
  exact (conj KvhLt (conj LiveRange (conj CountEq (conj OFin (conj SFin
    (conj OErr (conj SErr (conj Dist (conj RoMono (conj RrMono ArMono)))))))))).
Qed.

(** ** Causal [-inf]-masked refinement for fixed uniform [tile_kv] diagonal-clamped
    and full-KV online attention against the full-KV [-inf]-masked 3-stage reference *)
Theorem online_attention_causal_masked_pass_refines : forall req plan,
  online_attention_validate req = OAAccepted plan ->
  oa_plan_causal plan = true ->
  let E := online_softmax_exp_word (oa_req_exp req) in
  let eps := online_softmax_exp_epsilon (oa_req_exp req) in
  let kv := oa_plan_kv_len plan in
  let tkv := oa_plan_tile_kv plan in
  let tiles_full := oa_plan_tiles plan in
  let width_full := oa_tile_width kv tkv in
  let g := oa_plan_gqa_group plan in
  let kappa := oa_plan_kappa plan in
  let rad := IZR (oa_plan_value_radius plan) in
  forall (score value : nat -> nat -> nat -> Z) (qh q d : nat),
    (qh < oa_plan_q_heads plan)%nat ->
    (q < oa_plan_q_rows plan)%nat ->
    (d < oa_plan_head_dim plan)%nat ->
    let kvh := (qh / g)%nat in
    let live := Nat.min kv (S q) in
    let tiles_diag := oa_tile_count live tkv in
    let s := fun k => score qh q k in
    let ms := oa_causal_mask_score live s in
    let v := fun k => value kvh k d in
    row_finite live s ->
    row_finite kv v ->
    (forall k, (k < live)%nat -> Rabs (fp32_word_real (v k)) <= rad) ->
    let online_diag := oa_output E width_full ms v tiles_diag in
    let online_full := oa_output E width_full ms v tiles_full in
    let staged_full := oa_three_stage_reference E kv ms v in
    let staged_live := oa_three_stage_reference E live s v in
    let exact := oa_causal_exact_mean kv live s (fun k => fp32_word_real (v k)) in
    let ro := oa_online_relative (oa_online_load eps tiles_diag live) in
    let rr := oa_three_stage_relative eps live kappa in
    let ar := oa_three_stage_absolute live in
    (kvh < oa_plan_kv_heads plan)%nat /\
    (0 < live <= kv)%nat /\
    (tiles_diag <= tiles_full)%nat /\
    oa_count width_full tiles_full = kv /\
    (live <= oa_count width_full tiles_diag)%nat /\
    policy_finite online_diag /\
    policy_finite online_full /\
    policy_finite staged_full /\
    policy_finite staged_live /\
    fp32_word_real online_full = fp32_word_real online_diag /\
    fp32_word_real staged_full = fp32_word_real staged_live /\
    Rabs (fp32_word_real online_diag - exact) <= ro * rad + policy_tiny /\
    Rabs (fp32_word_real online_full - exact) <= ro * rad + policy_tiny /\
    Rabs (fp32_word_real staged_full - exact) <= rr * rad + ar /\
    Rabs (fp32_word_real online_diag - fp32_word_real staged_full) <= (ro + rr) * rad + (policy_tiny + ar) /\
    Rabs (fp32_word_real online_full - fp32_word_real staged_full) <= (ro + rr) * rad + (policy_tiny + ar) /\
    ro <= oa_online_relative (oa_online_load eps tiles_full kv) /\
    rr <= oa_three_stage_relative eps kv kappa /\
    ar <= oa_three_stage_absolute kv.
Proof.
  intros req plan Valid Causal E eps kv tkv tiles_full width_full g kappa rad
    score value qh q d QhLt QLt DLt kvh live tiles_diag s ms v
    ScoreFin ValFin ValRad online_diag online_full staged_full staged_live exact ro rr ar.
  destruct (online_attention_validate_sound req plan Valid) as
    [_ [_ [_ [_ [_ [_ [_ [_ [QPos [KVPos [TKVPos [HDPos [QHPos [KVHPos [GPos
     [HeadsMul [TilesEq [Rad1 [KappaBound [OLoad [RLoad OverRoom]]]]]]]]]]]]]]]]]]]]].
  fold kv tkv tiles_full g kappa eps rad in
    KVPos, TKVPos, GPos, HeadsMul, TilesEq, Rad1, KappaBound, OLoad, RLoad, OverRoom.
  pose proof (online_softmax_exp_contract (oa_req_exp req)) as Contract; fold E eps in Contract.
  pose proof (contract_eps _ _ Contract) as [Eps0 Eps1].
  assert (KvhLt : (kvh < oa_plan_kv_heads plan)%nat).
  { unfold kvh; apply Nat.Div0.div_lt_upper_bound; rewrite HeadsMul in QhLt; lia. }
  assert (LiveRange : (0 < live <= kv)%nat) by (unfold live; lia).
  assert (TilesLe : (tiles_diag <= tiles_full)%nat)
    by (rewrite TilesEq; apply oa_tile_count_mono; lia).
  assert (CountFull : oa_count width_full tiles_full = kv)
    by (rewrite TilesEq; apply oa_count_uniform; lia).
  assert (CountDiagGe : (live <= oa_count width_full tiles_diag)%nat).
  { destruct (oa_uniform_diag_geometry kv live tkv LiveRange TKVPos)
      as [_ [_ [_ [_ [_ [_ [_ [_ CountGe]]]]]]]].
    exact (CountGe tiles_diag (le_n _)). }
  assert (RadR : 1 <= rad)
    by (unfold rad; replace 1 with (IZR 1) by reflexivity; apply IZR_le; exact Rad1).
  assert (LiveOLoadLe : oa_online_load eps tiles_diag live <= oa_online_load eps tiles_full kv)
    by (apply oa_online_load_mono; [exact Eps0 | exact TilesLe | lia]).
  assert (LiveOLoad : oa_online_load eps tiles_diag live <= 1 / 8) by lra.
  assert (RoMono : ro <= oa_online_relative (oa_online_load eps tiles_full kv)).
  { apply oa_online_relative_mono; [apply oa_online_load_nonneg; exact Eps0 | exact LiveOLoadLe | lra]. }
  assert (RrMono : rr <= oa_three_stage_relative eps kv kappa)
    by (apply oa_three_stage_relative_mono; [split; assumption | lia | exact RLoad]).
  assert (ArMono : ar <= oa_three_stage_absolute kv)
    by (apply oa_three_stage_absolute_mono; lia).
  destruct (oa_causal_masked_vs_three_stage E eps kv live tkv s v kappa rad
    Contract LiveRange TKVPos KappaBound RadR LiveOLoad RLoad OverRoom ScoreFin ValFin ValRad)
    as [DiagFin [FullFin [SFullFin [SLiveFin [OnlineEq [StagedEq
       [DiagErr [FullErr [SFullErr [DistDiagFull [DistFullFull _]]]]]]]]]]].
  cbv zeta in DiagFin, FullFin, SFullFin, SLiveFin, OnlineEq, StagedEq,
    DiagErr, FullErr, SFullErr, DistDiagFull, DistFullFull.
  rewrite <- TilesEq in FullFin, OnlineEq, FullErr, DistFullFull.
  fold width_full tiles_diag ms online_diag online_full staged_full staged_live exact ro rr ar in
    DiagFin, FullFin, SFullFin, SLiveFin, OnlineEq, StagedEq,
    DiagErr, FullErr, SFullErr, DistDiagFull, DistFullFull.
  exact (conj KvhLt (conj LiveRange (conj TilesLe (conj CountFull (conj CountDiagGe
    (conj DiagFin (conj FullFin (conj SFullFin (conj SLiveFin (conj OnlineEq (conj StagedEq
    (conj DiagErr (conj FullErr (conj SFullErr (conj DistDiagFull (conj DistFullFull
    (conj RoMono (conj RrMono ArMono)))))))))))))))))).
Qed.
