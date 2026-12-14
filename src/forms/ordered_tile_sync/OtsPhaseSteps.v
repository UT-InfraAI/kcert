(** * Instruction step lemmas and arithmetic helpers for the synchronous
    double-buffered ordered FP32 tiled GEMM phase proofs (KCert #1649 Phase 1). *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue
  FloatingOps FloatingMode FloatingCompute FloatingArithmeticTotality FloatingTransportTotality
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding
  LaunchContext ThreadStep AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsStaging OtsNormalized OtsStructured.
Import ListNotations.
Open Scope Z_scope.

(** ** Environment helpers *)
Definition extend (env : runtime_environment) (id : nat) (value : runtime_binding) : runtime_environment :=
  fun other => if Nat.eqb other id then Some value else env other.

Lemma bind_fresh_extend : forall env id value,
  env id = None -> bind_fresh env id value = Returned (extend env id value).
Proof. intros env id value H; unfold bind_fresh; rewrite H; reflexivity. Qed.

Lemma extend_same : forall env id value, extend env id value id = Some value.
Proof. intros; unfold extend; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma extend_other : forall env id value other,
  other <> id -> extend env id value other = env other.
Proof. intros env id value other H; unfold extend; apply Nat.eqb_neq in H; rewrite H; reflexivity. Qed.

Definition index_val (v : Z) : option runtime_binding := Some (ScalarBinding (Bits Index v)).
Definition flag_val (b : bool) : option runtime_binding := Some (ScalarBinding (Bits (Integer W1) (flag_value b))).
Definition f32_val (r : Z) : option runtime_binding := Some (FloatingBinding (FloatBits Binary32 r)).
Definition fb (r : Z) : runtime_binding := FloatingBinding (FloatBits Binary32 r).
Definition raw_ok (r : Z) : Prop := 0 <= r < 2^32.

Lemma raw_ok_zero : raw_ok 0.
Proof. unfold raw_ok; lia. Qed.

Lemma raw_ok_validb : forall r, raw_ok r -> floating_raw_validb Binary32 r = true.
Proof.
  intros r H; unfold floating_raw_validb, raw_ok in *.
  change (floating_capacity Binary32) with (2^32).
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt; exact H.
Qed.

Lemma raw_ok_valid : forall r, raw_ok r -> floating_raw_valid Binary32 r.
Proof. intros r H; apply floating_raw_validb_spec, raw_ok_validb, H. Qed.

Lemma valid_raw_ok : forall r, floating_raw_valid Binary32 r -> raw_ok r.
Proof.
  intros r H; apply floating_raw_validb_spec in H.
  unfold floating_raw_validb in H; change (floating_capacity Binary32) with (2^32) in H.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in H; exact H.
Qed.

Lemma f32_check : forall r,
  raw_ok r -> runtime_binding_check Index64 ots_f32_rt (fb r) = true.
Proof.
  intros r H; cbn [runtime_binding_check floating_value_format floating_value_validb].
  exact (raw_ok_validb r H).
Qed.

Lemma runtime_arguments_check_app : forall tys1 tys2 vs1 vs2,
  length tys1 = length vs1 ->
  runtime_arguments_check Index64 (tys1 ++ tys2) (vs1 ++ vs2) =
    runtime_arguments_check Index64 tys1 vs1 && runtime_arguments_check Index64 tys2 vs2.
Proof.
  induction tys1 as [|t1 tys1 IH]; intros tys2 [|v1 vs1] vs2 Hlen; cbn in *; try discriminate; [reflexivity|].
  rewrite (IH tys2 vs1 vs2 ltac:(lia)), Bool.andb_assoc; reflexivity.
Qed.

Lemma runtime_arguments_check_f32_map : forall (A : Type) (f : A -> Z) (xs : list A),
  (forall x, In x xs -> raw_ok (f x)) ->
  runtime_arguments_check Index64 (repeat ots_f32_rt (length xs)) (map (fun x => fb (f x)) xs) = true.
Proof.
  intros A f xs; induction xs as [|x xs IH]; intros Hok; [reflexivity|].
  cbn [length repeat map runtime_arguments_check].
  rewrite f32_check by (apply Hok; left; reflexivity).
  cbn [andb]; apply IH; intros y Hy; apply Hok; right; exact Hy.
Qed.

Lemma lookup_bindings_map : forall (A : Type) env (ids : A -> nat) (vals : A -> runtime_binding) xs,
  (forall x, In x xs -> env (ids x) = Some (vals x)) ->
  lookup_bindings env (map ids xs) = Returned (map vals xs).
Proof.
  intros A env ids vals xs; induction xs as [|x xs IH]; intros H; [reflexivity|].
  cbn [map lookup_bindings]; rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
  intros y Hy; apply H; right; exact Hy.
Qed.

Lemma lookup_bindings_app : forall env l1 l2 v1 v2,
  lookup_bindings env l1 = Returned v1 ->
  lookup_bindings env l2 = Returned v2 ->
  lookup_bindings env (l1 ++ l2) = Returned (v1 ++ v2).
Proof.
  intros env l1; induction l1 as [|x l1 IH]; intros l2 v1 v2 H1 H2; cbn in H1.
  - injection H1 as <-; exact H2.
  - cbn [app lookup_bindings]; destruct (env x) as [vx|]; [|discriminate].
    destruct (lookup_bindings env l1) as [vr| | | |] eqn:Er; cbn in H1; try discriminate.
    injection H1 as <-; rewrite (IH l2 vr v2 eq_refl H2); reflexivity.
Qed.

Lemma lookup_bindings_repeat : forall env id v n,
  env id = Some v ->
  lookup_bindings env (repeat id n) = Returned (repeat v n).
Proof.
  intros env id v n H; induction n as [|n IH]; [reflexivity|].
  cbn [repeat lookup_bindings]; rewrite H, IH; reflexivity.
Qed.

Lemma bind_runtime_values_app : forall env ids1 ids2 vs1 vs2 mid fin,
  bind_runtime_values env ids1 vs1 = Returned mid ->
  bind_runtime_values mid ids2 vs2 = Returned fin ->
  bind_runtime_values env (ids1 ++ ids2) (vs1 ++ vs2) = Returned fin.
Proof.
  intros env ids1; revert env; induction ids1 as [|id ids1 IH]; intros env ids2 [|v vs1] vs2 mid fin H1 H2;
    cbn in H1; try discriminate.
  - injection H1 as <-; exact H2.
  - cbn [app bind_runtime_values].
    destruct (bind_fresh env id v) as [e1| | | |] eqn:Eb; cbn in H1; try discriminate.
    exact (IH e1 ids2 vs1 vs2 mid fin H1 H2).
Qed.

Lemma bind_runtime_values_seq : forall (f : nat -> nat) (g : nat -> runtime_binding) n env,
  (forall i j, (i < n)%nat -> (j < n)%nat -> f i = f j -> i = j) ->
  (forall i, (i < n)%nat -> env (f i) = None) ->
  exists env',
    bind_runtime_values env (map f (seq 0 n)) (map g (seq 0 n)) = Returned env' /\
    (forall i, (i < n)%nat -> env' (f i) = Some (g i)) /\
    (forall id, (forall i, (i < n)%nat -> id <> f i) -> env' id = env id).
Proof.
  intros f g n.
  assert (Hgen : forall start len env,
    (forall i j, (start <= i < start + len)%nat -> (start <= j < start + len)%nat -> f i = f j -> i = j) ->
    (forall i, (start <= i < start + len)%nat -> env (f i) = None) ->
    exists env',
      bind_runtime_values env (map f (seq start len)) (map g (seq start len)) = Returned env' /\
      (forall i, (start <= i < start + len)%nat -> env' (f i) = Some (g i)) /\
      (forall id, (forall i, (start <= i < start + len)%nat -> id <> f i) -> env' id = env id)).
  { intros start len; revert start; induction len as [|len IH]; intros start env Hinj Hfresh.
    - exists env; cbn; repeat split; try reflexivity; intros; lia.
    - cbn [seq map bind_runtime_values].
      rewrite bind_fresh_extend by (apply Hfresh; lia); cbn [bind_execution].
      destruct (IH (S start) (extend env (f start) (g start))) as [env' [Hb [Hhit Hmiss]]].
      + intros i j Hi Hj Heq; apply Hinj; lia.
      + intros i Hi; rewrite extend_other; [apply Hfresh; lia | intro Heq; pose proof (Hinj i start ltac:(lia) ltac:(lia) Heq); lia].
      + exists env'; repeat split; [exact Hb | | ].
        * intros i Hi; destruct (Nat.eq_dec i start) as [-> | Hne].
          -- rewrite Hmiss; [apply extend_same | intros j Hj Heq; pose proof (Hinj start j ltac:(lia) ltac:(lia) Heq); lia].
          -- apply Hhit; lia.
        * intros id Hid; rewrite Hmiss by (intros i Hi; apply Hid; lia).
          rewrite extend_other by (apply Hid; lia); reflexivity. }
  intros env Hinj Hfresh.
  destruct (Hgen 0%nat n env) as [env' [H1 [H2 H3]]].
  - intros i j Hi Hj; apply Hinj; lia.
  - intros i Hi; apply Hfresh; lia.
  - exists env'; repeat split; [exact H1 | intros i Hi; apply H2; lia | intros id Hid; apply H3; intros i Hi; apply Hid; lia].
Qed.

(** ** Word raw value helper *)
Definition word_raw (cfg : byte_memory_config) (bytes : list Z) : Z :=
  normalize_bits Index64 (storage_type Store32) (decode_integer (config_byte_order cfg) bytes).

Lemma word_raw_ok : forall cfg bytes, raw_ok (word_raw cfg bytes).
Proof.
  intros cfg bytes; unfold raw_ok, word_raw, normalize_bits.
  change (scalar_modulus Index64 (storage_type Store32)) with (2^32).
  apply Z.mod_pos_bound; lia.
Qed.

Lemma word_raw_store : forall cfg r, raw_ok r -> word_raw cfg (flat_store_bytes cfg r) = r.
Proof.
  intros cfg r Hr; unfold word_raw, flat_store_bytes.
  rewrite (decode_encode_integer Index64) by (cbn; exact Hr).
  unfold normalize_bits; change (scalar_modulus Index64 (storage_type Store32)) with (2^32).
  apply Z.mod_small; exact Hr.
Qed.

Lemma flat_load_binding_word_raw : forall cfg bytes,
  flat_load_binding Index64 cfg bytes = fb (word_raw cfg bytes).
Proof. reflexivity. Qed.

(** ** Scalar evaluation lemmas for Index64 *)
Lemma eval_index_sub : forall l r,
  0 <= r <= l -> l < 2^64 ->
  eval_scalar Index64 (index_binary Sub) [Bits Index l; Bits Index r] = Returned (Bits Index (l - r)).
Proof.
  intros l r Hrl Hl; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index l), (value_wfb_index r) by (rewrite modulus_value; lia).
  cbn; unfold make_bits, normalize_bits; rewrite modulus_value, Z.mod_small by lia; reflexivity.
Qed.

(** Wrapping index subtraction (the peel split bound evaluates [full - 2]
    even when [full < 2]; the [arith.select] then discards it). *)
Lemma eval_index_sub_wrap : forall l r,
  0 <= l < 2^64 -> 0 <= r < 2^64 ->
  eval_scalar Index64 (index_binary Sub) [Bits Index l; Bits Index r] = Returned (Bits Index ((l - r) mod 2^64)).
Proof.
  intros l r Hl Hr; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index l), (value_wfb_index r) by (rewrite modulus_value; lia).
  cbn; unfold make_bits, normalize_bits; rewrite modulus_value; reflexivity.
Qed.

Lemma ots_split_value : forall f : nat,
  Z.of_nat f < 2^64 ->
  (if (2 <=? Z.of_nat f) then (Z.of_nat f - 2) mod 2^64 else 0) = Z.of_nat (f - 2).
Proof.
  intros f Hf; destruct (Z.leb_spec 2 (Z.of_nat f)); [rewrite Z.mod_small by lia; lia | lia].
Qed.

Lemma eval_index_divu : forall l r,
  0 <= l < 2^64 -> 0 < r < 2^64 ->
  eval_scalar Index64 (index_binary DivU) [Bits Index l; Bits Index r] = Returned (Bits Index (l / r)).
Proof.
  intros l r Hl Hr; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index l), (value_wfb_index r) by (rewrite modulus_value; lia).
  cbn -[make_bits].
  replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbn -[make_bits]; unfold make_bits, normalize_bits; rewrite modulus_value, Z.mod_small; [reflexivity|].
  split; [apply Z.div_pos; lia | pose proof (Z.div_le_upper_bound l r l ltac:(lia) ltac:(nia)); lia].
Qed.

Lemma eval_index_remu : forall l r,
  0 <= l < 2^64 -> 0 < r < 2^64 ->
  eval_scalar Index64 (index_binary RemU) [Bits Index l; Bits Index r] = Returned (Bits Index (l mod r)).
Proof.
  intros l r Hl Hr; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index l), (value_wfb_index r) by (rewrite modulus_value; lia).
  cbn -[make_bits].
  replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbn -[make_bits]; unfold make_bits, normalize_bits; rewrite modulus_value, Z.mod_small; [reflexivity|].
  pose proof (Z.mod_pos_bound l r ltac:(lia)); lia.
Qed.

Lemma eval_index_cmpi_ult : forall l r,
  0 <= l < 2^64 -> 0 <= r < 2^64 ->
  eval_scalar Index64
    {| scalar_instruction := Compare ULt; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |}
    [Bits Index l; Bits Index r] =
    Returned (Bits (Integer W1) (flag_value (l <? r))).
Proof.
  intros l r Hl Hr; apply eval_index_below; rewrite modulus_value; lia.
Qed.

Lemma eval_index_cmpi_ule : forall l r,
  0 <= l < 2^64 -> 0 <= r < 2^64 ->
  eval_scalar Index64
    {| scalar_instruction := Compare ULe; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |}
    [Bits Index l; Bits Index r] =
    Returned (Bits (Integer W1) (flag_value (l <=? r))).
Proof.
  intros l r Hl Hr; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index l), (value_wfb_index r) by (rewrite modulus_value; lia).
  cbn; destruct (l <=? r); reflexivity.
Qed.

Lemma eval_index_cmpi_uge : forall l r,
  0 <= l < 2^64 -> 0 <= r < 2^64 ->
  eval_scalar Index64
    {| scalar_instruction := Compare UGe; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |}
    [Bits Index l; Bits Index r] =
    Returned (Bits (Integer W1) (flag_value (r <=? l))).
Proof.
  intros l r Hl Hr; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index l), (value_wfb_index r) by (rewrite modulus_value; lia).
  cbn; destruct (r <=? l); reflexivity.
Qed.

(** ** Floating-point [gt_step] correspondence *)
Lemma gt_fma_word_eval : forall a b c,
  raw_ok a -> raw_ok b -> raw_ok c ->
  raw_ok (gt_fma_word a b c) /\
  eval_floating Index64 (FloatFMA Binary32 NearestEven) [fb a; fb b; fb c] = Returned (fb (gt_fma_word a b c)).
Proof.
  intros a b c Ha Hb Hc.
  apply raw_ok_valid in Ha, Hb, Hc.
  destruct (floating_compute_fma_total Binary32 NearestEven a b c Ha Hb Hc) as [res Hres].
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ Hres) as Hvres.
  unfold gt_fma_word; rewrite Hres.
  split; [apply valid_raw_ok; exact Hvres |].
  apply eval_floating_fma_bits; assumption.
Qed.

Lemma gt_binary_word_eval : forall op a b,
  raw_ok a -> raw_ok b ->
  raw_ok (gt_binary_word op a b) /\
  eval_floating Index64 (FloatBinary Binary32 NearestEven op) [fb a; fb b] = Returned (fb (gt_binary_word op a b)).
Proof.
  intros op a b Ha Hb.
  apply raw_ok_valid in Ha, Hb.
  destruct (floating_compute_binary_total Binary32 NearestEven op a b Ha Hb) as [res Hres].
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Hres) as Hvres.
  unfold gt_binary_word; rewrite Hres.
  split; [apply valid_raw_ok; exact Hvres |].
  apply eval_floating_checked_payload; try reflexivity.
  - cbn [runtime_arguments_check floating_operation_operands]; change (FloatingType Binary32) with ots_f32_rt;
    rewrite !f32_check by (apply valid_raw_ok; assumption); reflexivity.
  - unfold fb; cbn [eval_floating_payload floating_raw_outcome]; rewrite Hres; reflexivity.
  - apply f32_check, valid_raw_ok; exact Hvres.
Qed.

Lemma gt_step_raw_ok : forall s a b c,
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) ->
  raw_ok a -> raw_ok b -> raw_ok c ->
  raw_ok (gt_step s a b c).
Proof.
  intros s a b c [Hf | Hm] Ha Hb Hc; unfold gt_step; [rewrite Hf | rewrite Hm].
  - exact (proj1 (gt_fma_word_eval a b c Ha Hb Hc)).
  - destruct (gt_binary_word_eval ComputeMultiply a b Ha Hb) as [Hmul _].
    exact (proj1 (gt_binary_word_eval ComputeAdd c _ Hc Hmul)).
Qed.

Lemma gt_window_raw_ok : forall s t A B kact tile rho gam acc kt,
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) ->
  (forall i, raw_ok (A i)) -> (forall i, raw_ok (B i)) ->
  raw_ok acc ->
  raw_ok (gt_window s t A B kact tile rho gam acc kt).
Proof.
  intros s t A B kact tile rho gam acc kt Harith HA HB Hacc.
  unfold gt_window.
  assert (Hgen : forall ks a, raw_ok a ->
    raw_ok (fold_left (fun acc' k => gt_step s (gt_stage_a s t A kact tile kt k rho) (gt_stage_b s t B kact tile kt k gam) acc') ks a)).
  { induction ks as [|k ks IH]; intros a Ha; [exact Ha|].
    cbn [fold_left]; apply IH; apply gt_step_raw_ok; try assumption.
    - unfold gt_stage_a; destruct (_ <? _)%nat; [apply HA | exact raw_ok_zero].
    - unfold gt_stage_b; destruct (_ <? _)%nat; [apply HB | exact raw_ok_zero]. }
  exact (Hgen _ _ Hacc).
Qed.

Lemma gt_windows_raw_ok : forall s t A B kact tile rho gam m,
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) ->
  (forall i, raw_ok (A i)) -> (forall i, raw_ok (B i)) ->
  raw_ok (fold_left (gt_window s t A B kact tile rho gam) (seq 0 m) 0).
Proof.
  intros s t A B kact tile rho gam m Harith HA HB.
  induction m as [|m IH]; [exact raw_ok_zero|].
  rewrite seq_S, fold_left_app; cbn [fold_left].
  apply gt_window_raw_ok; assumption.
Qed.

(** ** Segment-run lemmas for all OTS instructions *)
Section OtsSteps.
Variable cfg : byte_memory_config.
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.

Lemma checked_launch : check_launch_context limits launch = Returned tt.
Proof.
  pose proof checked as H; unfold check_execution_context in H.
  destruct (index_width_eqb Index64 (launch_index_width limits)); [exact H | discriminate].
Qed.

Lemma segment_const_idx : forall expected types id v rest env memory,
  0 <= v < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_const_idx id v) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index v))) memory.
Proof.
  intros expected types id v rest env memory Hv Hfresh.
  eapply segment_scalar; [exact checked | reflexivity | apply eval_index_constant; rewrite modulus_value; exact Hv |].
  apply bind_fresh_extend; exact Hfresh.
Qed.

Lemma segment_const_f32 : forall expected types id r rest env memory,
  raw_ok r -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_const_f32 id r) rest) env memory
    [None] rest (extend env id (fb r)) memory.
Proof.
  intros expected types id r rest env memory Hr Hfresh; unfold ots_s_const_f32.
  apply segment_primitive; [reflexivity | exact checked | | intros; reflexivity].
  unfold eval_instruction_in_context; rewrite checked; cbn [bind_execution lookup_bindings].
  floating_in_reduce.
  rewrite (eval_floating_checked_payload Index64 (FloatConstant Binary32 r) [] (fb r)).
  - cbn [bind_execution]; rewrite bind_fresh_extend by exact Hfresh; reflexivity.
  - exact (raw_ok_validb r Hr).
  - reflexivity.
  - reflexivity.
  - exact (f32_check r Hr).
Qed.

Lemma segment_query_val : forall expected types id kind v rest env memory,
  gpu_identity_value launch kind AxisX = v -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_query id kind) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index v))) memory.
Proof.
  intros expected types id kind v rest env memory Hv Hfresh; subst v; unfold ots_s_query.
  apply segment_primitive; [reflexivity | exact checked | | intros; reflexivity].
  unfold eval_instruction_in_context; rewrite checked; cbn [bind_execution lookup_scalars].
  unfold eval_gpu_identity; cbn [identity_declaration_check identity_result identity_operands
    identity_properties scalar_type_eqb andb].
  rewrite width; cbn [index_width_eqb andb]; rewrite checked_launch; cbn [bind_execution identity_kind identity_axis].
  rewrite bind_fresh_extend by exact Hfresh; reflexivity.
Qed.

Lemma segment_add : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv -> 0 <= rv -> lv + rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_binop id Add l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index (lv + rv)))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hsum Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_add; [exact Hlv | exact Hrv | rewrite modulus_value; exact Hsum].
Qed.

Lemma segment_sub : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= rv <= lv -> lv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_binop id Sub l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index (lv - rv)))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hrl Hlv Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_sub; assumption.
Qed.

Lemma segment_sub_wrap : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 <= rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_binop id Sub l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index ((lv - rv) mod 2^64)))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_sub_wrap; assumption.
Qed.

Lemma segment_mul : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 <= rv < 2^64 -> lv * rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_binop id Mul l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index (lv * rv)))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hprod Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_multiply; rewrite modulus_value; assumption.
Qed.

Lemma segment_divu : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 < rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_binop id DivU l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index (lv / rv)))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_divu; assumption.
Qed.

Lemma segment_remu : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 < rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_binop id RemU l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index (lv mod rv)))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_remu; assumption.
Qed.

Lemma segment_ult : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 <= rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_cmpi id ULt l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits (Integer W1) (flag_value (lv <? rv))))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_cmpi_ult; assumption.
Qed.

Lemma segment_ule : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 <= rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_cmpi id ULe l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits (Integer W1) (flag_value (lv <=? rv))))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_cmpi_ule; assumption.
Qed.

Lemma segment_uge : forall expected types id l r lv rv rest env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 <= rv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_cmpi id UGe l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits (Integer W1) (flag_value (rv <=? lv))))) memory.
Proof.
  intros expected types id l r lv rv rest env memory Hl Hr Hlv Hrv Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | | apply bind_fresh_extend; exact Hfresh].
  apply eval_index_cmpi_uge; assumption.
Qed.

Lemma segment_andi : forall expected types id l r bl br rest env memory,
  env l = flag_val bl -> env r = flag_val br -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_andi id l r) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits (Integer W1) (flag_value (bl && br))))) memory.
Proof.
  intros expected types id l r bl br rest env memory Hl Hr Hfresh.
  eapply segment_scalar; [exact checked | apply lookup_scalars_two; eassumption | apply eval_flag_both | apply bind_fresh_extend; exact Hfresh].
Qed.

Lemma segment_select_idx : forall expected types id c y n bc yv nv rest env memory,
  env c = flag_val bc -> env y = index_val yv -> env n = index_val nv ->
  0 <= yv < 2^64 -> 0 <= nv < 2^64 -> env id = None ->
  segment_run Index64 cfg context expected types (RegionDo (ots_s_select_idx id c y n) rest) env memory
    [None] rest (extend env id (ScalarBinding (Bits Index (if bc then yv else nv)))) memory.
Proof.
  intros expected types id c y n bc yv nv rest env memory Hc Hy Hn Hyv Hnv Hfresh.
  eapply segment_scalar; [exact checked | | | apply bind_fresh_extend; exact Hfresh].
  - cbn; rewrite Hc, Hy, Hn; reflexivity.
  - apply eval_index_select; rewrite modulus_value; assumption.
Qed.

Lemma code_run_minui : forall expected types id_cmp id_res l r lv rv env memory,
  env l = index_val lv -> env r = index_val rv ->
  0 <= lv < 2^64 -> 0 <= rv < 2^64 ->
  id_cmp <> l -> id_cmp <> r -> id_res <> id_cmp ->
  env id_cmp = None -> env id_res = None ->
  code_run Index64 cfg context expected types (ots_s_minui id_cmp id_res l r) env memory
    [None; None]
    (extend (extend env id_cmp (ScalarBinding (Bits (Integer W1) (flag_value (lv <? rv)))))
            id_res (ScalarBinding (Bits Index (Z.min lv rv))))
    memory.
Proof.
  intros expected types id_cmp id_res l r lv rv env memory Hl Hr Hlv Hrv Hcl Hcr Hrc Hfc Hfr.
  unfold ots_s_minui.
  change [@None byte_access_event; None] with ([@None byte_access_event] ++ [None]).
  eapply code_run_cons.
  - intros rest; eapply segment_ult; eassumption.
  - apply code_run_single; intros rest.
    replace (Z.min lv rv) with (if lv <? rv then lv else rv) by (destruct (Z.ltb_spec lv rv); lia).
    eapply segment_select_idx; try assumption.
    + apply extend_same.
    + rewrite extend_other; [exact Hl | lia].
    + rewrite extend_other; [exact Hr | lia].
    + rewrite extend_other; [exact Hfr | exact Hrc].
Qed.

Lemma segment_choice_f32 : forall expected types cond res yes no rest env memory (flag : bool) steps branch_env yielded raw final_memory,
  env cond = flag_val flag ->
  segment_run Index64 cfg context YieldExit [ots_f32_rt] (if flag then yes else no) env memory steps
    (RegionEnd YieldExit [yielded]) branch_env final_memory ->
  branch_env yielded = f32_val raw -> raw_ok raw -> env res = None ->
  segment_run Index64 cfg context expected types (RegionDo (IfInstruction cond [res] [ots_f32_rt] yes no) rest)
    env memory (None :: steps ++ [None]) rest (extend env res (fb raw)) final_memory.
Proof.
  intros expected types cond res yes no rest env memory flag steps branch_env yielded raw final_memory
    Hcond Hbr Hyield Hraw Hfresh.
  eapply segment_if with (values := [fb raw]).
  - exact checked.
  - unfold lookup_scalar; rewrite Hcond; reflexivity.
  - apply flag_branch_check.
  - rewrite flag_branch_select; exact Hbr.
  - cbn [lookup_bindings]; rewrite Hyield; reflexivity.
  - cbn [runtime_arguments_check]; rewrite f32_check by exact Hraw; reflexivity.
  - cbn [bind_runtime_values]; rewrite bind_fresh_extend by exact Hfresh; reflexivity.
Qed.

Lemma segment_guard_void : forall expected types cond yes no rest env memory (flag : bool) steps branch_env final_memory,
  env cond = flag_val flag ->
  segment_run Index64 cfg context YieldExit [] (if flag then yes else no) env memory steps
    (RegionEnd YieldExit []) branch_env final_memory ->
  segment_run Index64 cfg context expected types (RegionDo (IfInstruction cond [] [] yes no) rest)
    env memory (None :: steps ++ [None]) rest env final_memory.
Proof.
  intros expected types cond yes no rest env memory flag steps branch_env final_memory Hcond Hbr.
  eapply segment_if with (values := []).
  - exact checked.
  - unfold lookup_scalar; rewrite Hcond; reflexivity.
  - apply flag_branch_check.
  - rewrite flag_branch_select; exact Hbr.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma segment_floating_step : forall expected types result op operands rest env memory args value local,
  lookup_bindings env operands = Returned args ->
  eval_floating Index64 op args = Returned value ->
  bind_fresh env result value = Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (FloatingInstruction result op operands) rest)
    env memory [None] rest local memory.
Proof.
  intros expected types result op operands rest env memory args value local Hlook Heval Hbind.
  apply segment_primitive; [reflexivity | exact checked | | intros; reflexivity].
  unfold eval_instruction_in_context; rewrite checked; cbn [bind_execution].
  rewrite Hlook; cbn [bind_execution].
  rewrite (eval_floating_in_reference _ _ _ _ _ Heval); cbn [bind_execution].
  rewrite Hbind; reflexivity.
Qed.

Lemma code_run_ots_arith_step : forall expected types s id_mul id_acc a b acc_in va vb vacc env memory,
  (gt_arith s = GtFma \/ gt_arith s = GtMulAdd) ->
  env a = f32_val va -> env b = f32_val vb -> env acc_in = f32_val vacc ->
  raw_ok va -> raw_ok vb -> raw_ok vacc ->
  env id_mul = None -> env id_acc = None ->
  id_mul <> acc_in -> id_acc <> id_mul ->
  exists steps env',
    code_run Index64 cfg context expected types (ots_s_arith_step (gt_arith s) id_mul id_acc a b acc_in)
      env memory steps env' memory /\
    run_events steps = [] /\
    (length steps <= 2)%nat /\
    env' id_acc = f32_val (gt_step s va vb vacc) /\
    (forall id, id <> id_mul -> id <> id_acc -> env' id = env id).
Proof.
  intros expected types s id_mul id_acc a b acc_in va vb vacc env memory
    [Hf | Hm] Ha Hb Hacc Hva Hvb Hvacc Hfm Hfa Hma Hne.
  - unfold ots_s_arith_step, gt_step; rewrite Hf.
    destruct (gt_fma_word_eval va vb vacc Hva Hvb Hvacc) as [_ Heval].
    exists [None], (extend env id_acc (fb (gt_fma_word va vb vacc))).
    repeat split.
    + apply code_run_single; intros rest.
      eapply segment_floating_step; [| exact Heval | apply bind_fresh_extend; exact Hfa].
      cbn [lookup_bindings]; rewrite Ha, Hb, Hacc; reflexivity.
    + cbn [length]; lia.
    + apply extend_same.
    + intros id _ H2; apply extend_other; exact H2.
  - unfold ots_s_arith_step, gt_step; rewrite Hm.
    destruct (gt_binary_word_eval ComputeMultiply va vb Hva Hvb) as [Hvm Hevalm].
    destruct (gt_binary_word_eval ComputeAdd vacc (gt_binary_word ComputeMultiply va vb) Hvacc Hvm) as [_ Hevala].
    set (env1 := extend env id_mul (fb (gt_binary_word ComputeMultiply va vb))).
    set (env2 := extend env1 id_acc (fb (gt_binary_word ComputeAdd vacc (gt_binary_word ComputeMultiply va vb)))).
    exists [None; None], env2.
    repeat split.
    + change [@None byte_access_event; None] with ([@None byte_access_event] ++ [None]).
      eapply code_run_cons.
      * intros rest; eapply segment_floating_step; [| exact Hevalm | apply bind_fresh_extend; exact Hfm].
        cbn [lookup_bindings]; rewrite Ha, Hb; reflexivity.
      * apply code_run_single; intros rest.
        eapply segment_floating_step; [| exact Hevala | apply bind_fresh_extend; unfold env1; rewrite extend_other; [exact Hfa | exact Hne]].
        cbn [lookup_bindings]; unfold env1.
        rewrite extend_other by (intro; subst; apply Hma; reflexivity).
        rewrite Hacc, extend_same; reflexivity.
    + cbn [length]; lia.
    + unfold env2; apply extend_same.
    + intros id H1 H2; unfold env2, env1; rewrite !extend_other by assumption; reflexivity.
Qed.

Lemma finish_step : forall env memory,
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) env FinishThread)
    memory [None] ThreadFinished memory.
Proof.
  intros env memory.
  econstructor; [| reflexivity | constructor].
  unfold step_thread; rewrite checked; reflexivity.
Qed.

End OtsSteps.
