(** * Word-level execution equivalence between serial AWQ and 32-lane AWQ.
    Defines [awq_word_terms_eval] (the 8 FP32 FMA operand pairs [(dequant_j, x_j)]
    for packed weight word [word]) and proves that:
    1. Under FP16 value premises on [scales] and [activation], every pair in
       [awq_eval_word_terms] is finite with [|u_dq * u_x| <= 2^(Bs + Bx + 4 + 298)].
    2. Executing [render_awq_eight_fmas] threads [fma_chain] over those 8 pairs
       and binds [ef_dequant] / [ef_x] to those exact pairs.
    3. Executing [render_awq_serial_word_body] at [word] and executing
       [render_awq_lane_fold] at [(chunk, lane)] with [sub_word = 0..3] both
       evaluate [awq_eval_word_terms] at [word = chunk*128 + lane*4 + sub_word]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Reals.Reals.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingMode FloatingCompute
  FloatingConversions FloatingValue FloatingOps FloatingNumericalBudget ExecutionOutcome
  RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext AccessEvents.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingUnits FloatingArithmetic HalfDotScalar.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains ReassociatedFmaFp16.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax FoldSteps Observer AwqSyntax AwqContext AwqTermBounds.
Import ListNotations.
Open Scope Z_scope.

(** ** Basic single-instruction inversion lemmas *)
Lemma awq_prefix_cons_inv : forall fuel iw cfg ctx insn rest env mem rem local final,
  eval_instruction_prefix fuel iw cfg ctx (insn :: rest) env mem = Returned (rem, (local, final)) ->
  exists fuel1 next mid,
    fuel = S fuel1 /\
    check_execution_context iw ctx = Returned tt /\
    eval_instruction_in_context iw cfg ctx fuel1 (eval_region_in_context fuel1 iw cfg ctx) insn env mem = Returned (next, mid) /\
    eval_instruction_prefix fuel1 iw cfg ctx rest next mid = Returned (rem, (local, final)).
Proof.
  intros fuel iw cfg ctx insn rest env mem rem local final H.
  cbn [eval_instruction_prefix] in H.
  destruct (check_execution_context iw ctx) as [[]| | | |] eqn:C;cbn [bind_execution] in H;try discriminate.
  destruct fuel as [|fuel1];[discriminate|].
  destruct (eval_instruction_in_context iw cfg ctx fuel1 (eval_region_in_context fuel1 iw cfg ctx) insn env mem)
    as [[next mid]| | | |] eqn:Step;cbn [bind_execution] in H;try discriminate.
  exists fuel1,next,mid;repeat split;assumption.
Qed.

Lemma awq_prefix_app_inv : forall l1 l2 fuel iw cfg ctx env mem rem local final,
  eval_instruction_prefix fuel iw cfg ctx (l1 ++ l2) env mem = Returned (rem, (local, final)) ->
  exists mid_fuel mid_env mid_mem,
    eval_instruction_prefix fuel iw cfg ctx l1 env mem = Returned (mid_fuel, (mid_env, mid_mem)) /\
    eval_instruction_prefix mid_fuel iw cfg ctx l2 mid_env mid_mem = Returned (rem, (local, final)).
Proof.
  induction l1 as [|h t IH];intros l2 fuel iw cfg ctx env mem rem local final H.
  - cbn [app] in H;exists fuel,env,mem;split;[reflexivity|exact H].
  - cbn [app] in H;destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ H) as [f1 [next [mid [-> [C [Step Rest]]]]]].
    destruct (IH l2 f1 iw cfg ctx next mid rem local final Rest) as [mf [me [mm [P1 P2]]]].
    exists mf,me,mm;split;[|exact P2].
    cbn [eval_instruction_prefix];rewrite C,Step;exact P1.
Qed.

Lemma awq_scalar_step_inv : forall iw cfg ctx fuel run r op args env mem next mid,
  eval_instruction_in_context iw cfg ctx fuel run (ScalarInstruction r op args) env mem = Returned (next, mid) ->
  mid = mem /\
  exists vals v,
    lookup_scalars env args = Returned vals /\
    eval_scalar iw op vals = Returned v /\
    env r = None /\
    next = (fun id => if Nat.eqb id r then Some (ScalarBinding v) else env id).
Proof.
  intros iw cfg ctx fuel run r op args env mem next mid H.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in H;try discriminate.
  destruct (lookup_scalars env args) as [vals| | | |] eqn:L;cbn [bind_execution] in H;try discriminate.
  destruct (eval_scalar iw op vals) as [v| | | |] eqn:E;cbn [bind_execution] in H;try discriminate.
  unfold bind_fresh in H;destruct (env r) eqn:Er;cbn [bind_execution] in H;[discriminate|].
  inversion H;subst;split;[reflexivity|exists vals,v;auto].
Qed.

Lemma awq_load_step_inv : forall iw cfg ctx fuel run r view idxs env mem next mid,
  eval_instruction_in_context iw cfg ctx fuel run (LoadInstruction r view idxs) env mem = Returned (next, mid) ->
  mid = mem /\
  exists vb ivals val,
    lookup_runtime_view env view = Returned vb /\
    lookup_scalars env idxs = Returned ivals /\
    eval_runtime_memref_load iw cfg (execution_access_context ctx) mem vb ivals = Returned val /\
    env r = None /\
    next = (fun id => if Nat.eqb id r then Some val else env id).
Proof.
  intros iw cfg ctx fuel run r view idxs env mem next mid H.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in H;try discriminate.
  destruct (lookup_runtime_view env view) as [vb| | | |] eqn:Ev;cbn [bind_execution] in H;try discriminate.
  destruct (lookup_scalars env idxs) as [ivals| | | |] eqn:L;cbn [bind_execution] in H;try discriminate.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) mem vb ivals) as [val| | | |] eqn:Ld;
    cbn [bind_execution] in H;try discriminate.
  unfold bind_fresh in H;destruct (env r) eqn:Er;cbn [bind_execution] in H;[discriminate|].
  inversion H;subst;split;[reflexivity|exists vb,ivals,val;auto].
Qed.

Lemma awq_float_step_inv : forall iw cfg ctx fuel run r op args env mem next mid,
  eval_instruction_in_context iw cfg ctx fuel run (FloatingInstruction r op args) env mem = Returned (next, mid) ->
  mid = mem /\
  exists vals val,
    lookup_bindings env args = Returned vals /\
    eval_floating_in (config_hardware cfg) iw op vals = Returned val /\
    env r = None /\
    next = (fun id => if Nat.eqb id r then Some val else env id).
Proof.
  intros iw cfg ctx fuel run r op args env mem next mid H.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in H;try discriminate.
  destruct (lookup_bindings env args) as [vals| | | |] eqn:L;cbn [bind_execution] in H;try discriminate.
  destruct (eval_floating_in (config_hardware cfg) iw op vals) as [val| | | |] eqn:Ev;cbn [bind_execution] in H;try discriminate.
  unfold bind_fresh in H;destruct (env r) eqn:Er;cbn [bind_execution] in H;[discriminate|].
  inversion H;subst;split;[reflexivity|exists vals,val;auto].
Qed.

(** ** Scalar evaluation helper lemmas *)
Lemma awq_make_bits_id : forall iw ty z,
  0 <= z < scalar_modulus iw ty ->
  make_bits iw ty z = Bits ty z.
Proof.
  intros iw ty z Hz;unfold make_bits,normalize_bits;rewrite Z.mod_small by exact Hz;reflexivity.
Qed.

Lemma awq_eval_scalar_idx_bin : forall iw op props x y v,
  0 <= x < scalar_modulus iw Index -> 0 <= y < scalar_modulus iw Index ->
  eval_scalar iw (awq_idx_bin op props) [Bits Index x; Bits Index y] = Returned v ->
  match op with
  | Add => v = make_bits iw Index (x + y)
  | Mul => v = make_bits iw Index (x * y)
  | DivU => y <> 0 /\ v = make_bits iw Index (x / y)
  | RemU => y <> 0 /\ v = make_bits iw Index (x mod y)
  | _ => True
  end.
Proof.
  intros iw op props x y v Hx Hy H;unfold eval_scalar in H.
  destruct (validate_scalar_operation iw _);[|discriminate].
  destruct (scalar_arguments_check iw _ _);[|discriminate].
  destruct op;cbn in H;try exact I;
    try (inversion H;reflexivity);
    try (destruct (y =? 0) eqn:Yz;[discriminate|apply Z.eqb_neq in Yz;inversion H;auto]).
Qed.

Lemma awq_eval_scalar_idx_const : forall iw c v,
  eval_scalar iw (awq_idx_const c) [] = Returned v ->
  v = make_bits iw Index c.
Proof.
  intros iw c v H;unfold eval_scalar in H.
  destruct (validate_scalar_operation iw _);[|discriminate].
  cbn in H;inversion H;reflexivity.
Qed.

Lemma awq_eval_scalar_i32_shru : forall iw x y v,
  0 <= x < 2^32 -> 0 <= y < 32 ->
  eval_scalar iw (awq_i32_bin ShiftRightU) [Bits (Integer W32) x; Bits (Integer W32) y] = Returned v ->
  v = Bits (Integer W32) (Z.shiftr x y).
Proof.
  intros iw x y v Hx Hy H;unfold eval_scalar in H.
  destruct (validate_scalar_operation iw _);[|discriminate].
  destruct (scalar_arguments_check iw _ _);[|discriminate].
  cbn in H;destruct (y <? 32) eqn:Ylt;[|apply Z.ltb_ge in Ylt;lia].
  inversion H;subst;apply awq_make_bits_id.
  change (scalar_modulus iw (Integer W32)) with (2^32).
  split;[apply Z.shiftr_nonneg;lia|].
  rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_lt_upper_bound;[apply Z.pow_pos_nonneg;lia|].
  assert (P:1 <= 2^y) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia).
  nia.
Qed.

Lemma awq_eval_scalar_i32_and15 : forall iw x v,
  0 <= x < 2^32 ->
  eval_scalar iw (awq_i32_bin And) [Bits (Integer W32) x; Bits (Integer W32) 15] = Returned v ->
  v = Bits (Integer W32) (Z.land x 15).
Proof.
  intros iw x v Hx H;unfold eval_scalar in H.
  destruct (validate_scalar_operation iw _);[|discriminate].
  destruct (scalar_arguments_check iw _ _);[|discriminate].
  cbn in H;inversion H;subst;apply awq_make_bits_id.
  change (scalar_modulus iw (Integer W32)) with (2^32).
  pose proof (Z.land_nonneg x 15) as Hnn.
  change 16 with (2^4).
  assert (L:Z.land x 15 < 16).
  { replace 15 with (Z.ones 4) by reflexivity;rewrite Z.land_ones by lia;apply Z.mod_pos_bound;lia. }
  lia.
Qed.

Lemma awq_eval_scalar_idx_castu : forall iw x v,
  0 <= x < 2^32 ->
  eval_scalar iw awq_idx_to_i32 [Bits Index x] = Returned v ->
  v = Bits (Integer W32) x.
Proof.
  intros iw x v Hx H;unfold eval_scalar in H.
  destruct (validate_scalar_operation iw _);[|discriminate].
  destruct (scalar_arguments_check iw _ _);[|discriminate].
  cbn in H;inversion H;subst;apply awq_make_bits_id;change (scalar_modulus iw (Integer W32)) with (2^32);exact Hx.
Qed.

Lemma awq_eval_sitofp_nibble : forall hw iw n val,
  0 <= n < 16 ->
  eval_floating_in hw iw awq_sitofp [ScalarBinding (Bits (Integer W32) n)] = Returned val ->
  val = fp32_binding (floating_compute_from_integer Binary32 NearestEven n).
Proof.
  intros hw iw n val Hn H;unfold awq_sitofp in H;cbn [eval_floating_in] in H.
  apply eval_floating_payload_returned in H;cbn [eval_floating_payload] in H.
  assert (Sb:signed_bits iw (Integer W32) n = n).
  { unfold signed_bits,normalize_bits,scalar_half,scalar_modulus;cbn [scalar_bits integer_bits].
    change (2^Z.of_nat 32) with 4294967296;change (2^Z.of_nat (32 - 1)) with 2147483648.
    rewrite Z.mod_small by lia;destruct (n >=? 2147483648) eqn:E;[rewrite Z.geb_leb in E;apply Z.leb_le in E;lia|reflexivity]. }
  rewrite Sb in H;inversion H;reflexivity.
Qed.

Lemma awq_eval_f32_bin : forall hw iw op a b val,
  eval_floating_in hw iw (FloatBinary Binary32 NearestEven op) [fp32_binding a; fp32_binding b] = Returned val ->
  exists r, floating_compute_binary Binary32 NearestEven op a b = Some r /\ val = fp32_binding r.
Proof.
  intros hw iw op a b val H;floating_in_reduce_in H.
  destruct (eval_float_binary_bits iw Binary32 NearestEven op a b val H) as [r [-> E]];eauto.
Qed.

Lemma awq_eval_extf : forall hw iw raw val,
  eval_floating_in hw iw FloatExtend [FloatingBinding (FloatBits Binary16 raw)] = Returned val ->
  exists ext, floating_compute_format Binary16 Binary32 NearestEven raw = Some ext /\ val = fp32_binding ext.
Proof.
  intros hw iw raw val H;floating_in_reduce_in H.
  destruct (eval_float_extend_bits iw raw val H) as [ext [-> E]];eauto.
Qed.

Lemma awq_eval_truncf : forall hw iw w val,
  eval_floating_in hw iw awq_truncf [fp32_binding w] = Returned val ->
  floating_raw_valid Binary32 w ->
  val = FloatingBinding (FloatBits Binary16 (fp16_trunc_word w)).
Proof.
  intros hw iw w val H _;unfold awq_truncf in H;floating_in_reduce_in H.
  destruct (eval_float_truncate_bits iw NearestEven w val H) as [h [-> E]].
  unfold fp16_trunc_word;rewrite E;reflexivity.
Qed.

(** ** Pure functional evaluation of one AWQ 8-nibble word *)
Definition awq_eval_nibble_term (packed:Z) (j:nat) (neg_zp scale x_word:Z) : option (Z * Z) :=
  let nibble := Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15 in
  let q32 := floating_compute_from_integer Binary32 NearestEven nibble in
  match floating_compute_binary Binary32 NearestEven ComputeAdd q32 neg_zp with
  | Some diff =>
    match floating_compute_binary Binary32 NearestEven ComputeMultiply scale diff with
    | Some dq => Some (dq, x_word)
    | None => None end
  | None => None
  end.

Definition awq_eval_zp_scale (iw:index_width) (cfg:byte_memory_config) (ctx:thread_execution_context)
  (mem:byte_memory) (qzeros_b scales_b:runtime_binding) (zbase sbase:Z) (word:Z)
  : option (Z * Z) :=
  let grp := word / 16 in
  let zchunk := grp / 8 in
  let zlane := grp mod 8 in
  match eval_runtime_memref_load iw cfg (execution_access_context ctx) mem qzeros_b [make_bits iw Index (zbase + zchunk)],
        eval_runtime_memref_load iw cfg (execution_access_context ctx) mem scales_b [make_bits iw Index (sbase + grp)] with
  | Returned (ScalarBinding (Bits (Integer W32) zw)),
    Returned (FloatingBinding (FloatBits Binary16 s16)) =>
    let zp := Z.land (Z.shiftr zw (4 * zlane)) 15 in
    let zp32 := floating_compute_from_integer Binary32 NearestEven zp in
    match floating_compute_binary Binary32 NearestEven ComputeMultiply zp32 awq_neg_one_word,
          floating_compute_format Binary16 Binary32 NearestEven s16 with
    | Some neg_zp, Some scale => Some (neg_zp, scale)
    | _, _ => None end
  | _, _ => None
  end.

Definition awq_eval_x_word (iw:index_width) (cfg:byte_memory_config) (ctx:thread_execution_context)
  (mem:byte_memory) (act_b:runtime_binding) (k:Z) : option Z :=
  match eval_runtime_memref_load iw cfg (execution_access_context ctx) mem act_b [Bits Index k] with
  | Returned (FloatingBinding (FloatBits Binary16 x16)) =>
    floating_compute_format Binary16 Binary32 NearestEven x16
  | _ => None
  end.

Fixpoint awq_eval_word_eight_go (iw:index_width) (cfg:byte_memory_config) (ctx:thread_execution_context)
  (mem:byte_memory) (act_b:runtime_binding) (packed neg_zp scale k:Z) (js:list nat) : option (list (Z * Z)) :=
  match js with
  | [] => Some []
  | j :: rest =>
    match awq_eval_x_word iw cfg ctx mem act_b (k + Z.of_nat j) with
    | Some xw =>
      match awq_eval_nibble_term packed j neg_zp scale xw,
            awq_eval_word_eight_go iw cfg ctx mem act_b packed neg_zp scale k rest with
      | Some item, Some tail => Some (item :: tail)
      | _, _ => None end
    | None => None end
  end.

Definition awq_eval_word_eight iw cfg ctx mem act_b packed neg_zp scale k :=
  awq_eval_word_eight_go iw cfg ctx mem act_b packed neg_zp scale k (seq 0 8).

Definition awq_eval_word_terms (iw:index_width) (cfg:byte_memory_config) (ctx:thread_execution_context)
  (mem:byte_memory) (qw_b qz_b sc_b act_b:runtime_binding) (wbase zbase sbase word:Z)
  : option (list (Z * Z)) :=
  match awq_eval_zp_scale iw cfg ctx mem qz_b sc_b zbase sbase word,
        eval_runtime_memref_load iw cfg (execution_access_context ctx) mem qw_b [make_bits iw Index (wbase + word)] with
  | Some (neg_zp, scale), Returned (ScalarBinding (Bits (Integer W32) packed)) =>
    awq_eval_word_eight iw cfg ctx mem act_b packed neg_zp scale (word * 8)
  | _, _ => None
  end.

Lemma awq_eval_word_eight_length : forall iw cfg ctx mem act_b packed neg_zp scale k ts,
  awq_eval_word_eight iw cfg ctx mem act_b packed neg_zp scale k = Some ts ->
  length ts = 8%nat.
Proof.
  intros iw cfg ctx mem act_b packed neg_zp scale k ts H;unfold awq_eval_word_eight in H.
  assert (Go:forall js out, awq_eval_word_eight_go iw cfg ctx mem act_b packed neg_zp scale k js = Some out -> length out = length js).
  { induction js as [|j rest IH];intros out E;[inversion E;reflexivity|].
    cbn in E;destruct (awq_eval_x_word _ _ _ _ _ _);[|discriminate].
    destruct (awq_eval_nibble_term _ _ _ _ _);[|discriminate].
    destruct (awq_eval_word_eight_go _ _ _ _ _ _ _ _ _ rest) eqn:Er;[|discriminate].
    inversion E;subst;cbn;f_equal;apply IH;reflexivity. }
  apply Go in H;rewrite H;reflexivity.
Qed.

(** ** Under FP16 value premises, every word's 8 terms are finite and bounded *)
Lemma awq_land_15_range : forall x, 0 <= Z.land x 15 < 16.
Proof.
  intros x;split.
  - apply Z.land_nonneg;right;lia.
  - change 16 with (2^4);replace 15 with (Z.ones 4) by reflexivity.
    rewrite Z.land_ones by lia;apply Z.mod_pos_bound;lia.
Qed.

Lemma awq_half_load_valid : forall iw cfg ctx mem view idx raw,
  eval_runtime_memref_load iw cfg ctx mem (FloatingMemrefBinding Binary16 view) [Bits Index idx] =
    Returned (FloatingBinding (FloatBits Binary16 raw)) ->
  floating_raw_valid Binary16 raw.
Proof.
  intros iw cfg ctx mem view idx raw H.
  destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ H) as [r [Eq [Val _]]];inversion Eq;subst;exact Val.
Qed.

Theorem awq_word_terms_bounded : forall iw cfg ctx mem qw_b qz_b sc_v act_v wbase zbase sbase word Bs Bx ts,
  -24 <= Bs <= 16 -> -24 <= Bx <= 16 ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) mem sc_v idx = Some raw ->
    half_value_premise_wordb Bs raw = true) ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) mem act_v idx = Some raw ->
    half_value_premise_wordb Bx raw = true) ->
  awq_eval_word_terms iw cfg ctx mem qw_b qz_b
    (FloatingMemrefBinding Binary16 sc_v) (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase word = Some ts ->
  Forall (fun t => term_finiteb t = true /\ Z.abs (term_product t) <= 2^(Bs + Bx + 4 + 298)) ts.
Proof.
  intros iw cfg ctx mem qw_b qz_b sc_v act_v wbase zbase sbase word Bs Bx ts HBs HBx Hsc Hact Heval.
  unfold awq_eval_word_terms,awq_eval_zp_scale in Heval.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) mem qz_b _)
    as [[ [ [ [| | | |] | ] zw | ] | | | ]| | | |] eqn:Lqz;try discriminate.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) mem (FloatingMemrefBinding Binary16 sc_v) _)
    as [[ | | [ [| | | | ] s16 | ] | ]| | | |] eqn:Lsc;try discriminate.
  destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply _ awq_neg_one_word) as [neg_zp|] eqn:Hneg;[|discriminate].
  destruct (floating_compute_format Binary16 Binary32 NearestEven s16) as [scale|] eqn:Hscale;[|discriminate].
  destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) mem qw_b _)
    as [[ [ [ [| | | |] | ] packed | ] | | | ]| | | |] eqn:Lqw;try discriminate.
  assert (ScVal:floating_raw_valid Binary16 s16) by (eapply awq_half_load_valid;exact Lsc).
  assert (ScPrem:half_value_premise_wordb Bs s16 = true).
  { apply (Hsc (normalize_bits iw Index (sbase + word / 16)) s16);unfold half_premise_word;unfold make_bits in Lsc;rewrite Lsc;reflexivity. }
  destruct (half_value_premise_extend_units Bs s16 scale ScVal ScPrem Hscale) as [us [Us [_ Bscale]]].
  unfold awq_eval_word_eight in Heval.
  assert (Go:forall js out,
    awq_eval_word_eight_go iw cfg ctx mem (FloatingMemrefBinding Binary16 act_v) packed neg_zp scale (word * 8) js = Some out ->
    Forall (fun t => term_finiteb t = true /\ Z.abs (term_product t) <= 2^(Bs + Bx + 4 + 298)) out).
  { induction js as [|j rest IH];intros out E;[inversion E;constructor|].
    cbn [awq_eval_word_eight_go] in E.
    destruct (awq_eval_x_word iw cfg ctx mem (FloatingMemrefBinding Binary16 act_v) (word * 8 + Z.of_nat j)) as [xw|] eqn:Lxw;[|discriminate].
    destruct (awq_eval_nibble_term packed j neg_zp scale xw) as [item|] eqn:Hpair;[|discriminate].
    destruct (awq_eval_word_eight_go _ _ _ _ _ _ _ _ _ rest) as [tail|] eqn:Htail;[|discriminate].
    inversion E;subst out;constructor;[|apply IH;reflexivity].
    unfold awq_eval_x_word in Lxw.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) mem (FloatingMemrefBinding Binary16 act_v) _)
      as [[ | | [ [| | | | ] x16 | ] | ]| | | |] eqn:Lx16;try discriminate.
    assert (Xval:floating_raw_valid Binary16 x16) by (eapply awq_half_load_valid;exact Lx16).
    assert (Xprem:half_value_premise_wordb Bx x16 = true).
    { apply (Hact (word * 8 + Z.of_nat j) x16);unfold half_premise_word;rewrite Lx16;reflexivity. }
    destruct (half_value_premise_extend_units Bx x16 xw Xval Xprem Lxw) as [ux [Ux [Bux _]]].
    unfold awq_eval_nibble_term in Hpair.
    destruct (floating_compute_binary Binary32 NearestEven ComputeAdd _ neg_zp) as [diff|] eqn:Hdiff;[|discriminate].
    destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply scale diff) as [dq|] eqn:Hdq;[|discriminate].
    inversion Hpair;subst item.
    destruct (awq_nibble_diff_units _ _ neg_zp diff (awq_land_15_range _) (awq_land_15_range _) Hneg Hdiff) as [ud [Ud Bdiff]].
    destruct (awq_dequant_units Bs scale diff dq us ud HBs Us Ud Bscale Bdiff Hdq) as [udq [Udq Budq]].
    unfold term_finiteb,term_product;cbn [fst snd];rewrite Udq,Ux;split;[reflexivity|].
    rewrite Z.abs_mul.
    replace (Bs + Bx + 4 + 298) with ((Bs + 4 + 149) + (Bx + 149)) by lia.
    rewrite Z.pow_add_r by lia.
    apply Z.mul_le_mono_nonneg;[apply Z.abs_nonneg|exact Budq|apply Z.abs_nonneg|lia]. }
  apply Go in Heval;exact Heval.
Qed.
