(** * Execution of the shared 8-FMA suffix, serial AWQ word body, and 32-lane fold.
    Proves that both the serial word loop body and each candidate lane's 4-word
    inner loop evaluate [awq_eval_word_terms] and thread [fma_chain] over the
    exact same 8-element word term lists. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingMode FloatingCompute
  FloatingConversions FloatingValue FloatingOps ExecutionOutcome
  RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR RuntimeStructured Structured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext Tf32MmaContraction.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax FoldSteps Observer AwqSyntax AwqContext AwqTermBounds AwqWordExec.
Import ListNotations.
Open Scope Z_scope.

(** ** Helper: any scalar memref load returns non-poison [Bits ty raw] *)
Lemma awq_runtime_scalar_load_bits : forall iw cfg ctx mem vb args sv,
  eval_runtime_memref_load iw cfg ctx mem vb args = Returned (ScalarBinding sv) ->
  exists ty raw, sv = Bits ty raw /\ 0 <= raw < scalar_modulus iw ty.
Proof.
  intros iw cfg ctx mem vb args sv H.
  destruct vb as [|d| |fmt d].
  - unfold eval_runtime_memref_load,traced_runtime_memref_load in H;cbn in H;discriminate.
  - rewrite runtime_integer_load_compatibility in H.
    destruct (eval_memref_load iw cfg ctx mem d args) as [v| | | |] eqn:Hm;cbn [bind_execution] in H;try discriminate.
    inversion H;subst v.
    unfold eval_memref_load in Hm.
    destruct (admit_descriptor iw cfg mem d) as [[]| | | |];cbn [bind_execution] in Hm;try discriminate.
    destruct (resolve_memref_access iw d args) as [off| | | |];cbn [bind_execution] in Hm;try discriminate.
    unfold eval_byte_load in Hm.
    destruct (mem (view_allocation d)) as [a|];[|discriminate].
    destruct (allocation_validb cfg a);[|discriminate].
    destruct (byte_access_check cfg ctx ReadAccess a off (view_element d));[|discriminate].
    destruct (read_bytes (allocation_cells a) off (storage_bytes (view_element d))) as [bs| | | |];cbn [bind_execution] in Hm;try discriminate.
    inversion Hm;subst;unfold make_bits,normalize_bits.
    exists (storage_type (view_element d)),(decode_integer (config_byte_order cfg) bs mod scalar_modulus iw (storage_type (view_element d))).
    split;[reflexivity|apply Z.mod_pos_bound;apply scalar_modulus_positive].
  - unfold eval_runtime_memref_load,traced_runtime_memref_load in H;cbn in H;discriminate.
  - destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ H) as [? [Eq _]];discriminate.
Qed.

(** ** Helper: extracting [Integer W32] and [0 <= x < 2^32] from a successful i32 [ShiftRightU] on [Bits] *)
Lemma awq_shru_lhs_inv : forall iw ty x y v,
  0 <= y < 32 ->
  eval_scalar iw (awq_i32_bin ShiftRightU) [Bits ty x; Bits (Integer W32) y] = Returned v ->
  ty = Integer W32 /\ 0 <= x < 2^32 /\ v = Bits (Integer W32) (Z.shiftr x y).
Proof.
  intros iw ty x y v Hy H;unfold eval_scalar in H.
  destruct (validate_scalar_operation iw _);[|discriminate].
  destruct (scalar_arguments_check iw _ _) eqn:Chk;[|discriminate].
  destruct ty as [w|];[destruct w|];cbn in Chk;try discriminate.
  apply andb_true_iff in Chk;destruct Chk as [Hx _].
  apply andb_true_iff in Hx;destruct Hx as [Hx0 Hx1];
    apply Z.leb_le in Hx0;apply Z.ltb_lt in Hx1;change (2^Z.of_nat 32) with (2^32) in Hx1.
  repeat split;[lia|lia|].
  cbn in H;destruct (y <? 32) eqn:Ylt;[|apply Z.ltb_ge in Ylt;lia].
  inversion H;subst;apply awq_make_bits_id.
  change (scalar_modulus iw (Integer W32)) with (2^32).
  split;[apply Z.shiftr_nonneg;lia|].
  rewrite Z.shiftr_div_pow2 by lia;apply Z.div_lt_upper_bound;[apply Z.pow_pos_nonneg;lia|].
  assert (P:1 <= 2^y) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia);nia.
Qed.

Definition existing_bindings_preserved (env1 env2 : runtime_environment) : Prop :=
  forall id v, env1 id = Some v -> env2 id = Some v.

(** ** Stepping through [awq_unpack_one] for a list of indices *)
Lemma awq_unpack_one_exec : forall fuel iw cfg ctx ef j env mem rem local final packed,
  0 <= packed < 2^32 -> (j < 8)%nat ->
  env (ef_packed ef) = Some (ScalarBinding (Bits (Integer W32) packed)) ->
  env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
  env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j))) ->
  eval_instruction_prefix fuel iw cfg ctx (awq_unpack_one ef j) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  local (nth j (ef_nibble ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15))) /\
  existing_bindings_preserved env local.
Proof.
  intros fuel iw cfg ctx ef j env mem rem local final packed Hpk Hj Ep Em Esh Run.
  unfold awq_unpack_one in Run.
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [-> [_ [S1 R1]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs1 [v1 [L1 [E1 [F1 ->]]]]]].
  cbn [lookup_scalars] in L1;rewrite Ep,Esh in L1;cbn [bind_execution] in L1;inversion L1;subst vs1.
  assert (Hy:0 <= 4 * Z.of_nat j < 32) by lia.
  pose proof (awq_eval_scalar_i32_shru _ _ _ _ Hpk Hy E1) as ->.
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [-> [_ [S2 R2]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [vs2 [v2 [L2 [E2 [F2 ->]]]]]].
  cbn [eval_instruction_prefix] in R2;inversion R2;subst.
  assert (NeqM:ef_mask ef <> nth j (ef_shifted ef) 0%nat) by (intros H;rewrite H,F1 in Em;discriminate).
  cbn [lookup_scalars] in L2;rewrite Nat.eqb_refl in L2;
    destruct (Nat.eqb (ef_mask ef) (nth j (ef_shifted ef) 0%nat)) eqn:EmEq;[apply Nat.eqb_eq in EmEq;contradiction|].
  rewrite Em in L2;cbn [bind_execution] in L2;inversion L2;subst vs2.
  assert (ShRange:0 <= Z.shiftr packed (4 * Z.of_nat j) < 2^32).
  { split;[apply Z.shiftr_nonneg;lia|].
    rewrite Z.shiftr_div_pow2 by lia;apply Z.div_lt_upper_bound;[apply Z.pow_pos_nonneg;lia|].
    assert (P:1 <= 2^(4 * Z.of_nat j)) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia);nia. }
  apply awq_eval_scalar_i32_and15 in E2;[|exact ShRange];subst v2.
  split;[reflexivity|split;[rewrite Nat.eqb_refl;reflexivity|]].
  intros id v Hid.
  destruct (Nat.eqb id (nth j (ef_nibble ef) 0%nat)) eqn:En;[apply Nat.eqb_eq in En;subst;
    destruct (Nat.eqb _ _) in F2;[discriminate|congruence]|].
  destruct (Nat.eqb id (nth j (ef_shifted ef) 0%nat)) eqn:Es;[apply Nat.eqb_eq in Es;subst;congruence|exact Hid].
Qed.

Lemma awq_unpack_list_exec : forall js fuel iw cfg ctx ef env mem rem local final packed,
  0 <= packed < 2^32 ->
  Forall (fun j => (j < 8)%nat) js ->
  env (ef_packed ef) = Some (ScalarBinding (Bits (Integer W32) packed)) ->
  env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
  (forall j, (j < 8)%nat -> env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))) ->
  eval_instruction_prefix fuel iw cfg ctx (flat_map (awq_unpack_one ef) js) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  (forall j, In j js -> local (nth j (ef_nibble ef) 0%nat) =
    Some (ScalarBinding (Bits (Integer W32) (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15)))) /\
  existing_bindings_preserved env local.
Proof.
  induction js as [|j rest IH];intros fuel iw cfg ctx ef env mem rem local final packed Hpk Hjs Ep Em Esh Run.
  - cbn [flat_map eval_instruction_prefix] in Run;inversion Run;subst;repeat split;[intros ? []|intros ? ? H;exact H].
  - inversion Hjs as [|? ? Hj Hrest];subst.
    cbn [flat_map] in Run;destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [mf [me [mm [P1 P2]]]].
    destruct (awq_unpack_one_exec _ _ _ _ _ _ _ _ _ _ _ _ Hpk Hj Ep Em (Esh j Hj) P1) as [-> [Hnib Pres1]].
    destruct (IH mf iw cfg ctx ef me mem rem local final packed Hpk Hrest (Pres1 _ _ Ep) (Pres1 _ _ Em)
      (fun k Hk => Pres1 _ _ (Esh k Hk)) P2) as [-> [Hnibs Pres2]].
    split;[reflexivity|split;[|intros id v H;apply Pres2,Pres1;exact H]].
    intros k [<-|Hk];[apply Pres2;exact Hnib|apply Hnibs;exact Hk].
Qed.

(** ** Stepping through [awq_sitofp_one] for a list of indices *)
Lemma awq_sitofp_list_exec : forall js fuel iw cfg ctx ef env mem rem local final packed,
  (forall j, In j js -> env (nth j (ef_nibble ef) 0%nat) =
    Some (ScalarBinding (Bits (Integer W32) (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15)))) ->
  eval_instruction_prefix fuel iw cfg ctx (map (awq_sitofp_one ef) js) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  (forall j, In j js -> local (nth j (ef_q ef) 0%nat) =
    Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15)))) /\
  existing_bindings_preserved env local.
Proof.
  induction js as [|j rest IH];intros fuel iw cfg ctx ef env mem rem local final packed Hnib Run.
  - cbn [map eval_instruction_prefix] in Run;inversion Run;subst;repeat split;[intros ? []|intros ? ? H;exact H].
  - cbn [map] in Run;destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [-> [_ [S1 R1]]]]]].
    destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs [v [L1 [Ev1 [F1 ->]]]]]].
    cbn [lookup_bindings] in L1;rewrite (Hnib j (or_introl eq_refl)) in L1;cbn [bind_execution] in L1;inversion L1;subst vs.
    apply awq_eval_sitofp_nibble in Ev1;[|apply awq_land_15_range];subst v.
    assert (Pres1:existing_bindings_preserved env
      (fun id => if Nat.eqb id (nth j (ef_q ef) 0%nat)
        then Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15)))
        else env id)).
    { intros id w Hw;destruct (Nat.eqb id (nth j (ef_q ef) 0%nat)) eqn:Eq;[apply Nat.eqb_eq in Eq;subst;congruence|exact Hw]. }
    destruct (IH f1 iw cfg ctx ef _ mem rem local final packed (fun k Hk => Pres1 _ _ (Hnib k (or_intror Hk))) R1)
      as [-> [Hqs Pres2]].
    split;[reflexivity|split;[|intros id w Hw;apply Pres2,Pres1;exact Hw]].
    intros k [<-|Hk];[apply Pres2;rewrite Nat.eqb_refl;reflexivity|apply Hqs;exact Hk].
Qed.

(** ** Stepping through one FMA step [awq_fma_step_insns ef j] *)
Lemma awq_fma_step_exec : forall fuel iw cfg ctx ef j env mem rem local final
  packed neg_zp scale k acc act_v,
  0 <= k -> k + Z.of_nat j < scalar_modulus iw Index ->
  env (ef_k ef) = Some (ScalarBinding (Bits Index k)) ->
  env (ef_scale ef) = Some (fp32_binding scale) ->
  env (ef_neg_zp ef) = Some (fp32_binding neg_zp) ->
  lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  env (nth j (ef_q ef) 0%nat) = Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15))) ->
  env (match j with O => ef_acc_in ef | S p => nth p (ef_sum ef) 0%nat end) = Some (fp32_binding acc) ->
  eval_instruction_prefix fuel iw cfg ctx (awq_fma_step_insns ef j) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  exists dq xw,
    awq_eval_x_word iw cfg ctx mem (FloatingMemrefBinding Binary16 act_v) (k + Z.of_nat j) = Some xw /\
    awq_eval_nibble_term packed j neg_zp scale xw = Some (dq, xw) /\
    local (nth j (ef_dequant ef) 0%nat) = Some (fp32_binding dq) /\
    local (nth j (ef_x ef) 0%nat) = Some (fp32_binding xw) /\
    local (nth j (ef_sum ef) 0%nat) = Some (fp32_binding (fp32_fma_word dq xw acc)) /\
    existing_bindings_preserved env local.
Proof.
  intros fuel iw cfg ctx ef j env mem rem local final packed neg_zp scale k acc act_v Hk Hkmax Ek Esc Enzp Eact Eq Eacc Run.
  unfold awq_fma_step_insns in Run.
  (* 1. diff = q + neg_zp *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [-> [_ [S1 R1]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs1 [v1 [L1 [Ev1 [F1 ->]]]]]].
  cbn [lookup_bindings] in L1;rewrite Eq,Enzp in L1;cbn [bind_execution] in L1;inversion L1;subst vs1.
  destruct (awq_eval_f32_bin _ _ _ _ _ _ Ev1) as [diff [Hdiff ->]].
  assert (Pres1:existing_bindings_preserved env (fun id => if Nat.eqb id (nth j (ef_diff ef) 0%nat) then Some (fp32_binding diff) else env id)).
  { intros id w Hw;destruct (Nat.eqb id _) eqn:E;[apply Nat.eqb_eq in E;subst;congruence|exact Hw]. }
  (* 2. dequant = scale * diff *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [-> [_ [S2 R2]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [vs2 [v2 [L2 [Ev2 [F2 ->]]]]]].
  cbn [lookup_bindings] in L2;rewrite (Pres1 _ _ Esc),Nat.eqb_refl in L2;cbn [bind_execution] in L2;inversion L2;subst vs2.
  destruct (awq_eval_f32_bin _ _ _ _ _ _ Ev2) as [dq [Hdq ->]].
  set (e2':=fun id => if Nat.eqb id (nth j (ef_dequant ef) 0%nat) then Some (fp32_binding dq)
                      else if Nat.eqb id (nth j (ef_diff ef) 0%nat) then Some (fp32_binding diff) else env id) in *.
  assert (Pres2:existing_bindings_preserved env e2').
  { intros id w Hw;unfold e2';destruct (Nat.eqb id (nth j (ef_dequant ef) 0%nat)) eqn:E;[apply Nat.eqb_eq in E;subst;
      pose proof (Pres1 _ _ Hw) as H1;cbn beta in H1;congruence|apply Pres1;exact Hw]. }
  assert (Edq:e2' (nth j (ef_dequant ef) 0%nat) = Some (fp32_binding dq)) by (unfold e2';rewrite Nat.eqb_refl;reflexivity).
  (* 3. optional offset + index *)
  assert (AddrStep:exists f3 e3,
    e3 (match j with O => ef_k ef | S p => nth p (ef_indices ef) 0%nat end) = Some (ScalarBinding (Bits Index (k + Z.of_nat j))) /\
    existing_bindings_preserved e2' e3 /\
    eval_instruction_prefix f3 iw cfg ctx
      [LoadInstruction (nth j (ef_x16 ef) 0%nat) (ef_activation ef) [match j with O => ef_k ef | S p => nth p (ef_indices ef) 0%nat end];
       FloatingInstruction (nth j (ef_x ef) 0%nat) FloatExtend [nth j (ef_x16 ef) 0%nat];
       FloatingInstruction (nth j (ef_sum ef) 0%nat) fma_fma [nth j (ef_dequant ef) 0%nat; nth j (ef_x ef) 0%nat;
         match j with O => ef_acc_in ef | S p => nth p (ef_sum ef) 0%nat end]] e3 mem = Returned (rem, (local, final))).
  { destruct j as [|p].
    - exists f2,e2';split;[rewrite Z.add_0_r;apply Pres2;exact Ek|split;[intros ? ? H;exact H|exact R2]].
    - cbn [app] in R2.
      destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R2) as [fa [ea [ma [-> [_ [Sa Ra]]]]]].
      destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Sa) as [-> [vsa [va [La [Eva [Fa ->]]]]]].
      cbn [lookup_scalars] in La;inversion La;subst vsa.
      apply awq_eval_scalar_idx_const in Eva;subst va.
      assert (PresA:existing_bindings_preserved e2' (fun id => if Nat.eqb id (nth p (ef_offsets ef) 0%nat) then Some (ScalarBinding (make_bits iw Index (Z.of_nat (S p)))) else e2' id)).
      { intros id w Hw;destruct (Nat.eqb id _) eqn:E;[apply Nat.eqb_eq in E;subst;congruence|exact Hw]. }
      destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Ra) as [fb [eb [mb [-> [_ [Sb Rb]]]]]].
      destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Sb) as [-> [vsb [vb [Lb [Evb [Fb ->]]]]]].
      cbn [lookup_scalars] in Lb;rewrite (PresA _ _ (Pres2 _ _ Ek)),Nat.eqb_refl in Lb;cbn [bind_execution] in Lb;inversion Lb;subst vsb.
      rewrite awq_make_bits_id in Evb by lia.
      apply awq_eval_scalar_idx_bin in Evb;[|lia|lia];subst vb.
      rewrite awq_make_bits_id in Rb by lia.
      exists fb,(fun id => if Nat.eqb id (nth p (ef_indices ef) 0%nat) then Some (ScalarBinding (Bits Index (k + Z.of_nat (S p))))
                           else if Nat.eqb id (nth p (ef_offsets ef) 0%nat) then Some (ScalarBinding (make_bits iw Index (Z.of_nat (S p)))) else e2' id).
      split;[rewrite Nat.eqb_refl;reflexivity|split;[|exact Rb]].
      intros id w Hw;destruct (Nat.eqb id (nth p (ef_indices ef) 0%nat)) eqn:E;[apply Nat.eqb_eq in E;subst;pose proof (PresA _ _ Hw) as H1;cbn beta in H1;congruence|apply PresA;exact Hw]. }
  destruct AddrStep as [f3 [e3 [Exidx [Pres3 R3]]]].
  (* 4. x16 = load activation[x_idx] *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R3) as [f4 [e4 [m4 [-> [_ [S4 R4]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S4) as [-> [vb [ivs [v4 [Lv [Li [Ld [F4 ->]]]]]]]].
  assert (VbEq:vb = FloatingMemrefBinding Binary16 act_v).
  { unfold lookup_runtime_view in Lv,Eact.
    destruct (env (ef_activation ef)) as [av|] eqn:Eav;[|discriminate].
    rewrite (Pres3 _ _ (Pres2 _ _ Eav)) in Lv;congruence. }
  subst vb.
  cbn [lookup_scalars] in Li;rewrite Exidx in Li;cbn [bind_execution] in Li;inversion Li;subst ivs.
  destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ Ld) as [x16 [-> [_ _]]].
  assert (Pres4:existing_bindings_preserved e3 (fun id => if Nat.eqb id (nth j (ef_x16 ef) 0%nat) then Some (FloatingBinding (FloatBits Binary16 x16)) else e3 id)).
  { intros id w Hw;destruct (Nat.eqb id _) eqn:E;[apply Nat.eqb_eq in E;subst;congruence|exact Hw]. }
  (* 5. x = extf x16 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R4) as [f5 [e5 [m5 [-> [_ [S5 R5]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S5) as [-> [vs5 [v5 [L5 [Ev5 [F5 ->]]]]]].
  cbn [lookup_bindings] in L5;rewrite Nat.eqb_refl in L5;cbn [bind_execution] in L5;inversion L5;subst vs5.
  destruct (awq_eval_extf _ _ _ _ Ev5) as [xw [Hxw ->]].
  assert (Pres5:existing_bindings_preserved e3 (fun id => if Nat.eqb id (nth j (ef_x ef) 0%nat) then Some (fp32_binding xw)
                                                          else if Nat.eqb id (nth j (ef_x16 ef) 0%nat) then Some (FloatingBinding (FloatBits Binary16 x16)) else e3 id)).
  { intros id w Hw;destruct (Nat.eqb id (nth j (ef_x ef) 0%nat)) eqn:E;[apply Nat.eqb_eq in E;subst;pose proof (Pres4 _ _ Hw) as H1;cbn beta in H1;congruence|apply Pres4;exact Hw]. }
  (* 6. sum = fma dequant x acc *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R5) as [f6 [e6 [m6 [-> [_ [S6 R6]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S6) as [-> [vs6 [v6 [L6 [Ev6 [F6 ->]]]]]].
  cbn [eval_instruction_prefix] in R6;inversion R6;subst.
  cbn [lookup_bindings] in L6.
  rewrite (Pres5 _ _ (Pres3 _ _ Edq)),Nat.eqb_refl,(Pres5 _ _ (Pres3 _ _ (Pres2 _ _ Eacc))) in L6.
  cbn [bind_execution] in L6;inversion L6;subst vs6.
  apply fma_instruction_words in Ev6;subst v6.
  assert (Pres6:existing_bindings_preserved e3 (fun id => if Nat.eqb id (nth j (ef_sum ef) 0%nat) then Some (fp32_binding (fp32_fma_word dq xw acc))
                                                          else if Nat.eqb id (nth j (ef_x ef) 0%nat) then Some (fp32_binding xw)
                                                          else if Nat.eqb id (nth j (ef_x16 ef) 0%nat) then Some (FloatingBinding (FloatBits Binary16 x16)) else e3 id)).
  { intros id w Hw;destruct (Nat.eqb id (nth j (ef_sum ef) 0%nat)) eqn:E;[apply Nat.eqb_eq in E;subst;pose proof (Pres5 _ _ Hw) as H1;cbn beta in H1;congruence|apply Pres5;exact Hw]. }
  assert (ExPres:existing_bindings_preserved env (fun id => if Nat.eqb id (nth j (ef_sum ef) 0%nat) then Some (fp32_binding (fp32_fma_word dq xw acc))
                                                          else if Nat.eqb id (nth j (ef_x ef) 0%nat) then Some (fp32_binding xw)
                                                          else if Nat.eqb id (nth j (ef_x16 ef) 0%nat) then Some (FloatingBinding (FloatBits Binary16 x16)) else e3 id)).
  { intros id w Hw;apply Pres6,Pres3,Pres2;exact Hw. }
  split;[reflexivity|exists dq,xw;repeat split].
  - unfold awq_eval_x_word;rewrite Ld;exact Hxw.
  - unfold awq_eval_nibble_term;cbv zeta;cbn [Z.mul Pos.mul];rewrite Hdiff,Hdq;reflexivity.
  - apply Pres6,Pres3;exact Edq.
  - destruct (Nat.eqb (nth j (ef_x ef) 0%nat) (nth j (ef_sum ef) 0%nat)) eqn:E.
    + apply Nat.eqb_eq in E;rewrite <-E in F6;rewrite Nat.eqb_refl in F6;discriminate.
    + rewrite Nat.eqb_refl;reflexivity.
  - rewrite Nat.eqb_refl;reflexivity.
  - exact ExPres.
Qed.

(** ** Stepping through [flat_map (awq_fma_step_insns ef) (seq start len)] *)
Lemma awq_fma_steps_seq_exec : forall len start fuel iw cfg ctx ef env mem rem local final
  packed neg_zp scale k acc act_v,
  (len > 0)%nat ->
  0 <= k -> k + Z.of_nat (start + len - 1) < scalar_modulus iw Index ->
  env (ef_k ef) = Some (ScalarBinding (Bits Index k)) ->
  env (ef_scale ef) = Some (fp32_binding scale) ->
  env (ef_neg_zp ef) = Some (fp32_binding neg_zp) ->
  lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  (forall j, (start <= j < start + len)%nat ->
    env (nth j (ef_q ef) 0%nat) = Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15)))) ->
  env (match start with O => ef_acc_in ef | S p => nth p (ef_sum ef) 0%nat end) = Some (fp32_binding acc) ->
  eval_instruction_prefix fuel iw cfg ctx (flat_map (awq_fma_step_insns ef) (seq start len)) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  exists ts,
    awq_eval_word_eight_go iw cfg ctx mem (FloatingMemrefBinding Binary16 act_v) packed neg_zp scale k (seq start len) = Some ts /\
    local (nth (start + len - 1) (ef_sum ef) 0%nat) = Some (fp32_binding (fma_chain acc ts)) /\
    (forall idx, (idx < len)%nat ->
      let '(dq, xw) := nth idx ts (0, 0) in
      local (nth (start + idx) (ef_dequant ef) 0%nat) = Some (fp32_binding dq) /\
      local (nth (start + idx) (ef_x ef) 0%nat) = Some (fp32_binding xw)) /\
    existing_bindings_preserved env local.
Proof.
  induction len as [|len' IH];intros start fuel iw cfg ctx ef env mem rem local final packed neg_zp scale k acc act_v
    Hlen Hk Hkmax Ek Esc Enzp Eact Eqs Eacc Run;[lia|].
  cbn [seq flat_map] in Run.
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [mf [me [mm [P1 P2]]]].
  destruct (awq_fma_step_exec fuel iw cfg ctx ef start env mem mf me mm packed neg_zp scale k acc act_v
    Hk ltac:(lia) Ek Esc Enzp Eact (Eqs start ltac:(lia)) Eacc P1)
    as [-> [dq [xw [Hxw [Hnt [Edq [Ex [Esum Pres1]]]]]]]].
  destruct len' as [|len''].
  - cbn [seq flat_map eval_instruction_prefix] in P2;inversion P2;subst.
    split;[reflexivity|exists [(dq, xw)];repeat split].
    + cbn [seq awq_eval_word_eight_go];rewrite Hxw,Hnt;reflexivity.
    + replace (start + 1 - 1)%nat with start by lia;exact Esum.
    + intros idx Hidx;assert (idx = 0%nat) by lia;subst idx;rewrite Nat.add_0_r;cbn [nth];split;[exact Edq|exact Ex].
    + exact Pres1.
  - assert (Eact1:lookup_runtime_view me (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v)).
    { unfold lookup_runtime_view in *;destruct (env (ef_activation ef)) as [av|] eqn:Eav;[|discriminate].
      rewrite (Pres1 _ _ Eav);exact Eact. }
    destruct (IH (S start) mf iw cfg ctx ef me mem rem local final packed neg_zp scale k (fp32_fma_word dq xw acc) act_v
      ltac:(lia) Hk ltac:(lia) (Pres1 _ _ Ek) (Pres1 _ _ Esc) (Pres1 _ _ Enzp) Eact1
      (fun j Hj => Pres1 _ _ (Eqs j ltac:(lia))) Esum P2)
      as [-> [ts_rest [Hrest [Efin [Eitems Pres2]]]]].
    split;[reflexivity|exists ((dq, xw) :: ts_rest);repeat split].
    + change (seq start (S (S len''))) with (start :: seq (S start) (S len''));
      cbn [awq_eval_word_eight_go];rewrite Hxw,Hnt,Hrest;reflexivity.
    + replace (start + S (S len'') - 1)%nat with (S start + S len'' - 1)%nat by lia;exact Efin.
    + intros idx Hidx;destruct idx as [|idx'].
      * rewrite Nat.add_0_r;cbn [nth];split;apply Pres2;assumption.
      * cbn [nth];replace (start + S idx')%nat with (S start + idx')%nat by lia;apply Eitems;lia.
    + intros id w Hw;apply Pres2,Pres1;exact Hw.
Qed.

(** ** Collecting the 8 [(dequant, x)] bindings matches [awq_collect_eight_bindings] *)
Lemma awq_collect_eight_from_nth : forall env dqs xs ts,
  length dqs = length ts -> length xs = length ts ->
  (forall idx, (idx < length ts)%nat ->
    let '(dq, xw) := nth idx ts (0, 0) in
    env (nth idx dqs 0%nat) = Some (fp32_binding dq) /\
    env (nth idx xs 0%nat) = Some (fp32_binding xw)) ->
  awq_collect_eight_bindings env dqs xs = Returned (map (fun '(a, b) => (fp32_binding a, fp32_binding b)) ts).
Proof.
  intros env dqs;induction dqs as [|d ds IH];intros [|x xrest] [|[dq xw] ts] Hd Hx Hnth;
    cbn in Hd,Hx;try lia;try reflexivity.
  cbn [awq_collect_eight_bindings map].
  destruct (Hnth 0%nat ltac:(cbn [length];lia)) as [Ed Ex];cbn [nth] in Ed,Ex.
  unfold fma_term_bindings;rewrite Ed,Ex;cbn [bind_execution].
  rewrite (IH xrest ts ltac:(lia) ltac:(lia)).
  - reflexivity.
  - intros idx Hidx;exact (Hnth (S idx) ltac:(cbn [length];lia)).
Qed.

(** ** Complete execution of [render_awq_eight_fmas ef] *)
Lemma awq_eight_fmas_exec : forall fuel iw cfg ctx ef env mem rem local final
  packed neg_zp scale k acc act_v,
  0 <= packed < 2^32 ->
  0 <= k -> k + 7 < scalar_modulus iw Index ->
  length (ef_dequant ef) = 8%nat -> length (ef_x ef) = 8%nat ->
  env (ef_packed ef) = Some (ScalarBinding (Bits (Integer W32) packed)) ->
  env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
  (forall j, (j < 8)%nat -> env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))) ->
  env (ef_k ef) = Some (ScalarBinding (Bits Index k)) ->
  env (ef_scale ef) = Some (fp32_binding scale) ->
  env (ef_neg_zp ef) = Some (fp32_binding neg_zp) ->
  lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  env (ef_acc_in ef) = Some (fp32_binding acc) ->
  eval_instruction_prefix fuel iw cfg ctx (render_awq_eight_fmas ef) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  exists ts,
    awq_eval_word_eight iw cfg ctx mem (FloatingMemrefBinding Binary16 act_v) packed neg_zp scale k = Some ts /\
    local (nth 7 (ef_sum ef) 0%nat) = Some (fp32_binding (fma_chain acc ts)) /\
    awq_collect_eight_bindings local (ef_dequant ef) (ef_x ef) = Returned (map (fun '(a, b) => (fp32_binding a, fp32_binding b)) ts) /\
    existing_bindings_preserved env local.
Proof.
  intros fuel iw cfg ctx ef env mem rem local final packed neg_zp scale k acc act_v
    Hpk Hk Hkmax Hldq Hlx Ep Em Esh Ek Esc Enzp Eact Eacc Run.
  unfold render_awq_eight_fmas in Run.
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [P1 R1]]]].
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [P2 P3]]]].
  assert (Hseq8:Forall (fun j => (j < 8)%nat) (seq 0 8)) by (repeat constructor;lia).
  destruct (awq_unpack_list_exec (seq 0 8) _ _ _ _ _ _ _ _ _ _ _ Hpk Hseq8 Ep Em Esh P1) as [-> [Hnibs Pres1]].
  assert (HnibsOrder:forall j, In j awq_sitofp_order ->
    e1 (nth j (ef_nibble ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15)))).
  { intros j Hj;apply Hnibs;apply in_seq;cbn in Hj;lia. }
  destruct (awq_sitofp_list_exec awq_sitofp_order _ _ _ _ _ _ _ _ _ _ _ HnibsOrder P2) as [-> [Hqs Pres2]].
  assert (HqsAll:forall j, (0 <= j < 8)%nat ->
    e2 (nth j (ef_q ef) 0%nat) = Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr packed (4 * Z.of_nat j)) 15)))).
  { intros j Hj;apply Hqs;cbn [awq_sitofp_order In];lia. }
  assert (Eact2:lookup_runtime_view e2 (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v)).
  { unfold lookup_runtime_view in *;destruct (env (ef_activation ef)) as [av|] eqn:Eav;[|discriminate].
    rewrite (Pres2 _ _ (Pres1 _ _ Eav));exact Eact. }
  destruct (awq_fma_steps_seq_exec 8%nat 0%nat f2 iw cfg ctx ef e2 mem rem local final packed neg_zp scale k acc act_v
    ltac:(lia) Hk ltac:(lia) (Pres2 _ _ (Pres1 _ _ Ek)) (Pres2 _ _ (Pres1 _ _ Esc))
    (Pres2 _ _ (Pres1 _ _ Enzp)) Eact2 HqsAll (Pres2 _ _ (Pres1 _ _ Eacc)) P3)
    as [-> [ts [Heval [Efin [Eitems Pres3]]]]].
  pose proof (awq_eval_word_eight_length _ _ _ _ _ _ _ _ _ _ Heval) as HtsLen.
  split;[reflexivity|exists ts;repeat split].
  - exact Heval.
  - exact Efin.
  - apply awq_collect_eight_from_nth;[lia|lia|intros idx Hidx;exact (Eitems idx ltac:(lia))].
  - intros id w Hw;apply Pres3,Pres2,Pres1;exact Hw.
Qed.

(** ** Shared environment contract for AWQ word / lane execution *)
Record awq_row_env_ok (iw:index_width) (s:awq_source_shape) (env:runtime_environment)
  (qw_b qz_b:runtime_binding) (sc_v act_v:memref_descriptor) (wbase zbase sbase:Z) : Prop := {
  are_zero: env (awq_zero_const s) = Some (ScalarBinding (Bits Index 0));
  are_one: env (awq_one_const s) = Some (ScalarBinding (Bits Index 1));
  are_four: env (awq_four_const s) = Some (ScalarBinding (Bits Index 4));
  are_eight: env (awq_eight_const s) = Some (ScalarBinding (Bits Index 8));
  are_sixteen: env (awq_sixteen_const s) = Some (ScalarBinding (Bits Index 16));
  are_neg_one: env (awq_neg_one s) = Some (fp32_binding awq_neg_one_word);
  are_qw: lookup_runtime_view env (awq_qweight s) = Returned qw_b;
  are_qz: lookup_runtime_view env (awq_qzeros s) = Returned qz_b;
  are_sc: lookup_runtime_view env (awq_scales s) = Returned (FloatingMemrefBinding Binary16 sc_v);
  are_wbase: env (awq_weight_base s) = Some (ScalarBinding (Bits Index wbase));
  are_zbase: env (awq_zero_base s) = Some (ScalarBinding (Bits Index zbase));
  are_sbase: env (awq_scale_base s) = Some (ScalarBinding (Bits Index sbase));
  are_wbase_rng: 0 <= wbase < scalar_modulus iw Index;
  are_zbase_rng: 0 <= zbase < scalar_modulus iw Index;
  are_sbase_rng: 0 <= sbase < scalar_modulus iw Index;
  are_iw_ge32: 2^32 <= scalar_modulus iw Index
}.

(** Helper to preserve [lookup_runtime_view] across [existing_bindings_preserved] *)
Lemma awq_pres_view : forall env1 env2 id vb,
  existing_bindings_preserved env1 env2 ->
  lookup_runtime_view env1 id = Returned vb ->
  lookup_runtime_view env2 id = Returned vb.
Proof.
  intros env1 env2 id vb Pres L;unfold lookup_runtime_view in *.
  destruct (env1 id) as [v|] eqn:E;[|discriminate];rewrite (Pres _ _ E);exact L.
Qed.

(** Helper for single-binding preservation *)
Lemma awq_pres_update : forall env id v,
  env id = None ->
  existing_bindings_preserved env (fun x => if Nat.eqb x id then Some v else env x).
Proof.
  intros env id v NoneId x w Hw.
  destruct (Nat.eqb x id) eqn:E;[apply Nat.eqb_eq in E;subst;congruence|exact Hw].
Qed.

Lemma awq_region_spine_of : forall insns kind ids,
  fma_region_spine (fma_region_of insns kind ids) = (insns, kind, ids).
Proof.
  induction insns as [|h t IH];intros kind ids;[reflexivity|].
  change (fma_region_of (h :: t) kind ids) with (RegionDo h (fma_region_of t kind ids));
    cbn [fma_region_spine];rewrite IH;reflexivity.
Qed.

(** ** Serial word body execution: [render_awq_serial_word_body s] *)
Lemma awq_serial_word_exec : forall fuel iw cfg ctx s env mem rem local final
  qw_b qz_b sc_v act_v wbase zbase sbase word acc,
  let ef := awq_s_eight s in
  awq_row_env_ok iw s env qw_b qz_b sc_v act_v wbase zbase sbase ->
  length (ef_dequant ef) = 8%nat -> length (ef_x ef) = 8%nat ->
  env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
  (forall j, (j < 8)%nat -> env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))) ->
  lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  env (awq_word_ind s) = Some (ScalarBinding (Bits Index word)) ->
  env (awq_fold_carry s) = Some (fp32_binding acc) ->
  ef_acc_in ef = awq_fold_carry s ->
  0 <= word ->
  word * 8 + 7 < scalar_modulus iw Index ->
  eval_instruction_prefix fuel iw cfg ctx (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  exists ts,
    awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase word = Some ts /\
    local (nth 7 (ef_sum ef) 0%nat) = Some (fp32_binding (fma_chain acc ts)) /\
    awq_collect_eight_bindings local (ef_dequant ef) (ef_x ef) =
      Returned (map (fun '(a, b) => (fp32_binding a, fp32_binding b)) ts) /\
    existing_bindings_preserved env local.
Proof.
  intros fuel iw cfg ctx s env mem rem local final qw_b qz_b sc_v act_v wbase zbase sbase word acc ef
    Hok Hldq Hlx Em Esh Eact Eword Eacc HaccId Hw Hw8 Run.
  destruct Hok as [Ez Eo E4 E8 E16 Eneg Eqw Eqz Esc Ewb Ezb Esb Hwbn Hzbn Hsbn Hiw].
  unfold render_awq_serial_word_body in Run;rewrite awq_region_spine_of in Run;cbn [fst] in Run;fold ef in Run.
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f_ef [e_ef [m_ef [P_hdr P_ef]]]].
  assert (Hgrp_nn:0 <= word / 16) by (apply Z.div_pos;lia).
  assert (Hgrp_le:word / 16 <= word) by (apply Z.div_le_upper_bound;lia).
  assert (Hzc_nn:0 <= (word / 16) / 8) by (apply Z.div_pos;lia).
  assert (Hzc_le:(word / 16) / 8 <= word / 16) by (apply Z.div_le_upper_bound;lia).
  assert (Hzl_rng:0 <= (word / 16) mod 8 < 8) by (apply Z.mod_pos_bound;lia).
  (* Step through the 17 header instructions *)
  (* 1. k = word * 8 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ P_hdr) as [f1 [e1 [m1 [-> [_ [S1 R1]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [? [v1 [L1 [Ev1 [F1 ->]]]]]].
  cbn [lookup_scalars] in L1;rewrite Eword,E8 in L1;cbn [bind_execution] in L1;inversion L1;subst.
  apply awq_eval_scalar_idx_bin in Ev1;[|lia|lia];subst v1;rewrite awq_make_bits_id in R1 by lia.
  set (e1':=fun id => if Nat.eqb id (ef_k ef) then Some (ScalarBinding (Bits Index (word * 8))) else env id) in *.
  assert (P1:existing_bindings_preserved env e1') by (apply awq_pres_update;exact F1).
  (* 2. group = word / 16 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [-> [_ [S2 R2]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [? [v2 [L2 [Ev2 [F2 ->]]]]]].
  cbn [lookup_scalars] in L2;rewrite (P1 _ _ Eword),(P1 _ _ E16) in L2;cbn [bind_execution] in L2;inversion L2;subst.
  apply awq_eval_scalar_idx_bin in Ev2;[|lia|lia];destruct Ev2 as [_ ->];rewrite awq_make_bits_id in R2 by lia.
  set (e2':=fun id => if Nat.eqb id (awq_s_group s) then Some (ScalarBinding (Bits Index (word / 16))) else e1' id) in *.
  assert (P2:existing_bindings_preserved e1' e2') by (apply awq_pres_update;exact F2).
  (* 3. zchunk = group / 8 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R2) as [f3 [e3 [m3 [-> [_ [S3 R3]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S3) as [-> [? [v3 [L3 [Ev3 [F3 ->]]]]]].
  cbn [lookup_scalars] in L3;unfold e2' in L3 at 1;rewrite Nat.eqb_refl,(P2 _ _ (P1 _ _ E8)) in L3;cbn [bind_execution] in L3;inversion L3;subst.
  apply awq_eval_scalar_idx_bin in Ev3;[|lia|lia];destruct Ev3 as [_ ->];rewrite awq_make_bits_id in R3 by lia.
  set (e3':=fun id => if Nat.eqb id (awq_s_zero_chunk s) then Some (ScalarBinding (Bits Index ((word / 16) / 8))) else e2' id) in *.
  assert (P3:existing_bindings_preserved e2' e3') by (apply awq_pres_update;exact F3).
  (* 4. zidx = zbase + zchunk *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R3) as [f4 [e4 [m4 [-> [_ [S4 R4]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S4) as [-> [? [v4 [L4 [Ev4 [F4 ->]]]]]].
  cbn [lookup_scalars] in L4;rewrite (P3 _ _ (P2 _ _ (P1 _ _ Ezb))) in L4;unfold e3' in L4 at 1;rewrite Nat.eqb_refl in L4;
    cbn [bind_execution] in L4;inversion L4;subst.
  apply awq_eval_scalar_idx_bin in Ev4;[|lia|lia];subst v4.
  set (e4':=fun id => if Nat.eqb id (awq_s_zero_index s) then Some (ScalarBinding (make_bits iw Index (zbase + (word / 16) / 8))) else e3' id) in *.
  assert (P4:existing_bindings_preserved e3' e4') by (apply awq_pres_update;exact F4).
  (* 5. zword = load qzeros[zidx] *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R4) as [f5 [e5 [m5 [-> [_ [S5 R5]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S5) as [-> [vb5 [ivs5 [v5 [Lv5 [Li5 [Ld5 [F5 ->]]]]]]]].
  assert (Vb5:vb5 = qz_b) by (pose proof (awq_pres_view env e4' _ _ (fun id w H => P4 _ _ (P3 _ _ (P2 _ _ (P1 _ _ H)))) Eqz);congruence);subst vb5.
  cbn [lookup_scalars] in Li5;unfold e4' in Li5 at 1;rewrite Nat.eqb_refl in Li5;cbn [bind_execution] in Li5;inversion Li5;subst ivs5.
  set (e5':=fun id => if Nat.eqb id (awq_s_zero_word s) then Some v5 else e4' id) in *.
  assert (P5:existing_bindings_preserved e4' e5') by (apply awq_pres_update;exact F5).
  (* 6. zlane = group mod 8 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R5) as [f6 [e6 [m6 [-> [_ [S6 R6]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S6) as [-> [? [v6 [L6 [Ev6 [F6 ->]]]]]].
  assert (Egrp5:e5' (awq_s_group s) = Some (ScalarBinding (Bits Index (word / 16))))
    by (apply P5,P4,P3;unfold e2';rewrite Nat.eqb_refl;reflexivity).
  cbn [lookup_scalars] in L6;rewrite Egrp5,(P5 _ _ (P4 _ _ (P3 _ _ (P2 _ _ (P1 _ _ E8))))) in L6;cbn [bind_execution] in L6;inversion L6;subst.
  apply awq_eval_scalar_idx_bin in Ev6;[|lia|lia];destruct Ev6 as [_ ->];rewrite awq_make_bits_id in R6 by lia.
  set (e6':=fun id => if Nat.eqb id (awq_s_zero_lane s) then Some (ScalarBinding (Bits Index ((word / 16) mod 8))) else e5' id) in *.
  assert (P6:existing_bindings_preserved e5' e6') by (apply awq_pres_update;exact F6).
  (* 7. zshift_idx = zlane * 4 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R6) as [f7 [e7 [m7 [-> [_ [S7 R7]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S7) as [-> [? [v7 [L7 [Ev7 [F7 ->]]]]]].
  cbn [lookup_scalars] in L7;unfold e6' in L7 at 1;rewrite Nat.eqb_refl,(P6 _ _ (P5 _ _ (P4 _ _ (P3 _ _ (P2 _ _ (P1 _ _ E4)))))) in L7;
    cbn [bind_execution] in L7;inversion L7;subst.
  apply awq_eval_scalar_idx_bin in Ev7;[|lia|lia];subst v7;rewrite awq_make_bits_id in R7 by lia.
  set (e7':=fun id => if Nat.eqb id (awq_s_zero_shift_idx s) then Some (ScalarBinding (Bits Index (((word / 16) mod 8) * 4))) else e6' id) in *.
  assert (P7:existing_bindings_preserved e6' e7') by (apply awq_pres_update;exact F7).
  (* 8. zshift = index_castu zshift_idx : i32 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R7) as [f8 [e8 [m8 [-> [_ [S8 R8]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S8) as [-> [? [v8 [L8 [Ev8 [F8 ->]]]]]].
  cbn [lookup_scalars] in L8;unfold e7' in L8 at 1;rewrite Nat.eqb_refl in L8;cbn [bind_execution] in L8;inversion L8;subst.
  apply awq_eval_scalar_idx_castu in Ev8;[|lia];subst v8.
  set (e8':=fun id => if Nat.eqb id (awq_s_zero_shift s) then Some (ScalarBinding (Bits (Integer W32) (((word / 16) mod 8) * 4))) else e7' id) in *.
  assert (P8:existing_bindings_preserved e7' e8') by (apply awq_pres_update;exact F8).
  (* 9. zp_shifted = zword >> zshift *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R8) as [f9 [e9 [m9 [-> [_ [S9 R9]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S9) as [-> [vs9 [v9 [L9 [Ev9 [F9 ->]]]]]].
  assert (Ezw8:e8' (awq_s_zero_word s) = Some v5) by (apply P8,P7,P6;unfold e5';rewrite Nat.eqb_refl;reflexivity).
  cbn [lookup_scalars] in L9;rewrite Ezw8 in L9;unfold e8' in L9 at 1;rewrite Nat.eqb_refl in L9.
  destruct v5 as [vs5| | |];try (cbn [bind_execution] in L9;discriminate);cbn [bind_execution] in L9;inversion L9;subst vs9.
  destruct (awq_runtime_scalar_load_bits _ _ _ _ _ _ _ Ld5) as [ty5 [zw [-> _]]].
  destruct (awq_shru_lhs_inv iw ty5 zw (((word / 16) mod 8) * 4) v9 ltac:(lia) Ev9) as [-> [Hzw ->]].
  set (e9':=fun id => if Nat.eqb id (awq_s_zp_shifted s) then Some (ScalarBinding (Bits (Integer W32) (Z.shiftr zw (((word / 16) mod 8) * 4)))) else e8' id) in *.
  assert (P9:existing_bindings_preserved e8' e9') by (apply awq_pres_update;exact F9).
  (* 10. zp = zp_shifted & 15 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R9) as [f10 [e10 [m10 [-> [_ [S10 R10]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S10) as [-> [? [v10 [L10 [Ev10 [F10 ->]]]]]].
  assert (P1_9:existing_bindings_preserved env e9') by (intros ? ? H;apply P9,P8,P7,P6,P5,P4,P3,P2,P1;exact H).
  cbn [lookup_scalars] in L10;unfold e9' in L10 at 1;rewrite Nat.eqb_refl,(P1_9 _ _ Em) in L10;cbn [bind_execution] in L10;inversion L10;subst.
  assert (Hzsh_rng:0 <= Z.shiftr zw (((word / 16) mod 8) * 4) < 2^32).
  { split;[apply Z.shiftr_nonneg;lia|].
    rewrite Z.shiftr_div_pow2 by lia;apply Z.div_lt_upper_bound;[apply Z.pow_pos_nonneg;lia|].
    assert (P:1 <= 2^(((word / 16) mod 8) * 4)) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia);nia. }
  apply awq_eval_scalar_i32_and15 in Ev10;[|exact Hzsh_rng];subst v10.
  set (e10':=fun id => if Nat.eqb id (awq_s_zp s) then Some (ScalarBinding (Bits (Integer W32) (Z.land (Z.shiftr zw (((word / 16) mod 8) * 4)) 15))) else e9' id) in *.
  assert (P10:existing_bindings_preserved e9' e10') by (apply awq_pres_update;exact F10).
  (* 11. zp32 = sitofp zp *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R10) as [f11 [e11 [m11 [-> [_ [S11 R11]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S11) as [-> [? [v11 [L11 [Ev11 [F11 ->]]]]]].
  cbn [lookup_bindings] in L11;unfold e10' in L11 at 1;rewrite Nat.eqb_refl in L11;cbn [bind_execution] in L11;inversion L11;subst.
  apply awq_eval_sitofp_nibble in Ev11;[|apply awq_land_15_range];subst v11.
  set (e11':=fun id => if Nat.eqb id (awq_s_zp32 s) then Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr zw (((word / 16) mod 8) * 4)) 15))) else e10' id) in *.
  assert (P11:existing_bindings_preserved e10' e11') by (apply awq_pres_update;exact F11).
  (* 12. neg_zp = zp32 * -1.0 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R11) as [f12 [e12 [m12 [-> [_ [S12 R12]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S12) as [-> [? [v12 [L12 [Ev12 [F12 ->]]]]]].
  cbn [lookup_bindings] in L12;unfold e11' in L12 at 1;rewrite Nat.eqb_refl,(P11 _ _ (P10 _ _ (P1_9 _ _ Eneg))) in L12;cbn [bind_execution] in L12;inversion L12;subst.
  destruct (awq_eval_f32_bin _ _ _ _ _ _ Ev12) as [neg_zp [Hneg ->]].
  set (e12':=fun id => if Nat.eqb id (ef_neg_zp ef) then Some (fp32_binding neg_zp) else e11' id) in *.
  assert (P12:existing_bindings_preserved e11' e12') by (apply awq_pres_update;exact F12).
  (* 13. scale_idx = sbase + group *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R12) as [f13 [e13 [m13 [-> [_ [S13 R13]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S13) as [-> [? [v13 [L13 [Ev13 [F13 ->]]]]]].
  assert (P1_12:existing_bindings_preserved env e12') by (intros ? ? H;apply P12,P11,P10,P1_9;exact H).
  assert (Egrp12:e12' (awq_s_group s) = Some (ScalarBinding (Bits Index (word / 16))))
    by (apply P12,P11,P10,P9,P8,P7,P6;exact Egrp5).
  cbn [lookup_scalars] in L13;rewrite (P1_12 _ _ Esb),Egrp12 in L13;cbn [bind_execution] in L13;inversion L13;subst.
  apply awq_eval_scalar_idx_bin in Ev13;[|lia|lia];subst v13.
  set (e13':=fun id => if Nat.eqb id (awq_s_scale_index s) then Some (ScalarBinding (make_bits iw Index (sbase + word / 16))) else e12' id) in *.
  assert (P13:existing_bindings_preserved e12' e13') by (apply awq_pres_update;exact F13).
  (* 14. scale16 = load scales[scale_idx] *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R13) as [f14 [e14 [m14 [-> [_ [S14 R14]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S14) as [-> [vb14 [ivs14 [v14 [Lv14 [Li14 [Ld14 [F14 ->]]]]]]]].
  assert (Vb14:vb14 = FloatingMemrefBinding Binary16 sc_v)
    by (pose proof (awq_pres_view env e13' _ _ (fun id w H => P13 _ _ (P1_12 _ _ H)) Esc);congruence);subst vb14.
  cbn [lookup_scalars] in Li14;unfold e13' in Li14 at 1;rewrite Nat.eqb_refl in Li14;cbn [bind_execution] in Li14;inversion Li14;subst ivs14.
  destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ Ld14) as [s16 [-> [_ _]]].
  set (e14':=fun id => if Nat.eqb id (awq_s_scale16 s) then Some (FloatingBinding (FloatBits Binary16 s16)) else e13' id) in *.
  assert (P14:existing_bindings_preserved e13' e14') by (apply awq_pres_update;exact F14).
  (* 15. scale = extf scale16 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R14) as [f15 [e15 [m15 [-> [_ [S15 R15]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S15) as [-> [? [v15 [L15 [Ev15 [F15 ->]]]]]].
  cbn [lookup_bindings] in L15;unfold e14' in L15 at 1;rewrite Nat.eqb_refl in L15;cbn [bind_execution] in L15;inversion L15;subst.
  destruct (awq_eval_extf _ _ _ _ Ev15) as [scale [Hscale ->]].
  set (e15':=fun id => if Nat.eqb id (ef_scale ef) then Some (fp32_binding scale) else e14' id) in *.
  assert (P15:existing_bindings_preserved e14' e15') by (apply awq_pres_update;exact F15).
  (* 16. widx = wbase + word *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R15) as [f16 [e16 [m16 [-> [_ [S16 R16]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S16) as [-> [? [v16 [L16 [Ev16 [F16 ->]]]]]].
  assert (P1_15:existing_bindings_preserved env e15') by (intros ? ? H;apply P15,P14,P13,P1_12;exact H).
  cbn [lookup_scalars] in L16;rewrite (P1_15 _ _ Ewb),(P1_15 _ _ Eword) in L16;cbn [bind_execution] in L16;inversion L16;subst.
  apply awq_eval_scalar_idx_bin in Ev16;[|lia|lia];subst v16.
  set (e16':=fun id => if Nat.eqb id (awq_s_weight_index s) then Some (ScalarBinding (make_bits iw Index (wbase + word))) else e15' id) in *.
  assert (P16:existing_bindings_preserved e15' e16') by (apply awq_pres_update;exact F16).
  (* 17. packed = load qweight[widx] *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R16) as [f17 [e17 [m17 [-> [_ [S17 R17]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S17) as [-> [vb17 [ivs17 [v17 [Lv17 [Li17 [Ld17 [F17 ->]]]]]]]].
  cbn [eval_instruction_prefix] in R17;inversion R17;subst.
  assert (Vb17:vb17 = qw_b) by (pose proof (awq_pres_view env e16' _ _ (fun id w H => P16 _ _ (P1_15 _ _ H)) Eqw);congruence);subst vb17.
  cbn [lookup_scalars] in Li17;unfold e16' in Li17 at 1;rewrite Nat.eqb_refl in Li17;cbn [bind_execution] in Li17;inversion Li17;subst ivs17.
  set (e17':=fun id => if Nat.eqb id (ef_packed ef) then Some v17 else e16' id) in *.
  assert (P17:existing_bindings_preserved e16' e17') by (apply awq_pres_update;exact F17).
  assert (P1_17:existing_bindings_preserved env e17') by (intros ? ? H;apply P17,P16,P1_15;exact H).
  (* Extract packed : i32 and 0 <= packed < 2^32 from the very first instruction of P_ef *)
  assert (Hpk:exists packed, v17 = ScalarBinding (Bits (Integer W32) packed) /\ 0 <= packed < 2^32).
  { unfold render_awq_eight_fmas in P_ef;cbn [seq flat_map awq_unpack_one app] in P_ef.
    destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ P_ef) as [? [? [? [_ [_ [Su _]]]]]].
    destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Su) as [_ [? [? [Lu [Evu _]]]]].
    cbn [lookup_scalars] in Lu;unfold e17' in Lu at 1;rewrite Nat.eqb_refl,(P1_17 _ _ (Esh 0%nat ltac:(lia))) in Lu.
    destruct v17 as [sv| | |];try (cbn [bind_execution] in Lu;discriminate);cbn [bind_execution] in Lu;inversion Lu;subst.
    destruct (awq_runtime_scalar_load_bits _ _ _ _ _ _ _ Ld17) as [ty17 [pk [-> _]]].
    destruct (awq_shru_lhs_inv iw ty17 pk (4 * Z.of_nat 0) _ ltac:(lia) Evu) as [-> [Hpk' _]];exists pk;auto. }
  destruct Hpk as [packed [-> Hpk]].
  (* Run the 8-FMA suffix *)
  assert (Ek17:e17' (ef_k ef) = Some (ScalarBinding (Bits Index (word * 8))))
    by (apply P17,P16,P15,P14,P13,P12,P11,P10,P9,P8,P7,P6,P5,P4,P3,P2;unfold e1';rewrite Nat.eqb_refl;reflexivity).
  assert (Esc17:e17' (ef_scale ef) = Some (fp32_binding scale))
    by (apply P17,P16;unfold e15';rewrite Nat.eqb_refl;reflexivity).
  assert (Enzp17:e17' (ef_neg_zp ef) = Some (fp32_binding neg_zp))
    by (apply P17,P16,P15,P14,P13;unfold e12';rewrite Nat.eqb_refl;reflexivity).
  destruct (awq_eight_fmas_exec f_ef iw cfg ctx ef e17' m_ef rem local final packed neg_zp scale (word * 8) acc act_v
    Hpk ltac:(lia) Hw8 Hldq Hlx ltac:(unfold e17';rewrite Nat.eqb_refl;reflexivity)
    (P1_17 _ _ Em) (fun j Hj => P1_17 _ _ (Esh j Hj)) Ek17 Esc17 Enzp17
    (awq_pres_view env e17' _ _ P1_17 Eact) ltac:(rewrite HaccId;apply P1_17;exact Eacc) P_ef)
    as [-> [ts [Heval [Efin [Ecoll Pres_ef]]]]].
  split;[reflexivity|exists ts;repeat split].
  - unfold awq_eval_word_terms,awq_eval_zp_scale;rewrite Ld5,Ld14,Ld17.
    rewrite Z.mul_comm in Hneg;rewrite Hneg,Hscale;exact Heval.
  - exact Efin.
  - exact Ecoll.
  - intros id w Hw';apply Pres_ef,P1_17;exact Hw'.
Qed.

(** ** Arithmetic identities relating [(chunk, lane, sub)] to [word = chunk*128 + lane*4 + sub] *)
Lemma awq_lane_arith : forall chunk lane sub,
  0 <= chunk -> 0 <= lane < 32 -> 0 <= sub < 4 ->
  let word := chunk * 128 + lane * 4 + sub in
  chunk * 1024 + lane * 32 + sub * 8 = word * 8 /\
  (word * 8) / 8 = word /\
  word / 16 = chunk * 8 + lane / 4 /\
  (word / 16) / 8 = chunk /\
  4 * ((word / 16) mod 8) = 4 * (lane / 4).
Proof.
  intros chunk lane sub Hc Hl Hs word;subst word.
  assert (Hld:0 <= lane / 4 < 8) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (Hdiv16:(chunk * 128 + lane * 4 + sub) / 16 = chunk * 8 + lane / 4).
  { replace (chunk * 128 + lane * 4 + sub) with ((chunk * 8 + lane / 4) * 16 + ((lane mod 4) * 4 + sub))
      by (pose proof (Z.div_mod lane 4 ltac:(lia));lia).
    rewrite Z.div_add_l by lia.
    assert (Hrem:0 <= (lane mod 4) * 4 + sub < 16) by (pose proof (Z.mod_pos_bound lane 4 ltac:(lia));lia).
    rewrite (Z.div_small _ 16 Hrem);lia. }
  repeat split.
  - lia.
  - rewrite Z.div_mul by lia;reflexivity.
  - exact Hdiv16.
  - rewrite Hdiv16,Z.div_add_l by lia;rewrite Z.div_small by exact Hld;lia.
  - rewrite Hdiv16,Z.add_comm,Z.mod_add by lia;rewrite Z.mod_small by exact Hld;reflexivity.
Qed.

(** ** Inner 4-word loop body execution for a candidate lane *)
Lemma awq_lane_inner_word_exec : forall fuel iw cfg ctx s lf env mem rem local final
  qw_b act_v wbase chunk lane sub neg_zp scale acc,
  let ef := lf_eight lf in
  let word := chunk * 128 + Z.of_nat lane * 4 + sub in
  0 <= chunk -> (lane < 32)%nat -> 0 <= sub < 4 -> 0 <= wbase < scalar_modulus iw Index ->
  2^32 <= scalar_modulus iw Index ->
  word * 8 + 7 < scalar_modulus iw Index ->
  length (ef_dequant ef) = 8%nat -> length (ef_x ef) = 8%nat ->
  env (awq_eight_const s) = Some (ScalarBinding (Bits Index 8)) ->
  env (awq_weight_base s) = Some (ScalarBinding (Bits Index wbase)) ->
  lookup_runtime_view env (awq_qweight s) = Returned qw_b ->
  env (lf_lane_k lf) = Some (ScalarBinding (Bits Index (chunk * 1024 + Z.of_nat lane * 32))) ->
  env (lf_word_ind lf) = Some (ScalarBinding (Bits Index sub)) ->
  env (ef_acc_in ef) = Some (fp32_binding acc) ->
  env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
  (forall j, (j < 8)%nat -> env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))) ->
  env (ef_scale ef) = Some (fp32_binding scale) ->
  env (ef_neg_zp ef) = Some (fp32_binding neg_zp) ->
  lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  eval_instruction_prefix fuel iw cfg ctx
    ([ScalarInstruction (lf_word_k lf) (awq_idx_bin Mul (awq_mul_props s)) [lf_word_ind lf; awq_eight_const s];
      ScalarInstruction (ef_k ef) (awq_idx_bin Add (awq_add_props s)) [lf_lane_k lf; lf_word_k lf];
      ScalarInstruction (lf_packed_k lf) (awq_idx_bin DivU []) [ef_k ef; awq_eight_const s];
      ScalarInstruction (lf_weight_index lf) (awq_idx_bin Add (awq_add_props s)) [awq_weight_base s; lf_packed_k lf];
      LoadInstruction (ef_packed ef) (awq_qweight s) [lf_weight_index lf]] ++ render_awq_eight_fmas ef)
    env mem = Returned (rem, (local, final)) ->
  final = mem /\
  exists packed ts,
    eval_runtime_memref_load iw cfg (execution_access_context ctx) mem qw_b [make_bits iw Index (wbase + word)] =
      Returned (ScalarBinding (Bits (Integer W32) packed)) /\
    awq_eval_word_eight iw cfg ctx mem (FloatingMemrefBinding Binary16 act_v) packed neg_zp scale (word * 8) = Some ts /\
    local (nth 7 (ef_sum ef) 0%nat) = Some (fp32_binding (fma_chain acc ts)) /\
    existing_bindings_preserved env local.
Proof.
  intros fuel iw cfg ctx s lf env mem rem local final qw_b act_v wbase chunk lane sub neg_zp scale acc ef word
    Hc Hl Hsub Hwbn Hiw Hw8 Hldq Hlx E8 Ewb Eqw Elk Ewi Eacc Em Esh Esc Enzp Eact Run.
  destruct (awq_lane_arith chunk (Z.of_nat lane) sub Hc ltac:(lia) Hsub) as [HkEq [HpkEq _]].
  fold word in HkEq,HpkEq.
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f_ef [e_ef [m_ef [P_hdr P_ef]]]].
  (* 1. word_k = sub * 8 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ P_hdr) as [f1 [e1 [m1 [-> [_ [S1 R1]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [? [v1 [L1 [Ev1 [F1 ->]]]]]].
  cbn [lookup_scalars] in L1;rewrite Ewi,E8 in L1;cbn [bind_execution] in L1;inversion L1;subst.
  apply awq_eval_scalar_idx_bin in Ev1;[|lia|lia];subst v1;rewrite awq_make_bits_id in R1 by lia.
  set (e1':=fun id => if Nat.eqb id (lf_word_k lf) then Some (ScalarBinding (Bits Index (sub * 8))) else env id) in *.
  assert (P1:existing_bindings_preserved env e1') by (apply awq_pres_update;exact F1).
  (* 2. k = lane_k + word_k = word * 8 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [-> [_ [S2 R2]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [? [v2 [L2 [Ev2 [F2 ->]]]]]].
  cbn [lookup_scalars] in L2;rewrite (P1 _ _ Elk) in L2;unfold e1' in L2 at 1;rewrite Nat.eqb_refl in L2;cbn [bind_execution] in L2;inversion L2;subst.
  apply awq_eval_scalar_idx_bin in Ev2;[|lia|lia];subst v2;rewrite HkEq,awq_make_bits_id in R2 by lia.
  set (e2':=fun id => if Nat.eqb id (ef_k ef) then Some (ScalarBinding (Bits Index (word * 8))) else e1' id) in *.
  assert (P2:existing_bindings_preserved e1' e2') by (apply awq_pres_update;exact F2).
  (* 3. packed_k = k / 8 = word *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R2) as [f3 [e3 [m3 [-> [_ [S3 R3]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S3) as [-> [? [v3 [L3 [Ev3 [F3 ->]]]]]].
  cbn [lookup_scalars] in L3;unfold e2' in L3 at 1;rewrite Nat.eqb_refl,(P2 _ _ (P1 _ _ E8)) in L3;cbn [bind_execution] in L3;inversion L3;subst.
  apply awq_eval_scalar_idx_bin in Ev3;[|lia|lia];destruct Ev3 as [_ ->];rewrite HpkEq,awq_make_bits_id in R3 by lia.
  set (e3':=fun id => if Nat.eqb id (lf_packed_k lf) then Some (ScalarBinding (Bits Index word)) else e2' id) in *.
  assert (P3:existing_bindings_preserved e2' e3') by (apply awq_pres_update;exact F3).
  (* 4. widx = wbase + word *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R3) as [f4 [e4 [m4 [-> [_ [S4 R4]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S4) as [-> [? [v4 [L4 [Ev4 [F4 ->]]]]]].
  cbn [lookup_scalars] in L4;rewrite (P3 _ _ (P2 _ _ (P1 _ _ Ewb))) in L4;unfold e3' in L4 at 1;rewrite Nat.eqb_refl in L4;cbn [bind_execution] in L4;inversion L4;subst.
  apply awq_eval_scalar_idx_bin in Ev4;[|lia|lia];subst v4.
  set (e4':=fun id => if Nat.eqb id (lf_weight_index lf) then Some (ScalarBinding (make_bits iw Index (wbase + word))) else e3' id) in *.
  assert (P4:existing_bindings_preserved e3' e4') by (apply awq_pres_update;exact F4).
  (* 5. packed = load qweight[widx] *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R4) as [f5 [e5 [m5 [-> [_ [S5 R5]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S5) as [-> [vb5 [ivs5 [v5 [Lv5 [Li5 [Ld5 [F5 ->]]]]]]]].
  cbn [eval_instruction_prefix] in R5;inversion R5;subst.
  assert (Vb5:vb5 = qw_b) by (pose proof (awq_pres_view env e4' _ _ (fun id w H => P4 _ _ (P3 _ _ (P2 _ _ (P1 _ _ H)))) Eqw);congruence);subst vb5.
  cbn [lookup_scalars] in Li5;unfold e4' in Li5 at 1;rewrite Nat.eqb_refl in Li5;cbn [bind_execution] in Li5;inversion Li5;subst ivs5.
  set (e5':=fun id => if Nat.eqb id (ef_packed ef) then Some v5 else e4' id) in *.
  assert (P5:existing_bindings_preserved e4' e5') by (apply awq_pres_update;exact F5).
  assert (P1_5:existing_bindings_preserved env e5') by (intros ? ? H;apply P5,P4,P3,P2,P1;exact H).
  assert (Hpk:exists packed, v5 = ScalarBinding (Bits (Integer W32) packed) /\ 0 <= packed < 2^32).
  { unfold render_awq_eight_fmas in P_ef;cbn [seq flat_map awq_unpack_one app] in P_ef.
    destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ P_ef) as [? [? [? [_ [_ [Su _]]]]]].
    destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Su) as [_ [? [? [Lu [Evu _]]]]].
    cbn [lookup_scalars] in Lu;unfold e5' in Lu at 1;rewrite Nat.eqb_refl,(P1_5 _ _ (Esh 0%nat ltac:(lia))) in Lu.
    destruct v5 as [sv| | |];try (cbn [bind_execution] in Lu;discriminate);cbn [bind_execution] in Lu;inversion Lu;subst.
    destruct (awq_runtime_scalar_load_bits _ _ _ _ _ _ _ Ld5) as [ty5 [pk [-> _]]].
    destruct (awq_shru_lhs_inv iw ty5 pk (4 * Z.of_nat 0) _ ltac:(lia) Evu) as [-> [Hpk' _]];exists pk;auto. }
  destruct Hpk as [packed [-> Hpk]].
  assert (Ek5:e5' (ef_k ef) = Some (ScalarBinding (Bits Index (word * 8))))
    by (apply P5,P4,P3;unfold e2';rewrite Nat.eqb_refl;reflexivity).
  destruct (awq_eight_fmas_exec f_ef iw cfg ctx ef e5' m_ef rem local final packed neg_zp scale (word * 8) acc act_v
    Hpk ltac:(lia) Hw8 Hldq Hlx ltac:(unfold e5';rewrite Nat.eqb_refl;reflexivity)
    (P1_5 _ _ Em) (fun j Hj => P1_5 _ _ (Esh j Hj)) Ek5 (P1_5 _ _ Esc) (P1_5 _ _ Enzp)
    (awq_pres_view _ _ _ _ P1_5 Eact) (P1_5 _ _ Eacc) P_ef)
    as [-> [ts [Heval [Efin [_ Pres_ef]]]]].
  split;[reflexivity|exists packed,ts;repeat split].
  - exact Ld5.
  - exact Heval.
  - exact Efin.
  - intros id w Hw';apply Pres_ef,P1_5;exact Hw'.
Qed.

(** ** Full lane fold execution: [render_awq_lane_fold s tile_k_const lf] *)
Lemma awq_lane_fold_exec : forall fuel iw cfg ctx s tile_k_const lf env mem rem local final
  qw_b qz_b sc_v act_v wbase zbase sbase chunk lane acc,
  let ef := lf_eight lf in
  awq_row_env_ok iw s env qw_b qz_b sc_v act_v wbase zbase sbase ->
  length (ef_dequant ef) = 8%nat -> length (ef_x ef) = 8%nat ->
  env tile_k_const = Some (ScalarBinding (Bits Index 1024)) ->
  env (lf_chunk_operand lf) = Some (ScalarBinding (Bits Index chunk)) ->
  env (lf_lane_k_const lf) = Some (ScalarBinding (Bits Index (Z.of_nat lane * 32))) ->
  env (lf_lane_group_const lf) = Some (ScalarBinding (Bits Index (Z.of_nat lane / 4))) ->
  env (lf_zero_shift_const lf) = Some (ScalarBinding (Bits (Integer W32) (4 * (Z.of_nat lane / 4)))) ->
  env (lf_carry_in lf) = Some (fp32_binding acc) ->
  env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
  (forall j, (j < 8)%nat -> env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))) ->
  lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  0 <= chunk -> (lane < 32)%nat ->
  (chunk * 128 + Z.of_nat lane * 4 + 3) * 8 + 7 < scalar_modulus iw Index ->
  eval_instruction_prefix fuel iw cfg ctx (render_awq_lane_fold s tile_k_const lf) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  exists ts0 ts1 ts2 ts3,
    awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (chunk * 128 + Z.of_nat lane * 4 + 0) = Some ts0 /\
    awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (chunk * 128 + Z.of_nat lane * 4 + 1) = Some ts1 /\
    awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (chunk * 128 + Z.of_nat lane * 4 + 2) = Some ts2 /\
    awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (chunk * 128 + Z.of_nat lane * 4 + 3) = Some ts3 /\
    local (lf_result lf) = Some (fp32_binding (fma_chain acc (ts0 ++ ts1 ++ ts2 ++ ts3))) /\
    existing_bindings_preserved env local.
Proof.
  intros fuel iw cfg ctx s tile_k_const lf env mem rem local final qw_b qz_b sc_v act_v wbase zbase sbase chunk lane acc ef
    Hok Hldq Hlx Etk Ech Elk Elg Ezs Ecarry Em Esh Eact Hc Hl Hw8 Run.
  destruct Hok as [Ez Eo E4 E8 E16 Eneg Eqw Eqz Esc Ewb Ezb Esb Hwbn Hzbn Hsbn Hiw].
  assert (Hld:0 <= Z.of_nat lane / 4 < 8) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  set (sh4:=4 * (Z.of_nat lane / 4)) in *.
  unfold render_awq_lane_fold in Run;fold ef in Run.
  (* 1. tile_k = chunk * 1024 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [-> [_ [S1 R1]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [? [v1 [L1 [Ev1 [F1 ->]]]]]].
  cbn [lookup_scalars] in L1;rewrite Ech,Etk in L1;cbn [bind_execution] in L1;inversion L1;subst.
  apply awq_eval_scalar_idx_bin in Ev1;[|lia|lia];subst v1;rewrite awq_make_bits_id in R1 by lia.
  set (e1':=fun id => if Nat.eqb id (lf_tile_k lf) then Some (ScalarBinding (Bits Index (chunk * 1024))) else env id) in *.
  assert (P1:existing_bindings_preserved env e1') by (apply awq_pres_update;exact F1).
  (* 2. lane_k = tile_k + lane * 32 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [-> [_ [S2 R2]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [? [v2 [L2 [Ev2 [F2 ->]]]]]].
  cbn [lookup_scalars] in L2;unfold e1' in L2 at 1;rewrite Nat.eqb_refl,(P1 _ _ Elk) in L2;cbn [bind_execution] in L2;inversion L2;subst.
  apply awq_eval_scalar_idx_bin in Ev2;[|lia|lia];subst v2;rewrite awq_make_bits_id in R2 by lia.
  set (e2':=fun id => if Nat.eqb id (lf_lane_k lf) then Some (ScalarBinding (Bits Index (chunk * 1024 + Z.of_nat lane * 32))) else e1' id) in *.
  assert (P2:existing_bindings_preserved e1' e2') by (apply awq_pres_update;exact F2).
  (* 3. zidx = zbase + chunk *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R2) as [f3 [e3 [m3 [-> [_ [S3 R3]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S3) as [-> [? [v3 [L3 [Ev3 [F3 ->]]]]]].
  cbn [lookup_scalars] in L3;rewrite (P2 _ _ (P1 _ _ Ezb)),(P2 _ _ (P1 _ _ Ech)) in L3;cbn [bind_execution] in L3;inversion L3;subst.
  apply awq_eval_scalar_idx_bin in Ev3;[|lia|lia];subst v3.
  set (e3':=fun id => if Nat.eqb id (lf_zero_index lf) then Some (ScalarBinding (make_bits iw Index (zbase + chunk))) else e2' id) in *.
  assert (P3:existing_bindings_preserved e2' e3') by (apply awq_pres_update;exact F3).
  (* 4. zword = load qzeros[zidx] *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R3) as [f4 [e4 [m4 [-> [_ [S4 R4]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S4) as [-> [vb4 [ivs4 [v4 [Lv4 [Li4 [Ld4 [F4 ->]]]]]]]].
  assert (Vb4:vb4 = qz_b) by (pose proof (awq_pres_view env e3' _ _ (fun id w H => P3 _ _ (P2 _ _ (P1 _ _ H))) Eqz);congruence);subst vb4.
  cbn [lookup_scalars] in Li4;unfold e3' in Li4 at 1;rewrite Nat.eqb_refl in Li4;cbn [bind_execution] in Li4;inversion Li4;subst ivs4.
  set (e4':=fun id => if Nat.eqb id (lf_zero_word lf) then Some v4 else e3' id) in *.
  assert (P4:existing_bindings_preserved e3' e4') by (apply awq_pres_update;exact F4).
  (* 5. zp_shifted = zword >> zshift *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R4) as [f5 [e5 [m5 [-> [_ [S5 R5]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S5) as [-> [vs5 [v5 [L5 [Ev5 [F5 ->]]]]]].
  assert (P1_4:existing_bindings_preserved env e4') by (intros ? ? H;apply P4,P3,P2,P1;exact H).
  cbn [lookup_scalars] in L5;unfold e4' in L5 at 1;rewrite Nat.eqb_refl,(P1_4 _ _ Ezs) in L5.
  destruct v4 as [sv4| | |];try (cbn [bind_execution] in L5;discriminate);cbn [bind_execution] in L5;inversion L5;subst vs5.
  destruct (awq_runtime_scalar_load_bits _ _ _ _ _ _ _ Ld4) as [ty4 [zw [-> _]]].
  destruct (awq_shru_lhs_inv iw ty4 zw sh4 v5 ltac:(lia) Ev5) as [-> [Hzw ->]].
  set (e5':=fun id => if Nat.eqb id (lf_zp_shifted lf) then Some (ScalarBinding (Bits (Integer W32) (Z.shiftr zw sh4))) else e4' id) in *.
  assert (P5:existing_bindings_preserved e4' e5') by (apply awq_pres_update;exact F5).
  (* 6. zp = zp_shifted & 15 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R5) as [f6 [e6 [m6 [-> [_ [S6 R6]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S6) as [-> [? [v6 [L6 [Ev6 [F6 ->]]]]]].
  cbn [lookup_scalars] in L6;unfold e5' in L6 at 1;rewrite Nat.eqb_refl,(P5 _ _ (P1_4 _ _ Em)) in L6;cbn [bind_execution] in L6;inversion L6;subst.
  assert (Hzsh_rng:0 <= Z.shiftr zw sh4 < 2^32).
  { split;[apply Z.shiftr_nonneg;lia|].
    rewrite Z.shiftr_div_pow2 by lia;apply Z.div_lt_upper_bound;[apply Z.pow_pos_nonneg;lia|].
    assert (P:1 <= 2^sh4) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia);nia. }
  apply awq_eval_scalar_i32_and15 in Ev6;[|exact Hzsh_rng];subst v6.
  set (e6':=fun id => if Nat.eqb id (lf_zp lf) then Some (ScalarBinding (Bits (Integer W32) (Z.land (Z.shiftr zw sh4) 15))) else e5' id) in *.
  assert (P6:existing_bindings_preserved e5' e6') by (apply awq_pres_update;exact F6).
  (* 7. zp32 = sitofp zp *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R6) as [f7 [e7 [m7 [-> [_ [S7 R7]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S7) as [-> [? [v7 [L7 [Ev7 [F7 ->]]]]]].
  cbn [lookup_bindings] in L7;unfold e6' in L7 at 1;rewrite Nat.eqb_refl in L7;cbn [bind_execution] in L7;inversion L7;subst.
  apply awq_eval_sitofp_nibble in Ev7;[|apply awq_land_15_range];subst v7.
  set (e7':=fun id => if Nat.eqb id (lf_zp32 lf) then Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr zw sh4) 15))) else e6' id) in *.
  assert (P7:existing_bindings_preserved e6' e7') by (apply awq_pres_update;exact F7).
  (* 8. neg_zp = zp32 * -1.0 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R7) as [f8 [e8 [m8 [-> [_ [S8 R8]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S8) as [-> [? [v8 [L8 [Ev8 [F8 ->]]]]]].
  assert (P1_7:existing_bindings_preserved env e7') by (intros ? ? H;apply P7,P6,P5,P1_4;exact H).
  assert (Ezp7:e7' (lf_zp32 lf) = Some (fp32_binding (floating_compute_from_integer Binary32 NearestEven (Z.land (Z.shiftr zw sh4) 15))))
    by (unfold e7';rewrite Nat.eqb_refl;reflexivity).
  assert (L8eq:forall e a b va vb vs, e a = Some va -> e b = Some vb -> lookup_bindings e [a; b] = Returned vs -> vs = [va; vb]).
  { intros e a b va vb vs Ea Eb H;cbn [lookup_bindings lookup_binding] in H;rewrite Ea,Eb in H;cbn [bind_execution] in H;inversion H;reflexivity. }
  apply (L8eq _ _ _ _ _ _ Ezp7 (P1_7 _ _ Eneg)) in L8;subst;clear L8eq Ezp7.
  destruct (awq_eval_f32_bin _ _ _ _ _ _ Ev8) as [neg_zp [Hneg ->]].
  set (e8':=fun id => if Nat.eqb id (ef_neg_zp ef) then Some (fp32_binding neg_zp) else e7' id) in *.
  assert (P8:existing_bindings_preserved e7' e8') by (apply awq_pres_update;exact F8).
  assert (Hls2:forall e a b va vb vs, e a = Some (ScalarBinding va) -> e b = Some (ScalarBinding vb) -> lookup_scalars e [a; b] = Returned vs -> vs = [va; vb]).
  { intros e a b va vb vs Ea Eb H;cbn [lookup_scalars] in H;rewrite Ea,Eb in H;cbn [bind_execution] in H;inversion H;reflexivity. }
  assert (Hls1:forall e a va vs, e a = Some (ScalarBinding va) -> lookup_scalars e [a] = Returned vs -> vs = [va]).
  { intros e a va vs Ea H;cbn [lookup_scalars] in H;rewrite Ea in H;cbn [bind_execution] in H;inversion H;reflexivity. }
  (* 9. group_base = chunk * 8 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R8) as [f9 [e9 [m9 [-> [_ [S9 R9]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S9) as [-> [? [v9 [L9 [Ev9 [F9 ->]]]]]].
  apply (Hls2 _ _ _ _ _ _ (P8 _ _ (P1_7 _ _ Ech)) (P8 _ _ (P1_7 _ _ E8))) in L9;subst.
  apply awq_eval_scalar_idx_bin in Ev9;[|lia|lia];subst v9;rewrite awq_make_bits_id in R9 by lia.
  set (e9':=fun id => if Nat.eqb id (lf_group_base lf) then Some (ScalarBinding (Bits Index (chunk * 8))) else e8' id) in *.
  assert (P9:existing_bindings_preserved e8' e9') by (apply awq_pres_update;exact F9).
  (* 10. group = group_base + lane / 4 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R9) as [f10 [e10 [m10 [-> [_ [S10 R10]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S10) as [-> [? [v10 [L10 [Ev10 [F10 ->]]]]]].
  apply (Hls2 e9' (lf_group_base lf) _ (Bits Index (chunk * 8)) _ _ ltac:(unfold e9';rewrite Nat.eqb_refl;reflexivity) (P9 _ _ (P8 _ _ (P1_7 _ _ Elg)))) in L10;subst.
  apply awq_eval_scalar_idx_bin in Ev10;[|lia|lia];subst v10;rewrite awq_make_bits_id in R10 by lia.
  set (e10':=fun id => if Nat.eqb id (lf_group lf) then Some (ScalarBinding (Bits Index (chunk * 8 + Z.of_nat lane / 4))) else e9' id) in *.
  assert (P10:existing_bindings_preserved e9' e10') by (apply awq_pres_update;exact F10).
  (* 11. scale_idx = sbase + group *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R10) as [f11 [e11 [m11 [-> [_ [S11 R11]]]]]].
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S11) as [-> [? [v11 [L11 [Ev11 [F11 ->]]]]]].
  assert (P1_10:existing_bindings_preserved env e10') by (intros ? ? H;apply P10,P9,P8,P1_7;exact H).
  apply (Hls2 e10' _ (lf_group lf) _ (Bits Index (chunk * 8 + Z.of_nat lane / 4)) _ (P1_10 _ _ Esb) ltac:(unfold e10';rewrite Nat.eqb_refl;reflexivity)) in L11;subst.
  apply awq_eval_scalar_idx_bin in Ev11;[|lia|lia];subst v11.
  set (e11':=fun id => if Nat.eqb id (lf_scale_index lf) then Some (ScalarBinding (make_bits iw Index (sbase + (chunk * 8 + Z.of_nat lane / 4)))) else e10' id) in *.
  assert (P11:existing_bindings_preserved e10' e11') by (apply awq_pres_update;exact F11).
  (* 12. scale16 = load scales[scale_idx] *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R11) as [f12 [e12 [m12 [-> [_ [S12 R12]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S12) as [-> [vb12 [ivs12 [v12 [Lv12 [Li12 [Ld12 [F12 ->]]]]]]]].
  assert (Vb12:vb12 = FloatingMemrefBinding Binary16 sc_v)
    by (pose proof (awq_pres_view env e11' _ _ (fun id w H => P11 _ _ (P1_10 _ _ H)) Esc);congruence);subst vb12.
  apply (Hls1 e11' (lf_scale_index lf) (make_bits iw Index (sbase + (chunk * 8 + Z.of_nat lane / 4))) _ ltac:(unfold e11';rewrite Nat.eqb_refl;reflexivity)) in Li12;subst ivs12.
  clear Hls2 Hls1.
  destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ Ld12) as [s16 [-> [_ _]]].
  set (e12':=fun id => if Nat.eqb id (lf_scale16 lf) then Some (FloatingBinding (FloatBits Binary16 s16)) else e11' id) in *.
  assert (P12:existing_bindings_preserved e11' e12') by (apply awq_pres_update;exact F12).
  (* 13. scale = extf scale16 *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R12) as [f13 [e13 [m13 [-> [_ [S13 R13]]]]]].
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S13) as [-> [? [v13 [L13 [Ev13 [F13 ->]]]]]].
  cbn [lookup_bindings] in L13;unfold e12' in L13 at 1;rewrite Nat.eqb_refl in L13;cbn [bind_execution] in L13;inversion L13;subst.
  destruct (awq_eval_extf _ _ _ _ Ev13) as [scale [Hscale ->]].
  set (e13':=fun id => if Nat.eqb id (ef_scale ef) then Some (fp32_binding scale) else e12' id) in *.
  assert (P13:existing_bindings_preserved e12' e13') by (apply awq_pres_update;exact F13).
  assert (P1_13:existing_bindings_preserved env e13') by (intros ? ? H;apply P13,P12,P11,P1_10;exact H).
  (* 14. Inner 4-word ForInstruction *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R13) as [f14 [e14 [m14 [-> [_ [S14 R14]]]]]].
  cbn [eval_instruction_prefix] in R14;inversion R14;subst.
  (* Unpack the 4-iteration ForInstruction *)
  assert (Hsb_small:forall z, 0 <= z < 2^31 -> signed_bits iw Index z = z).
  { intros z Hz;unfold signed_bits,normalize_bits,scalar_half,scalar_modulus in *;cbn [scalar_bits] in *.
    rewrite Z.mod_small by lia.
    destruct iw;cbn in Hiw |- *;change (2^Z.of_nat 31) with 2147483648;change (2^Z.of_nat 63) with 9223372036854775808;
      destruct (z >=? _) eqn:E;[rewrite Z.geb_leb in E;apply Z.leb_le in E;lia|reflexivity|
        rewrite Z.geb_leb in E;apply Z.leb_le in E;lia|reflexivity]. }
  unfold eval_instruction_in_context in S14.
  destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in S14;try discriminate.
  unfold lookup_scalar in S14;rewrite (P1_13 _ _ Ez),(P1_13 _ _ E4),(P1_13 _ _ Eo) in S14;cbn [bind_execution] in S14.
  cbn [lookup_bindings] in S14;rewrite (P1_13 _ _ Ecarry) in S14;cbn [bind_execution] in S14.
  cbn [length Nat.eqb andb] in S14.
  unfold bind_instruction_results,eval_runtime_for,eval_typed_for in S14.
  destruct (scalar_arguments_check iw [Index; Index; Index] [Bits Index 0; Bits Index 4; Bits Index 1] &&
            runtime_arguments_check iw [fma_f32] [fp32_binding acc]);[|cbn [bind_execution] in S14;discriminate].
  rewrite (Hsb_small 0 ltac:(lia)),(Hsb_small 4 ltac:(lia)),(Hsb_small 1 ltac:(lia)) in S14.
  change (0 <? 1) with true in S14.
  destruct (run_typed_for rem iw (runtime_arguments_check iw [fma_f32]) _ 0 4 1 [fp32_binding acc] mem)
    as [[out_vals out_mem]| | | |] eqn:Hloop;cbn [bind_execution] in S14;try discriminate.
  (* Helper to step one iteration of run_typed_for *)
  assert (Hstep:forall sub acc_cur,
    0 <= sub < 4 ->
    forall m_out v_out,
    check_typed_region_result (runtime_arguments_check iw [fma_f32])
      (bind_execution (bind_runtime_values e13' [lf_word_ind lf; ef_acc_in ef] [ScalarBinding (make_bits iw Index sub); fp32_binding acc_cur]) (fun body_env =>
       eval_region_in_context rem iw cfg ctx YieldExit [fma_f32]
         (fma_region_of ([ScalarInstruction (lf_word_k lf) (awq_idx_bin Mul (awq_mul_props s)) [lf_word_ind lf; awq_eight_const s];
           ScalarInstruction (ef_k ef) (awq_idx_bin Add (awq_add_props s)) [lf_lane_k lf; lf_word_k lf];
           ScalarInstruction (lf_packed_k lf) (awq_idx_bin DivU []) [ef_k ef; awq_eight_const s];
           ScalarInstruction (lf_weight_index lf) (awq_idx_bin Add (awq_add_props s)) [awq_weight_base s; lf_packed_k lf];
           LoadInstruction (ef_packed ef) (awq_qweight s) [lf_weight_index lf]] ++ render_awq_eight_fmas ef)
           YieldExit [nth 7 (ef_sum ef) 0%nat]) body_env mem)) = Returned (v_out, m_out) ->
    m_out = mem /\
    exists ts,
      awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
        (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (chunk * 128 + Z.of_nat lane * 4 + sub) = Some ts /\
      v_out = [fp32_binding (fma_chain acc_cur ts)]).
  { intros sub acc_cur Hsub m_out v_out Hchk.
    unfold check_typed_region_result in Hchk.
    destruct (bind_runtime_values e13' [lf_word_ind lf; ef_acc_in ef] [ScalarBinding (make_bits iw Index sub); fp32_binding acc_cur])
      as [be| | | |] eqn:Bbe;cbn [bind_execution] in Hchk;try discriminate.
    destruct (eval_region_in_context rem iw cfg ctx YieldExit [fma_f32] _ be mem)
      as [[v_raw m_raw]| | | |] eqn:Hbody;cbn [bind_execution] in Hchk;try discriminate.
    destruct (runtime_arguments_check iw [fma_f32] v_raw);[|discriminate].
    inversion Hchk;subst v_raw m_raw.
    unfold bind_runtime_values,bind_fresh in Bbe.
    destruct (e13' (lf_word_ind lf)) eqn:Fwi;cbn [bind_execution] in Bbe;[discriminate|].
    destruct (if Nat.eqb (ef_acc_in ef) (lf_word_ind lf) then Some (ScalarBinding (make_bits iw Index sub)) else e13' (ef_acc_in ef)) eqn:Fai;
      cbn [bind_execution] in Bbe;[discriminate|];inversion Bbe;subst be.
    assert (Pwi:existing_bindings_preserved e13' (fun id => if Nat.eqb id (lf_word_ind lf) then Some (ScalarBinding (make_bits iw Index sub)) else e13' id))
      by (apply awq_pres_update;exact Fwi).
    assert (Pai:existing_bindings_preserved (fun id => if Nat.eqb id (lf_word_ind lf) then Some (ScalarBinding (make_bits iw Index sub)) else e13' id)
      (fun id => if Nat.eqb id (ef_acc_in ef) then Some (fp32_binding acc_cur)
                 else if Nat.eqb id (lf_word_ind lf) then Some (ScalarBinding (make_bits iw Index sub)) else e13' id))
      by (apply awq_pres_update;exact Fai).
    assert (Pbe:existing_bindings_preserved e13'
      (fun id => if Nat.eqb id (ef_acc_in ef) then Some (fp32_binding acc_cur)
                 else if Nat.eqb id (lf_word_ind lf) then Some (ScalarBinding (make_bits iw Index sub)) else e13' id))
      by (intros ? ? H;apply Pai,Pwi;exact H).
    assert (Pbe0:existing_bindings_preserved env
      (fun id => if Nat.eqb id (ef_acc_in ef) then Some (fp32_binding acc_cur)
                 else if Nat.eqb id (lf_word_ind lf) then Some (ScalarBinding (make_bits iw Index sub)) else e13' id))
      by (intros ? ? H;apply Pbe,P1_13;exact H).
    rewrite awq_make_bits_id in * by lia.
    unfold fma_region_of in Hbody;rewrite region_prefix_execution in Hbody.
    destruct (eval_instruction_prefix rem iw cfg ctx _ _ mem) as [[rem' [fin_env fin_mem]]| | | |] eqn:Hrun;
      cbn [bind_execution] in Hbody;try discriminate.
    destruct rem' as [|rem''];
      [cbn [eval_region_in_context] in Hbody;destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in Hbody;discriminate|].
    cbn [eval_region_in_context] in Hbody.
    destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in Hbody;try discriminate.
    unfold check_runtime_region_result,check_typed_region_result in Hbody;cbn [exit_eqb] in Hbody.
    destruct (lookup_bindings fin_env [nth 7 (ef_sum ef) 0%nat]) as [res_vs| | | |] eqn:Hres;
      cbn [bind_execution] in Hbody;try discriminate.
    destruct (runtime_arguments_check iw [fma_f32] res_vs);[|discriminate];
      inversion Hbody;subst.
    assert (Elk13:e13' (lf_lane_k lf) = Some (ScalarBinding (Bits Index (chunk * 1024 + Z.of_nat lane * 32))))
      by (apply P13,P12,P11,P10,P9,P8,P7,P6,P5,P4,P3;unfold e2';rewrite Nat.eqb_refl;reflexivity).
    assert (Enzp13:e13' (ef_neg_zp ef) = Some (fp32_binding neg_zp))
      by (apply P13,P12,P11,P10,P9;unfold e8';rewrite Nat.eqb_refl;reflexivity).
    assert (Esc13:e13' (ef_scale ef) = Some (fp32_binding scale)) by (unfold e13';rewrite Nat.eqb_refl;reflexivity).
    set (be':=fun id => if Nat.eqb id (ef_acc_in ef) then Some (fp32_binding acc_cur)
                        else if Nat.eqb id (lf_word_ind lf) then Some (ScalarBinding (Bits Index sub)) else e13' id) in *.
    assert (Ewi_be:be' (lf_word_ind lf) = Some (ScalarBinding (Bits Index sub)))
      by (apply Pai;rewrite Nat.eqb_refl;reflexivity).
    assert (Eacc_be:be' (ef_acc_in ef) = Some (fp32_binding acc_cur))
      by (unfold be';rewrite Nat.eqb_refl;reflexivity).
    destruct (awq_lane_inner_word_exec rem iw cfg ctx s lf be' mem (S rem'') fin_env m_out qw_b act_v wbase chunk lane sub neg_zp scale acc_cur
      Hc Hl Hsub Hwbn Hiw ltac:(lia) Hldq Hlx
      (Pbe0 _ _ E8) (Pbe0 _ _ Ewb) (awq_pres_view env be' _ _ Pbe0 Eqw) (Pbe _ _ Elk13) Ewi_be
      Eacc_be (Pbe0 _ _ Em) (fun j Hj => Pbe0 _ _ (Esh j Hj))
      (Pbe _ _ Esc13) (Pbe _ _ Enzp13) (awq_pres_view env be' _ _ Pbe0 Eact) Hrun)
      as [-> [packed [ts [Lqw [Heval [Efin _]]]]]].
    cbn [lookup_bindings lookup_binding] in Hres;fold ef in Efin,Hres;rewrite Efin in Hres;cbn [bind_execution] in Hres;inversion Hres;subst.
    split;[reflexivity|exists ts;split;[|reflexivity]].
    destruct (awq_lane_arith chunk (Z.of_nat lane) sub Hc ltac:(lia) Hsub) as [_ [_ [Hdiv [Hzc Hzl]]]].
    unfold awq_eval_word_terms,awq_eval_zp_scale;cbv zeta;rewrite Hzc,Hzl,Hdiv,Ld4,Ld12,Lqw;fold sh4;rewrite Hneg,Hscale;exact Heval. }
  (* Unroll the 4 iterations: 0, 1, 2, 3, 4(stop) *)
  destruct rem as [|fa];[cbn in Hloop;discriminate|];cbn [run_typed_for] in Hloop.
  change (0 <? 4) with true in Hloop;destruct (signed_index_rangeb iw (0 + 1));[|discriminate].
  destruct (check_typed_region_result (runtime_arguments_check iw [fma_f32]) _) as [[v0 m0]| | | |] eqn:E0;
    cbn [bind_execution] in Hloop;try discriminate.
  destruct (Hstep 0 acc ltac:(lia) m0 v0 E0) as [-> [ts0 [Hts0 ->]]];clear E0.
  destruct fa as [|fb];[cbn in Hloop;discriminate|];cbn [run_typed_for] in Hloop.
  change (0 + 1) with 1 in Hloop;change (1 <? 4) with true in Hloop;destruct (signed_index_rangeb iw (1 + 1));[|discriminate].
  destruct (check_typed_region_result (runtime_arguments_check iw [fma_f32]) _) as [[v1 m1']| | | |] eqn:E1;
    cbn [bind_execution] in Hloop;try discriminate.
  destruct (Hstep 1 (fma_chain acc ts0) ltac:(lia) m1' v1 E1) as [-> [ts1 [Hts1 ->]]];clear E1.
  destruct fb as [|fc];[cbn in Hloop;discriminate|];cbn [run_typed_for] in Hloop.
  change (1 + 1) with 2 in Hloop;change (2 <? 4) with true in Hloop;destruct (signed_index_rangeb iw (2 + 1));[|discriminate].
  destruct (check_typed_region_result (runtime_arguments_check iw [fma_f32]) _) as [[v2 m2']| | | |] eqn:E2;
    cbn [bind_execution] in Hloop;try discriminate.
  destruct (Hstep 2 (fma_chain (fma_chain acc ts0) ts1) ltac:(lia) m2' v2 E2) as [-> [ts2 [Hts2 ->]]];clear E2.
  destruct fc as [|fd];[cbn in Hloop;discriminate|];cbn [run_typed_for] in Hloop.
  change (2 + 1) with 3 in Hloop;change (3 <? 4) with true in Hloop;destruct (signed_index_rangeb iw (3 + 1));[|discriminate].
  destruct (check_typed_region_result (runtime_arguments_check iw [fma_f32]) _) as [[v3 m3']| | | |] eqn:E3;
    cbn [bind_execution] in Hloop;try discriminate.
  destruct (Hstep 3 (fma_chain (fma_chain (fma_chain acc ts0) ts1) ts2) ltac:(lia) m3' v3 E3) as [-> [ts3 [Hts3 ->]]];clear E3.
  destruct fd as [|fe];[cbn in Hloop;change (3 + 1) with 4 in Hloop;change (4 <? 4) with false in Hloop;inversion Hloop;subst out_vals out_mem|
    cbn [run_typed_for] in Hloop;change (3 + 1) with 4 in Hloop;change (4 <? 4) with false in Hloop;inversion Hloop;subst out_vals out_mem].
  all: unfold bind_runtime_values,bind_fresh in S14;
    destruct (e13' (lf_result lf)) eqn:Fres;cbn [bind_execution] in S14;[discriminate|];
    inversion S14;subst;
    assert (P14:existing_bindings_preserved e13' (fun id => if Nat.eqb id (lf_result lf) then Some (fp32_binding (fma_chain (fma_chain (fma_chain (fma_chain acc ts0) ts1) ts2) ts3)) else e13' id))
      by (apply awq_pres_update;exact Fres);
    split;[reflexivity|exists ts0,ts1,ts2,ts3;repeat split;try assumption];
    [unfold fma_chain;rewrite !fold_left_app,Nat.eqb_refl;reflexivity|intros id w Hw';apply P14,P1_13;exact Hw'].
Qed.
