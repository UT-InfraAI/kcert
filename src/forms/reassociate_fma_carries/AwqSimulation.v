(** * End-to-end row, outer, and kernel simulation for serial AWQ FP16 reassociation.
    Links [render_awq_source s] and [render_awq_candidate s c] under FP16 value
    premises on [scales] and [activation], proving [numerical_memory_observation]
    with [reassociated_fma_fp16_output_budget] at every observed Binary16 output slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingMode FloatingCompute
  FloatingConversions FloatingValue FloatingOps FloatingNumericalBudget ExecutionOutcome
  RuntimeBinding RuntimeTypes RuntimeMemory RuntimeStructured Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref TypedStorage TypedMemref TypedMemory LaunchContext Tf32MmaContraction.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation NumericalProfiles ValuePremise.
From Kcert.Analyses.memory Require Import NumericalOutputStore.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming StructuredFuelMonotonicity StructuredEquality StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains ReassociatedFmaFp16.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax FoldSteps Observer TreeSemantics
  MemoryTransport ScopedPrefix SimulationSupport RowSupport
  AwqSyntax AwqContext AwqTermBounds AwqWordExec AwqFoldExec.
Import ListNotations.
Open Scope Z_scope.

(** ** Binary16 output slot disjointness & store effect *)
Definition fp16_output_slot (excluded:nat) (slot:floating_output_slot) : Prop :=
  output_format slot = Binary16 /\ output_allocation slot = excluded /\ exists k, output_offset slot = 2 * k.

Lemma fp16_slots_equal_or_disjoint : forall first second,
  output_format first = Binary16 -> output_format second = Binary16 ->
  (exists k, output_offset first = 2 * k) -> (exists k, output_offset second = 2 * k) ->
  first = second \/ floating_slot_disjoint first second.
Proof.
  intros [f1 a1 o1] [f2 a2 o2];cbv [output_offset output_format];intros -> -> [k1 ->] [k2 ->].
  destruct (Nat.eq_dec a1 a2) as [->|Different];[|right;left;exact Different].
  destruct (Z.eq_dec k1 k2) as [->|Different];[left;reflexivity|].
  right;right;unfold floating_slot_disjoint;cbv [output_offset output_format output_allocation floating_bytes].
  assert (k1 < k2 \/ k2 < k1) as [Less|Less] by lia;[left|right];lia.
Qed.

Theorem fp16_store_effect : forall iw cfg ctx memory view args value final,
  eval_runtime_memref_store iw cfg ctx memory (FloatingMemrefBinding Binary16 view) args value = Returned final ->
  exists raw offset allocation,
    value = FloatingBinding (FloatBits Binary16 raw) /\
    floating_raw_valid Binary16 raw /\
    resolve_memref_access iw view args = Returned offset /\
    (exists k, offset = 2 * k) /\
    memory (view_allocation view) = Some allocation /\
    final = floating_write_memory (config_byte_order cfg) memory (view_allocation view) allocation offset Binary16 raw.
Proof.
  intros iw cfg ctx memory view args value final Store.
  pose proof Store as Original.
  unfold eval_runtime_memref_store,traced_runtime_memref_store in Store.
  destruct (runtime_view_check (FloatingMemrefBinding Binary16 view)) eqn:Check;[|discriminate].
  cbn [runtime_view_layout] in Store.
  destruct value as [scalar|view'|[actual raw|actual]|format' view'];cbn [runtime_store_value] in Store;try discriminate.
  destruct (floating_format_eqb actual Binary16 && floating_raw_validb actual raw) eqn:Valid;[|discriminate].
  apply andb_true_iff in Valid as [Format RawValid].
  apply floating_format_eqb_spec in Format;subst actual.
  apply floating_raw_validb_spec in RawValid.
  assert (Typed:typed_view_valid {|typed_view_kind:=FloatingStorage Binary16;typed_view_layout:=view|}).
  { apply typed_view_check_spec;exact Check. }
  rewrite runtime_floating_store_compatibility in Original by assumption.
  destruct (typed_memref_store_safe _ _ _ _ _ _ _ _ Original) as [_ [_ [_ [offset [Resolved _]]]]].
  cbn [typed_view_layout] in Resolved.
  rewrite <- runtime_floating_store_compatibility in Original by assumption.
  destruct (actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _ Typed RawValid Resolved Original) as [allocation [Present Write]].
  exists raw,offset,allocation;split;[reflexivity|];split;[exact RawValid|];split;[exact Resolved|].
  split;[|split;[exact Present|exact Write]].
  unfold resolve_memref_access in Resolved.
  destruct (decode_indices iw args) as [indices|];[|discriminate].
  destruct (indices_check (view_extents view) indices);[|discriminate].
  destruct (nonnegative_indexb iw (view_offset view + dot_indices indices (view_strides view)));[|discriminate].
  injection Resolved as <-;unfold memref_byte_offset.
  unfold typed_view_valid in Typed;cbn in Typed;rewrite Typed;cbn.
  eexists;reflexivity.
Qed.

(** ** Transport of [awq_eval_word_terms] across memories agreeing outside [excluded] *)
Lemma awq_eval_word_terms_transport : forall iw cfg ctx excluded m1 m2 qw_b qz_b sc_v act_v wbase zbase sbase word,
  memories_agree_except excluded m1 m2 ->
  (forall v, binding_view qw_b = Some v -> view_allocation v <> excluded) ->
  (forall v, binding_view qz_b = Some v -> view_allocation v <> excluded) ->
  view_allocation sc_v <> excluded ->
  view_allocation act_v <> excluded ->
  awq_eval_word_terms iw cfg ctx m1 qw_b qz_b (FloatingMemrefBinding Binary16 sc_v) (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase word =
  awq_eval_word_terms iw cfg ctx m2 qw_b qz_b (FloatingMemrefBinding Binary16 sc_v) (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase word.
Proof.
  intros iw cfg ctx excluded m1 m2 qw_b qz_b sc_v act_v wbase zbase sbase word Agree Aqw Aqz Asc Aact.
  unfold awq_eval_word_terms,awq_eval_zp_scale.
  rewrite (transport_load iw cfg (execution_access_context ctx) excluded m1 m2 qz_b _ Agree Aqz).
  rewrite (transport_load iw cfg (execution_access_context ctx) excluded m1 m2 (FloatingMemrefBinding Binary16 sc_v) _ Agree
    ltac:(intros v Hv;cbn in Hv;inversion Hv;subst;exact Asc)).
  rewrite (transport_load iw cfg (execution_access_context ctx) excluded m1 m2 qw_b _ Agree Aqw).
  destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) m2 qz_b _) as [v| | | |];try reflexivity.
  destruct v as [ [ [ [| | | |] | ] zw | ] | | | ];try reflexivity.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) m2 (FloatingMemrefBinding Binary16 sc_v) _) as [v| | | |];try reflexivity.
  destruct v as [ | | [ [| | | | ] s16 | ] | ];try reflexivity.
  destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply _ awq_neg_one_word) as [neg_zp|];try reflexivity.
  destruct (floating_compute_format Binary16 Binary32 NearestEven s16) as [scale|];try reflexivity.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context ctx) m2 qw_b _) as [v| | | |];try reflexivity.
  destruct v as [ [ [ [| | | |] | ] packed | ] | | | ];try reflexivity.
  unfold awq_eval_word_eight.
  induction (seq 0 8) as [|j js IH];[reflexivity|].
  cbn [awq_eval_word_eight_go];unfold awq_eval_x_word.
  rewrite (transport_load iw cfg (execution_access_context ctx) excluded m1 m2 (FloatingMemrefBinding Binary16 act_v) _ Agree
    ltac:(intros v Hv;cbn in Hv;inversion Hv;subst;exact Aact)).
  rewrite IH;reflexivity.
Qed.

(** ** Helpers on [signed_bits] and [flat_map] *)
Lemma awq_signed_bits_id : forall iw z,
  2^32 <= scalar_modulus iw Index ->
  0 <= z < 2^31 ->
  signed_bits iw Index z = z.
Proof.
  intros iw z Hiw Hz;unfold signed_bits,normalize_bits,scalar_half,scalar_modulus in *;cbn [scalar_bits] in *.
  rewrite Z.mod_small by lia.
  destruct iw;cbn in Hiw |- *;change (2^Z.of_nat 31) with 2147483648;change (2^Z.of_nat 63) with 9223372036854775808;
    destruct (z >=? _) eqn:E;[rewrite Z.geb_leb in E;apply Z.leb_le in E;lia|reflexivity|
      rewrite Z.geb_leb in E;apply Z.leb_le in E;lia|reflexivity].
Qed.

Lemma awq_flat_map_ext_in : forall {A B} (f g:A -> list B) l,
  (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
Proof.
  intros A B f g;induction l as [|h t IH];intros H;[reflexivity|].
  cbn [flat_map];rewrite (H h (or_introl eq_refl)),(IH (fun a Ha => H a (or_intror Ha)));reflexivity.
Qed.

Lemma awq_flat_map_seq_mul4 : forall {A} (f:nat -> list A) (b:nat),
  flat_map (fun blk => flat_map f (seq (blk * 4) 4)) (seq 0 b) =
  flat_map f (seq 0 (b * 4)).
Proof.
  intros A f;induction b as [|b IH];[reflexivity|].
  rewrite (seq_S b 0),flat_map_app;cbn [flat_map];rewrite app_nil_r,Nat.add_0_l,IH.
  replace (S b * 4)%nat with (b * 4 + 4)%nat by lia.
  rewrite seq_app,flat_map_app,Nat.add_0_l;reflexivity.
Qed.

(** ** Rebinding FP32 carry / accumulator values without changing control or loads *)
Definition awq_in_natb (id:nat) (xs:list nat) : bool := existsb (Nat.eqb id) xs.

Lemma awq_in_natb_false : forall id xs, awq_in_natb id xs = false <-> ~ In id xs.
Proof.
  intros id xs;induction xs as [|x xs IH];cbn;[split;auto|].
  unfold awq_in_natb in *;cbn [existsb];rewrite orb_false_iff,Nat.eqb_neq,IH;
    split;[intros [H1 H2] [<-|Hin];[exact (H1 eq_refl)|exact (H2 Hin)]|intros H;split;[intros ->;exact (H (or_introl eq_refl))|intros Hin;exact (H (or_intror Hin))]].
Qed.

Definition awq_is_fma32_op (op:floating_operation) : bool :=
  match op with FloatFMA Binary32 NearestEven => true | _ => false end.

Lemma awq_is_fma32_op_true : forall op, awq_is_fma32_op op = true -> op = fma_fma.
Proof. intros op H;destruct op;try discriminate;destruct format,rounding;try discriminate;reflexivity. Qed.

Definition awq_insn_rebind_ok (changed:list nat) (insn:structured_instruction) : option (list nat) :=
  match insn with
  | ScalarInstruction r _ args =>
    if awq_in_natb r changed || existsb (fun id => awq_in_natb id changed) args then None else Some changed
  | LoadInstruction r v args =>
    if awq_in_natb r changed || awq_in_natb v changed || existsb (fun id => awq_in_natb id changed) args then None else Some changed
  | FloatingInstruction r op args =>
    if awq_in_natb r changed then None
    else if awq_is_fma32_op op then
      match args with
      | [a; b; c] => if awq_in_natb a changed || awq_in_natb b changed then None else Some (r :: changed)
      | _ => None end
    else if existsb (fun id => awq_in_natb id changed) args then None else Some changed
  | _ => None
  end.

Fixpoint awq_insns_rebind_ok (changed:list nat) (insns:list structured_instruction) : option (list nat) :=
  match insns with
  | [] => Some changed
  | insn :: rest =>
    match awq_insn_rebind_ok changed insn with
    | Some next => awq_insns_rebind_ok next rest
    | None => None end
  end.

Definition awq_envs_rebind (iw:index_width) (changed:list nat) (e1 e2:runtime_environment) : Prop :=
  (forall id, ~ In id changed -> e2 id = e1 id) /\
  (forall id, In id changed -> exists v2, e2 id = Some v2 /\ runtime_binding_check iw fma_f32 v2 = true).

Lemma awq_eval_fma_total : forall hw iw va vb vc,
  runtime_binding_check iw fma_f32 va = true ->
  runtime_binding_check iw fma_f32 vb = true ->
  runtime_binding_check iw fma_f32 vc = true ->
  exists vr,
    eval_floating_in hw iw fma_fma [va; vb; vc] = Returned vr /\
    runtime_binding_check iw fma_f32 vr = true.
Proof.
  intros hw iw va vb vc Ha Hb Hc.
  unfold fma_fma;cbn [eval_floating_in];unfold eval_floating;cbn [floating_operation_check floating_operation_operands repeat].
  unfold fma_f32 in Ha,Hb,Hc;cbn [runtime_arguments_check];rewrite Ha,Hb,Hc;cbn [andb].
  assert (Hinv:forall v, runtime_binding_check iw (FloatingType Binary32) v = true ->
    (exists w, v = fp32_binding w /\ floating_raw_valid Binary32 w) \/ v = FloatingBinding (FloatPoison Binary32)).
  { intros [| |[[| | | | ] w|[| | | | ]]|] H;cbn in H;try discriminate;
      [left;exists w;split;[reflexivity|apply floating_raw_validb_spec;exact H]|right;reflexivity]. }
  destruct (Hinv va Ha) as [[wa [-> Hwa]]| ->].
  - destruct (Hinv vb Hb) as [[wb [-> Hwb]]| ->].
    + destruct (Hinv vc Hc) as [[wc [-> Hwc]]| ->].
      * destruct (floating_compute_fma_total Binary32 NearestEven wa wb wc Hwa Hwb Hwc) as [r Hr].
        assert (Hrv:floating_raw_valid Binary32 r) by (eapply floating_compute_fma_valid;exact Hr).
        exists (fp32_binding r);unfold fp32_binding,fma_f32;cbn [eval_floating_payload];rewrite Hr;
          cbn [floating_raw_outcome bind_execution runtime_binding_check floating_operation_result
            floating_value_format floating_format_eqb floating_value_validb];
          rewrite (proj2 (floating_raw_validb_spec Binary32 r) Hrv);split;reflexivity.
      * exists (FloatingBinding (FloatPoison Binary32));split;reflexivity.
    + exists (FloatingBinding (FloatPoison Binary32));destruct (Hinv vc Hc) as [[wc [-> _]]| ->];split;reflexivity.
  - exists (FloatingBinding (FloatPoison Binary32));
    destruct (Hinv vb Hb) as [[wb [-> _]]| ->];destruct (Hinv vc Hc) as [[wc [-> _]]| ->];split;reflexivity.
Qed.

Lemma awq_lookup_scalars_agree : forall e1 e2 args changed,
  (forall id, ~ In id changed -> e2 id = e1 id) ->
  existsb (fun id => awq_in_natb id changed) args = false ->
  lookup_scalars e2 args = lookup_scalars e1 args.
Proof.
  intros e1 e2;induction args as [|a rest IH];intros changed Hag Hno;[reflexivity|].
  cbn [existsb] in Hno;apply orb_false_iff in Hno as [Ha Hrest].
  apply awq_in_natb_false in Ha;cbn [lookup_scalars];rewrite (Hag a Ha),(IH changed Hag Hrest);reflexivity.
Qed.

Lemma awq_lookup_bindings_agree : forall e1 e2 args changed,
  (forall id, ~ In id changed -> e2 id = e1 id) ->
  existsb (fun id => awq_in_natb id changed) args = false ->
  lookup_bindings e2 args = lookup_bindings e1 args.
Proof.
  intros e1 e2;induction args as [|a rest IH];intros changed Hag Hno;[reflexivity|].
  cbn [existsb] in Hno;apply orb_false_iff in Hno as [Ha Hrest].
  apply awq_in_natb_false in Ha;cbn [lookup_bindings lookup_binding];rewrite (Hag a Ha),(IH changed Hag Hrest);reflexivity.
Qed.

Lemma awq_prefix_rebind_fp32 : forall insns changed final_ch fuel iw cfg ctx e1 e2 mem rem fin1,
  awq_insns_rebind_ok changed insns = Some final_ch ->
  awq_envs_rebind iw changed e1 e2 ->
  eval_instruction_prefix fuel iw cfg ctx insns e1 mem = Returned (rem, (fin1, mem)) ->
  exists fin2,
    eval_instruction_prefix fuel iw cfg ctx insns e2 mem = Returned (rem, (fin2, mem)) /\
    awq_envs_rebind iw final_ch fin1 fin2.
Proof.
  induction insns as [|insn rest IH];intros changed final_ch fuel iw cfg ctx e1 e2 mem rem fin1 Hok Hreb Run.
  - cbn [awq_insns_rebind_ok] in Hok;inversion Hok;subst.
    cbn [eval_instruction_prefix] in Run |- *;inversion Run;subst;exists e2;auto.
  - cbn [awq_insns_rebind_ok] in Hok.
    destruct (awq_insn_rebind_ok changed insn) as [mid_ch|] eqn:Hstep;[|discriminate].
    destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [next1 [m1 [-> [Hctx [S1 R1]]]]]].
    destruct Hreb as [Hag Hch].
    destruct insn as [r op args|r v args| | | | | | | | |r op args|];cbn [awq_insn_rebind_ok] in Hstep;try discriminate.
    + destruct (awq_in_natb r changed || existsb (fun id => awq_in_natb id changed) args) eqn:Chk;[discriminate|].
      inversion Hstep;subst mid_ch;apply orb_false_iff in Chk as [Hr Hargs];apply awq_in_natb_false in Hr.
      destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs [v [L1 [Ev1 [F1 ->]]]]]].
      assert (S2:eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
        (ScalarInstruction r op args) e2 mem =
        Returned ((fun id => if Nat.eqb id r then Some (ScalarBinding v) else e2 id), mem)).
      { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
        rewrite (awq_lookup_scalars_agree e1 e2 args changed Hag Hargs),L1;cbn [bind_execution].
        rewrite Ev1;cbn [bind_execution];unfold bind_fresh;rewrite (Hag r Hr),F1;reflexivity. }
      assert (Hreb1:awq_envs_rebind iw changed
        (fun id => if Nat.eqb id r then Some (ScalarBinding v) else e1 id)
        (fun id => if Nat.eqb id r then Some (ScalarBinding v) else e2 id)).
      { split;[intros id Hid;destruct (Nat.eqb id r);[reflexivity|apply Hag;exact Hid]|].
        intros id Hid;destruct (Nat.eqb id r) eqn:Eq;[apply Nat.eqb_eq in Eq;subst;contradiction|apply Hch;exact Hid]. }
      destruct (IH changed final_ch f1 iw cfg ctx _ _ mem rem fin1 Hok Hreb1 R1) as [fin2 [Run2 Reb2]].
      exists fin2;split;[cbn [eval_instruction_prefix];rewrite Hctx,S2;exact Run2|exact Reb2].
    + destruct (awq_in_natb r changed || awq_in_natb v changed || existsb (fun id => awq_in_natb id changed) args) eqn:Chk;[discriminate|].
      inversion Hstep;subst mid_ch;apply orb_false_iff in Chk as [Hrv Hargs];apply orb_false_iff in Hrv as [Hr Hv].
      apply awq_in_natb_false in Hr,Hv.
      destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vb [ivs [val [Lv [Li [Ld [F1 ->]]]]]]]].
      assert (S2:eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
        (LoadInstruction r v args) e2 mem =
        Returned ((fun id => if Nat.eqb id r then Some val else e2 id), mem)).
      { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
        unfold lookup_runtime_view in Lv |- *;rewrite (Hag v Hv),Lv;cbn [bind_execution].
        rewrite (awq_lookup_scalars_agree e1 e2 args changed Hag Hargs),Li;cbn [bind_execution].
        rewrite Ld;cbn [bind_execution];unfold bind_fresh;rewrite (Hag r Hr),F1;reflexivity. }
      assert (Hreb1:awq_envs_rebind iw changed
        (fun id => if Nat.eqb id r then Some val else e1 id)
        (fun id => if Nat.eqb id r then Some val else e2 id)).
      { split;[intros id Hid;destruct (Nat.eqb id r);[reflexivity|apply Hag;exact Hid]|].
        intros id Hid;destruct (Nat.eqb id r) eqn:Eq;[apply Nat.eqb_eq in Eq;subst;contradiction|apply Hch;exact Hid]. }
      destruct (IH changed final_ch f1 iw cfg ctx _ _ mem rem fin1 Hok Hreb1 R1) as [fin2 [Run2 Reb2]].
      exists fin2;split;[cbn [eval_instruction_prefix];rewrite Hctx,S2;exact Run2|exact Reb2].
    + destruct (awq_in_natb r changed) eqn:Hr;[discriminate|apply awq_in_natb_false in Hr].
      destruct (awq_is_fma32_op op) eqn:Ifma.
      * apply awq_is_fma32_op_true in Ifma;subst op.
        destruct args as [|a [|b [|c [|]]]];try discriminate.
        destruct (awq_in_natb a changed || awq_in_natb b changed) eqn:Hab;[discriminate|].
        inversion Hstep;subst mid_ch;apply orb_false_iff in Hab as [Ha Hb];apply awq_in_natb_false in Ha,Hb.
        destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs [val [L1 [Ev1 [F1 ->]]]]]].
        cbn [lookup_bindings lookup_binding] in L1.
        destruct (e1 a) as [va|] eqn:Ea;cbn [bind_execution] in L1;try discriminate.
        destruct (e1 b) as [vb|] eqn:Eb;cbn [bind_execution] in L1;try discriminate.
        destruct (e1 c) as [vc1|] eqn:Ec1;cbn [bind_execution] in L1;try discriminate.
        inversion L1;subst vs.
        assert (Hargs_chk:runtime_arguments_check iw (floating_operation_operands fma_fma) [va; vb; vc1] = true).
        { unfold fma_fma in Ev1 |- *;cbn [eval_floating_in] in Ev1;unfold eval_floating in Ev1.
          destruct (floating_operation_check _ && runtime_arguments_check iw _ _) eqn:B;[|discriminate].
          apply andb_true_iff in B;exact (proj2 B). }
        unfold fma_fma in Hargs_chk;cbn [floating_operation_operands repeat runtime_arguments_check] in Hargs_chk.
        rewrite !andb_true_iff in Hargs_chk;destruct Hargs_chk as [Hva [Hvb [Hvc1 _]]].
        fold fma_f32 in Hva,Hvb,Hvc1.
        assert (Hc2:exists vc2, e2 c = Some vc2 /\ runtime_binding_check iw fma_f32 vc2 = true).
        { destruct (in_dec Nat.eq_dec c changed) as [Hc_in|Hc_out];[apply Hch;exact Hc_in|exists vc1;rewrite (Hag c Hc_out);auto]. }
        destruct Hc2 as [vc2 [Ec2 Hvc2]].
        destruct (awq_eval_fma_total (config_hardware cfg) iw va vb vc2 Hva Hvb Hvc2) as [vr2 [Ev2 Hvr2]].
        assert (S2:eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
          (FloatingInstruction r fma_fma [a; b; c]) e2 mem =
          Returned ((fun id => if Nat.eqb id r then Some vr2 else e2 id), mem)).
        { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
          cbn [lookup_bindings lookup_binding];rewrite (Hag a Ha),(Hag b Hb),Ea,Eb,Ec2;cbn [bind_execution].
          rewrite Ev2;cbn [bind_execution];unfold bind_fresh;rewrite (Hag r Hr),F1;reflexivity. }
        assert (Hreb1:awq_envs_rebind iw (r :: changed)
          (fun id => if Nat.eqb id r then Some val else e1 id)
          (fun id => if Nat.eqb id r then Some vr2 else e2 id)).
        { split.
          - intros id Hid;destruct (Nat.eqb id r) eqn:Eq;[apply Nat.eqb_eq in Eq;subst;exfalso;apply Hid;left;reflexivity|].
            apply Hag;intros Hin;apply Hid;right;exact Hin.
          - intros id [<-|Hid].
            + exists vr2;rewrite Nat.eqb_refl;auto.
            + destruct (Nat.eqb id r) eqn:Eq;[apply Nat.eqb_eq in Eq;subst;contradiction|apply Hch;exact Hid]. }
        destruct (IH (r :: changed) final_ch f1 iw cfg ctx _ _ mem rem fin1 Hok Hreb1 R1) as [fin2 [Run2 Reb2]].
        exists fin2;split;[cbn [eval_instruction_prefix];rewrite Hctx,S2;exact Run2|exact Reb2].
      * destruct (existsb (fun id => awq_in_natb id changed) args) eqn:Hargs;[discriminate|].
        inversion Hstep;subst mid_ch.
        destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs [val [L1 [Ev1 [F1 ->]]]]]].
        assert (S2:eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
          (FloatingInstruction r op args) e2 mem =
          Returned ((fun id => if Nat.eqb id r then Some val else e2 id), mem)).
        { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
          rewrite (awq_lookup_bindings_agree e1 e2 args changed Hag Hargs),L1;cbn [bind_execution].
          rewrite Ev1;cbn [bind_execution];unfold bind_fresh;rewrite (Hag r Hr),F1;reflexivity. }
        assert (Hreb1:awq_envs_rebind iw changed
          (fun id => if Nat.eqb id r then Some val else e1 id)
          (fun id => if Nat.eqb id r then Some val else e2 id)).
        { split;[intros id Hid;destruct (Nat.eqb id r);[reflexivity|apply Hag;exact Hid]|].
          intros id Hid;destruct (Nat.eqb id r) eqn:Eq;[apply Nat.eqb_eq in Eq;subst;contradiction|apply Hch;exact Hid]. }
        destruct (IH changed final_ch f1 iw cfg ctx _ _ mem rem fin1 Hok Hreb1 R1) as [fin2 [Run2 Reb2]].
        exists fin2;split;[cbn [eval_instruction_prefix];rewrite Hctx,S2;exact Run2|exact Reb2].
Qed.

(** Agreement lemma for [awq_row_post_after_trunc]: instructions not touching [avoid] *)
Definition awq_insn_avoids (avoid:list nat) (insn:structured_instruction) : bool :=
  match insn with
  | ScalarInstruction r _ args => negb (awq_in_natb r avoid || existsb (fun id => awq_in_natb id avoid) args)
  | LoadInstruction r v args => negb (awq_in_natb r avoid || awq_in_natb v avoid || existsb (fun id => awq_in_natb id avoid) args)
  | FloatingInstruction r _ args => negb (awq_in_natb r avoid || existsb (fun id => awq_in_natb id avoid) args)
  | _ => false
  end.

Lemma awq_prefix_avoid_agree : forall insns avoid fuel iw cfg ctx e1 e2 mem rem fin1,
  forallb (awq_insn_avoids avoid) insns = true ->
  (forall id, ~ In id avoid -> e2 id = e1 id) ->
  eval_instruction_prefix fuel iw cfg ctx insns e1 mem = Returned (rem, (fin1, mem)) ->
  exists fin2,
    eval_instruction_prefix fuel iw cfg ctx insns e2 mem = Returned (rem, (fin2, mem)) /\
    (forall id, ~ In id avoid -> fin2 id = fin1 id).
Proof.
  induction insns as [|insn rest IH];intros avoid fuel iw cfg ctx e1 e2 mem rem fin1 Hav Hag Run.
  - cbn [eval_instruction_prefix] in Run |- *;inversion Run;subst;exists e2;auto.
  - cbn [forallb] in Hav;apply andb_true_iff in Hav as [Hi Hr].
    destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [next1 [m1 [-> [Hctx [S1 R1]]]]]].
    destruct insn as [r op args|r v args| | | | | | | | |r op args|];cbn [awq_insn_avoids] in Hi;try discriminate.
    + apply negb_true_iff,orb_false_iff in Hi as [Hra Hargs];apply awq_in_natb_false in Hra.
      destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs [v [L1 [Ev1 [F1 ->]]]]]].
      assert (S2:eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
        (ScalarInstruction r op args) e2 mem = Returned ((fun id => if Nat.eqb id r then Some (ScalarBinding v) else e2 id), mem)).
      { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
        rewrite (awq_lookup_scalars_agree e1 e2 args avoid Hag Hargs),L1;cbn [bind_execution].
        rewrite Ev1;cbn [bind_execution];unfold bind_fresh;rewrite (Hag r Hra),F1;reflexivity. }
      destruct (IH avoid f1 iw cfg ctx _ _ mem rem fin1 Hr
        (fun id Hid => match Nat.eqb id r as b return (if b then _ else e2 id) = (if b then _ else e1 id) with true => eq_refl | false => Hag id Hid end) R1)
        as [fin2 [Run2 Hag2]].
      exists fin2;split;[cbn [eval_instruction_prefix];rewrite Hctx,S2;exact Run2|exact Hag2].
    + apply negb_true_iff,orb_false_iff in Hi as [Hrv Hargs];apply orb_false_iff in Hrv as [Hra Hva];apply awq_in_natb_false in Hra,Hva.
      destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vb [ivs [val [Lv [Li [Ld [F1 ->]]]]]]]].
      assert (S2:eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
        (LoadInstruction r v args) e2 mem = Returned ((fun id => if Nat.eqb id r then Some val else e2 id), mem)).
      { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
        unfold lookup_runtime_view in Lv |- *;rewrite (Hag v Hva),Lv;cbn [bind_execution].
        rewrite (awq_lookup_scalars_agree e1 e2 args avoid Hag Hargs),Li;cbn [bind_execution].
        rewrite Ld;cbn [bind_execution];unfold bind_fresh;rewrite (Hag r Hra),F1;reflexivity. }
      destruct (IH avoid f1 iw cfg ctx _ _ mem rem fin1 Hr
        (fun id Hid => match Nat.eqb id r as b return (if b then _ else e2 id) = (if b then _ else e1 id) with true => eq_refl | false => Hag id Hid end) R1)
        as [fin2 [Run2 Hag2]].
      exists fin2;split;[cbn [eval_instruction_prefix];rewrite Hctx,S2;exact Run2|exact Hag2].
    + apply negb_true_iff,orb_false_iff in Hi as [Hra Hargs];apply awq_in_natb_false in Hra.
      destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs [val [L1 [Ev1 [F1 ->]]]]]].
      assert (S2:eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
        (FloatingInstruction r op args) e2 mem = Returned ((fun id => if Nat.eqb id r then Some val else e2 id), mem)).
      { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
        rewrite (awq_lookup_bindings_agree e1 e2 args avoid Hag Hargs),L1;cbn [bind_execution].
        rewrite Ev1;cbn [bind_execution];unfold bind_fresh;rewrite (Hag r Hra),F1;reflexivity. }
      destruct (IH avoid f1 iw cfg ctx _ _ mem rem fin1 Hr
        (fun id Hid => match Nat.eqb id r as b return (if b then _ else e2 id) = (if b then _ else e1 id) with true => eq_refl | false => Hag id Hid end) R1)
        as [fin2 [Run2 Hag2]].
      exists fin2;split;[cbn [eval_instruction_prefix];rewrite Hctx,S2;exact Run2|exact Hag2].
Qed.

Definition awq_insn_lt (base:nat) (insn:structured_instruction) : bool :=
  match insn with
  | ScalarInstruction r _ args => Nat.ltb r base && forallb (fun id => Nat.ltb id base) args
  | LoadInstruction r v args => Nat.ltb r base && Nat.ltb v base && forallb (fun id => Nat.ltb id base) args
  | FloatingInstruction r _ args => Nat.ltb r base && forallb (fun id => Nat.ltb id base) args
  | _ => false
  end.

Lemma awq_prefix_avoid_scoped_both : forall insns base avoid f1 f2 iw cfg ctx e1 e2 mem r1 r2 fin1 fin2,
  forallb (awq_insn_avoids avoid) insns = true ->
  forallb (awq_insn_lt base) insns = true ->
  (forall id v, (id < base)%nat -> ~ In id avoid -> e1 id = Some v -> e2 id = Some v) ->
  eval_instruction_prefix f1 iw cfg ctx insns e1 mem = Returned (r1, (fin1, mem)) ->
  eval_instruction_prefix f2 iw cfg ctx insns e2 mem = Returned (r2, (fin2, mem)) ->
  forall id v, (id < base)%nat -> ~ In id avoid -> fin1 id = Some v -> fin2 id = Some v.
Proof.
  induction insns as [|insn rest IH];intros base avoid f1 f2 iw cfg ctx e1 e2 mem r1 r2 fin1 fin2 Hav Hlt Hag R1 R2.
  - cbn [eval_instruction_prefix] in R1,R2;inversion R1;inversion R2;subst;exact Hag.
  - cbn [forallb] in Hav,Hlt;apply andb_true_iff in Hav as [Havi Havr];apply andb_true_iff in Hlt as [Hlti Hltr].
    destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f1' [n1 [m1 [-> [_ [S1 R1']]]]]].
    destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R2) as [f2' [n2 [m2 [-> [_ [S2 R2']]]]]].
    assert (Hls:forall args vs1 vs2,
      existsb (fun id => awq_in_natb id avoid) args = false ->
      forallb (fun id => Nat.ltb id base) args = true ->
      lookup_scalars e1 args = Returned vs1 -> lookup_scalars e2 args = Returned vs2 -> vs2 = vs1).
    { induction args as [|a ars IHa];intros vs1 vs2 Ha1 Ha2 L1 L2;[inversion L1;inversion L2;reflexivity|].
      cbn [existsb] in Ha1;apply orb_false_iff in Ha1 as [Ha1a Ha1r];apply awq_in_natb_false in Ha1a.
      cbn [forallb] in Ha2;apply andb_true_iff in Ha2 as [Ha2a Ha2r];apply Nat.ltb_lt in Ha2a.
      cbn [lookup_scalars] in L1,L2;destruct (e1 a) as [[va1| | |]|] eqn:Ea1;cbn [bind_execution] in L1;try discriminate.
      rewrite (Hag a _ Ha2a Ha1a Ea1) in L2;cbn [bind_execution] in L2.
      destruct (lookup_scalars e1 ars) as [vr1| | | |] eqn:Lr1;cbn [bind_execution] in L1;try discriminate.
      destruct (lookup_scalars e2 ars) as [vr2| | | |] eqn:Lr2;cbn [bind_execution] in L2;try discriminate.
      inversion L1;inversion L2;subst;f_equal;eapply IHa;eauto. }
    assert (Hlb:forall args vs1 vs2,
      existsb (fun id => awq_in_natb id avoid) args = false ->
      forallb (fun id => Nat.ltb id base) args = true ->
      lookup_bindings e1 args = Returned vs1 -> lookup_bindings e2 args = Returned vs2 -> vs2 = vs1).
    { induction args as [|a ars IHa];intros vs1 vs2 Ha1 Ha2 L1 L2;[inversion L1;inversion L2;reflexivity|].
      cbn [existsb] in Ha1;apply orb_false_iff in Ha1 as [Ha1a Ha1r];apply awq_in_natb_false in Ha1a.
      cbn [forallb] in Ha2;apply andb_true_iff in Ha2 as [Ha2a Ha2r];apply Nat.ltb_lt in Ha2a.
      cbn [lookup_bindings lookup_binding] in L1,L2;destruct (e1 a) as [va1|] eqn:Ea1;cbn [bind_execution] in L1;try discriminate.
      rewrite (Hag a _ Ha2a Ha1a Ea1) in L2;cbn [bind_execution] in L2.
      destruct (lookup_bindings e1 ars) as [vr1| | | |] eqn:Lr1;cbn [bind_execution] in L1;try discriminate.
      destruct (lookup_bindings e2 ars) as [vr2| | | |] eqn:Lr2;cbn [bind_execution] in L2;try discriminate.
      inversion L1;inversion L2;subst;f_equal;eapply IHa;eauto. }
    destruct insn as [r op args|r v args| | | | | | | | |r op args|];cbn [awq_insn_avoids awq_insn_lt] in Havi,Hlti;try discriminate.
    + apply negb_true_iff,orb_false_iff in Havi as [Hra Hargs];apply andb_true_iff in Hlti as [Hrl Hargs_lt].
      destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs1 [v1 [L1 [Ev1 [F1 ->]]]]]].
      destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [vs2 [v2 [L2 [Ev2 [F2 ->]]]]]].
      pose proof (Hls args vs1 vs2 Hargs Hargs_lt L1 L2) as ->;rewrite Ev1 in Ev2;inversion Ev2;subst v2.
      eapply IH;[exact Havr|exact Hltr| |exact R1'|exact R2'].
      intros id w Hid Hna He1;cbn beta in He1 |- *;destruct (Nat.eqb id r) in He1 |- *;[exact He1|apply Hag;assumption].
    + apply negb_true_iff,orb_false_iff in Havi as [Hrv Hargs];apply orb_false_iff in Hrv as [Hra Hva];apply awq_in_natb_false in Hva.
      apply andb_true_iff in Hlti as [Hrvl Hargs_lt];apply andb_true_iff in Hrvl as [Hrl Hvl];apply Nat.ltb_lt in Hvl.
      destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vb1 [ivs1 [val1 [Lv1 [Li1 [Ld1 [F1 ->]]]]]]]].
      destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [vb2 [ivs2 [val2 [Lv2 [Li2 [Ld2 [F2 ->]]]]]]]].
      assert (VbEq:vb2 = vb1).
      { unfold lookup_runtime_view in Lv1,Lv2;destruct (e1 v) as [vv|] eqn:Ev1;[|discriminate];rewrite (Hag v vv Hvl Hva Ev1) in Lv2;congruence. }
      subst vb2;pose proof (Hls args ivs1 ivs2 Hargs Hargs_lt Li1 Li2) as ->;rewrite Ld1 in Ld2;inversion Ld2;subst val2.
      eapply IH;[exact Havr|exact Hltr| |exact R1'|exact R2'].
      intros id w Hid Hna He1;cbn beta in He1 |- *;destruct (Nat.eqb id r) in He1 |- *;[exact He1|apply Hag;assumption].
    + apply negb_true_iff,orb_false_iff in Havi as [Hra Hargs];apply andb_true_iff in Hlti as [Hrl Hargs_lt].
      destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs1 [v1 [L1 [Ev1 [F1 ->]]]]]].
      destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [vs2 [v2 [L2 [Ev2 [F2 ->]]]]]].
      pose proof (Hlb args vs1 vs2 Hargs Hargs_lt L1 L2) as ->;rewrite Ev1 in Ev2;inversion Ev2;subst v2.
      eapply IH;[exact Havr|exact Hltr| |exact R1'|exact R2'].
      intros id w Hid Hna He1;cbn beta in He1 |- *;destruct (Nat.eqb id r) in He1 |- *;[exact He1|apply Hag;assumption].
Qed.

(** ** 1. Serial fold execution + observer agreement *)
Lemma awq_serial_loop_run : forall fuel ofuel iw cfg ctx s env mem
  qw_b qz_b sc_v act_v wbase zbase sbase (W:nat) (start:nat) acc out_vals out_mem final_ch,
  let ef := awq_s_eight s in
  (fuel <= ofuel)%nat ->
  awq_insns_rebind_ok [awq_fold_carry s] (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) = Some final_ch ->
  awq_row_env_ok iw s env qw_b qz_b sc_v act_v wbase zbase sbase ->
  length (ef_dequant ef) = 8%nat -> length (ef_x ef) = 8%nat ->
  env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
  (forall j, (j < 8)%nat -> env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))) ->
  lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  ef_acc_in ef = awq_fold_carry s ->
  (start <= W)%nat ->
  Z.of_nat W * 8 < scalar_modulus iw Index ->
  run_typed_for fuel iw (runtime_arguments_check iw [fma_f32])
    (fun iv carried m =>
      bind_execution (bind_runtime_values env [awq_word_ind s; awq_fold_carry s] (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => eval_region_in_context fuel iw cfg ctx YieldExit [fma_f32] (render_awq_serial_word_body s) local m))
    (Z.of_nat start) (Z.of_nat W) 1 [fp32_binding acc] mem = Returned (out_vals, out_mem) ->
  out_mem = mem /\
  exists per_word : nat -> list (Z * Z),
    (forall w, (start <= w < W)%nat ->
      awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
        (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (Z.of_nat w) = Some (per_word w)) /\
    out_vals = [fp32_binding (fma_chain acc (flat_map per_word (seq start (W - start))))] /\
    fma_collect ofuel (awq_observe_word iw cfg ctx ofuel s env mem) (Z.of_nat start) (Z.of_nat W) 1 =
      Returned (map (fun '(a, b) => (fp32_binding a, fp32_binding b)) (flat_map per_word (seq start (W - start)))).
Proof.
  intros fuel ofuel iw cfg ctx s env mem qw_b qz_b sc_v act_v wbase zbase sbase W.
  assert (Hgen:forall rem_fuel ofuel' start acc out_vals out_mem final_ch,
    (rem_fuel <= fuel)%nat -> (fuel <= ofuel)%nat -> (rem_fuel <= ofuel')%nat ->
    let ef := awq_s_eight s in
    awq_insns_rebind_ok [awq_fold_carry s] (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) = Some final_ch ->
    awq_row_env_ok iw s env qw_b qz_b sc_v act_v wbase zbase sbase ->
    length (ef_dequant ef) = 8%nat -> length (ef_x ef) = 8%nat ->
    env (ef_mask ef) = Some (ScalarBinding (Bits (Integer W32) 15)) ->
    (forall j, (j < 8)%nat -> env (nth j (ef_shifts ef) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))) ->
    lookup_runtime_view env (ef_activation ef) = Returned (FloatingMemrefBinding Binary16 act_v) ->
    ef_acc_in ef = awq_fold_carry s ->
    (start <= W)%nat ->
    Z.of_nat W * 8 < scalar_modulus iw Index ->
    run_typed_for rem_fuel iw (runtime_arguments_check iw [fma_f32])
      (fun iv carried m =>
        bind_execution (bind_runtime_values env [awq_word_ind s; awq_fold_carry s] (ScalarBinding (make_bits iw Index iv) :: carried))
          (fun local => eval_region_in_context fuel iw cfg ctx YieldExit [fma_f32] (render_awq_serial_word_body s) local m))
      (Z.of_nat start) (Z.of_nat W) 1 [fp32_binding acc] mem = Returned (out_vals, out_mem) ->
    out_mem = mem /\
    exists per_word : nat -> list (Z * Z),
      (forall w, (start <= w < W)%nat ->
        awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
          (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (Z.of_nat w) = Some (per_word w)) /\
      out_vals = [fp32_binding (fma_chain acc (flat_map per_word (seq start (W - start))))] /\
      fma_collect ofuel' (awq_observe_word iw cfg ctx ofuel s env mem) (Z.of_nat start) (Z.of_nat W) 1 =
        Returned (map (fun '(a, b) => (fp32_binding a, fp32_binding b)) (flat_map per_word (seq start (W - start))))).
  { induction rem_fuel as [|rf IH];intros ofuel' start acc out_vals out_mem final_ch Hrf Hof Hro ef
      HrebOk Hok Hldq Hlx Em Esh Eact HaccId Hle HW8 Run.
    - cbn [run_typed_for] in Run.
      destruct (Z.of_nat start <? Z.of_nat W) eqn:Lt;[discriminate|apply Z.ltb_ge in Lt].
      assert (Heq:start = W) by lia;subst start;rewrite Nat.sub_diag;cbn [seq flat_map map fma_chain].
      inversion Run;subst.
      split;[reflexivity|exists (fun _ => []);repeat split;[intros w Hw;lia|]].
      destruct ofuel';cbn [fma_collect];rewrite Z.ltb_irrefl;reflexivity.
    - cbn [run_typed_for] in Run.
      destruct (Z.of_nat start <? Z.of_nat W) eqn:Lt.
      + apply Z.ltb_lt in Lt.
        destruct (signed_index_rangeb iw (Z.of_nat start + 1));[|discriminate].
        unfold check_typed_region_result in Run.
        destruct (bind_runtime_values env [awq_word_ind s; awq_fold_carry s]
          [ScalarBinding (make_bits iw Index (Z.of_nat start)); fp32_binding acc]) as [be| | | |] eqn:Bbe;
          cbn [bind_execution] in Run;try discriminate.
        destruct (eval_region_in_context fuel iw cfg ctx YieldExit [fma_f32] (render_awq_serial_word_body s) be mem)
          as [[v_step m_step]| | | |] eqn:Ebody;cbn [bind_execution] in Run;try discriminate.
        destruct (runtime_arguments_check iw [fma_f32] v_step);cbn [bind_execution] in Run;[|discriminate].
        unfold bind_runtime_values,bind_fresh in Bbe.
        destruct (env (awq_word_ind s)) eqn:Fwi;cbn [bind_execution] in Bbe;[discriminate|].
        destruct (if Nat.eqb (awq_fold_carry s) (awq_word_ind s) then Some (ScalarBinding (make_bits iw Index (Z.of_nat start))) else env (awq_fold_carry s))
          eqn:Ffc;cbn [bind_execution] in Bbe;[discriminate|];inversion Bbe;subst be.
        assert (Hbe_pres:existing_bindings_preserved env
          (fun id => if Nat.eqb id (awq_fold_carry s) then Some (fp32_binding acc)
                     else if Nat.eqb id (awq_word_ind s) then Some (ScalarBinding (make_bits iw Index (Z.of_nat start))) else env id)).
        { intros id v Hv.
          destruct (Nat.eqb id (awq_fold_carry s)) eqn:Ec;[apply Nat.eqb_eq in Ec;subst;
            destruct (Nat.eqb (awq_fold_carry s) (awq_word_ind s)) in Ffc;[discriminate|congruence]|].
          destruct (Nat.eqb id (awq_word_ind s)) eqn:Ew;[apply Nat.eqb_eq in Ew;subst;congruence|exact Hv]. }
        rewrite (awq_make_bits_id iw Index (Z.of_nat start) ltac:(lia)) in *.
        set (be':=fun id => if Nat.eqb id (awq_fold_carry s) then Some (fp32_binding acc)
                            else if Nat.eqb id (awq_word_ind s) then Some (ScalarBinding (Bits Index (Z.of_nat start))) else env id) in *.
        unfold render_awq_serial_word_body,fma_region_of in Ebody;rewrite region_prefix_execution in Ebody.
        destruct (eval_instruction_prefix fuel iw cfg ctx _ be' mem) as [[rem' [fin_env fin_mem]]| | | |] eqn:Hrun;
          cbn [bind_execution] in Ebody;try discriminate.
        destruct rem' as [|rem''];
          [cbn [eval_region_in_context] in Ebody;destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in Ebody;discriminate|].
        cbn [eval_region_in_context] in Ebody.
        destruct (check_execution_context iw ctx) as [[]| | | |] eqn:Hctx;cbn [bind_execution] in Ebody;try discriminate.
        unfold check_runtime_region_result,check_typed_region_result in Ebody;cbn [exit_eqb] in Ebody;fold ef in Ebody.
        destruct (lookup_bindings fin_env [nth 7 (ef_sum ef) 0%nat]) as [res_vs| | | |] eqn:Hres;
          cbn [bind_execution] in Ebody;try discriminate.
        destruct (runtime_arguments_check iw [fma_f32] res_vs);[|discriminate];inversion Ebody;subst v_step fin_mem.
        assert (Hok_be:awq_row_env_ok iw s be' qw_b qz_b sc_v act_v wbase zbase sbase).
        { destruct Hok;constructor;try (apply Hbe_pres;assumption);try (eapply awq_pres_view;[exact Hbe_pres|assumption]);assumption. }
        assert (Ewi_be:be' (awq_word_ind s) = Some (ScalarBinding (Bits Index (Z.of_nat start)))).
        { unfold be';destruct (Nat.eqb (awq_word_ind s) (awq_fold_carry s)) eqn:Eq.
          - apply Nat.eqb_eq in Eq;rewrite Eq,Nat.eqb_refl in Ffc;discriminate.
          - rewrite Nat.eqb_refl;reflexivity. }
        assert (Efc_be:be' (awq_fold_carry s) = Some (fp32_binding acc)) by (unfold be';rewrite Nat.eqb_refl;reflexivity).
        assert (Hrun':eval_instruction_prefix fuel iw cfg ctx (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) be' mem = Returned (S rem'', (fin_env, m_step))).
        { unfold render_awq_serial_word_body;rewrite awq_region_spine_of;cbn [fst];exact Hrun. }
        destruct (awq_serial_word_exec fuel iw cfg ctx s be' mem (S rem'') fin_env m_step qw_b qz_b sc_v act_v wbase zbase sbase (Z.of_nat start) acc
          Hok_be Hldq Hlx (Hbe_pres _ _ Em) (fun j Hj => Hbe_pres _ _ (Esh j Hj)) (awq_pres_view env be' _ _ Hbe_pres Eact)
          Ewi_be Efc_be HaccId ltac:(lia) ltac:(lia) Hrun')
          as [-> [ts [Hts [Efin [_ _]]]]].
        cbn [lookup_bindings lookup_binding] in Hres;fold ef in Efin,Hres;rewrite Efin in Hres;cbn [bind_execution] in Hres;inversion Hres;subst res_vs.
        (* Observer at start: rebind awq_fold_carry to 0 *)
        set (be0:=fun id => if Nat.eqb id (awq_fold_carry s) then Some (fp32_binding 0)
                            else if Nat.eqb id (awq_word_ind s) then Some (ScalarBinding (Bits Index (Z.of_nat start))) else env id).
        assert (Hreb0:awq_envs_rebind iw [awq_fold_carry s] be' be0).
        { split.
          - intros id Hid;unfold be',be0;destruct (Nat.eqb id (awq_fold_carry s)) eqn:Eq;
              [apply Nat.eqb_eq in Eq;exfalso;apply Hid;left;symmetry;exact Eq|reflexivity].
          - intros id [<-|[]];exists (fp32_binding 0);unfold be0;rewrite Nat.eqb_refl;split;[reflexivity|reflexivity]. }
        destruct (awq_prefix_rebind_fp32 _ _ _ fuel iw cfg ctx be' be0 mem (S rem'') fin_env HrebOk Hreb0 Hrun')
          as [fin0 [Hrun0 _]].
        assert (Hbe0_pres:existing_bindings_preserved env be0).
        { intros id v Hv;unfold be0.
          destruct (Nat.eqb id (awq_fold_carry s)) eqn:Ec;[apply Nat.eqb_eq in Ec;subst;
            destruct (Nat.eqb (awq_fold_carry s) (awq_word_ind s)) in Ffc;[discriminate|congruence]|].
          destruct (Nat.eqb id (awq_word_ind s)) eqn:Ew;[apply Nat.eqb_eq in Ew;subst;congruence|exact Hv]. }
        assert (Hok_be0:awq_row_env_ok iw s be0 qw_b qz_b sc_v act_v wbase zbase sbase).
        { destruct Hok;constructor;try (apply Hbe0_pres;assumption);try (eapply awq_pres_view;[exact Hbe0_pres|assumption]);assumption. }
        assert (Ewi_be0:be0 (awq_word_ind s) = Some (ScalarBinding (Bits Index (Z.of_nat start)))).
        { unfold be0;destruct (Nat.eqb (awq_word_ind s) (awq_fold_carry s)) eqn:Eq.
          - apply Nat.eqb_eq in Eq;rewrite Eq,Nat.eqb_refl in Ffc;discriminate.
          - rewrite Nat.eqb_refl;reflexivity. }
        destruct (awq_serial_word_exec fuel iw cfg ctx s be0 mem (S rem'') fin0 mem qw_b qz_b sc_v act_v wbase zbase sbase (Z.of_nat start) 0
          Hok_be0 Hldq Hlx (Hbe0_pres _ _ Em) (fun j Hj => Hbe0_pres _ _ (Esh j Hj)) (awq_pres_view env be0 _ _ Hbe0_pres Eact)
          Ewi_be0 ltac:(unfold be0;rewrite Nat.eqb_refl;reflexivity) HaccId ltac:(lia) ltac:(lia) Hrun0)
          as [_ [ts0 [Hts0 [_ [Ecoll0 _]]]]].
        rewrite Hts in Hts0;inversion Hts0;subst ts0.
        assert (Hobs_step:awq_observe_word iw cfg ctx ofuel s env mem (Z.of_nat start) =
          Returned (map (fun '(a, b) => (fp32_binding a, fp32_binding b)) ts)).
        { unfold awq_observe_word;cbn [fma_region_spine];unfold render_awq_serial_word_body in Hrun0 |- *;
            rewrite awq_region_spine_of in Hrun0 |- *;cbn [fst] in Hrun0.
          rewrite (awq_make_bits_id iw Index (Z.of_nat start) ltac:(lia)).
          unfold bind_runtime_values,bind_fresh;rewrite Fwi;cbn [bind_execution].
          destruct (Nat.eqb (awq_fold_carry s) (awq_word_ind s)) eqn:Eq in Ffc |- *;[discriminate|].
          rewrite Ffc;cbn [bind_execution].
          pose proof (prefix_complete_more_fuel _ fuel ofuel iw cfg ctx be0 mem (S rem'') fin0 mem Hof Hrun0) as Hmore.
          unfold fma_zero_binding,be0,fp32_binding in Hmore |- *;rewrite Hmore;cbn [bind_execution];exact Ecoll0. }
        destruct ofuel' as [|ofuel''];[lia|].
        replace (Z.of_nat start + 1) with (Z.of_nat (S start)) in Run by lia.
        destruct (IH ofuel'' (S start) (fma_chain acc ts) out_vals out_mem final_ch ltac:(lia) Hof ltac:(lia)
          HrebOk Hok Hldq Hlx Em Esh Eact HaccId ltac:(lia) HW8 Run)
          as [-> [pw [Hpw [Hout Hobs]]]].
        set (pw':=fun w => if Nat.eqb w start then ts else pw w).
        assert (Hfm_rest:flat_map pw' (seq (S start) (W - S start)) = flat_map pw (seq (S start) (W - S start))).
        { apply awq_flat_map_ext_in;intros w Hw;apply in_seq in Hw;unfold pw';destruct (Nat.eqb w start) eqn:E;[apply Nat.eqb_eq in E;lia|reflexivity]. }
        split;[reflexivity|exists pw';repeat split].
        * intros w Hw;unfold pw';destruct (Nat.eqb w start) eqn:E;[apply Nat.eqb_eq in E;subst;exact Hts|apply Nat.eqb_neq in E;apply Hpw;lia].
        * replace (W - start)%nat with (S (W - S start))%nat by lia;cbn [seq flat_map];unfold pw' at 1;rewrite Nat.eqb_refl,Hfm_rest.
          unfold fma_chain in Hout |- *;rewrite fold_left_app;exact Hout.
        * cbn [fma_collect];destruct (Z.of_nat start <? Z.of_nat W) eqn:Lt2;[|apply Z.ltb_ge in Lt2;lia].
          rewrite Hobs_step;cbn [bind_execution];replace (Z.of_nat start + 1) with (Z.of_nat (S start)) by lia;rewrite Hobs;cbn [bind_execution].
          replace (W - start)%nat with (S (W - S start))%nat by lia;cbn [seq flat_map];unfold pw' at 1;rewrite Nat.eqb_refl,Hfm_rest,map_app;reflexivity.
      + apply Z.ltb_ge in Lt;assert (Heq:start = W) by lia;subst start;rewrite Nat.sub_diag;cbn [seq flat_map map fma_chain].
        inversion Run;subst.
        split;[reflexivity|exists (fun _ => []);repeat split;[intros w Hw;lia|]].
        destruct ofuel';cbn [fma_collect];rewrite Z.ltb_irrefl;reflexivity. }
  intros;eapply Hgen;eauto;lia.
Qed.

(** ** 2. Candidate lanes execution (shared for both the 32-lane tile loop and the static tail) *)
Record awq_lane_ok (s:awq_source_shape) (env:runtime_environment) (chunk_op:nat) (lane:nat) (lf:awq_lane_fold) : Prop := {
  alo_chunk: lf_chunk_operand lf = chunk_op;
  alo_lk: env (lf_lane_k_const lf) = Some (ScalarBinding (Bits Index (Z.of_nat lane * 32)));
  alo_lg: env (lf_lane_group_const lf) = Some (ScalarBinding (Bits Index (Z.of_nat lane / 4)));
  alo_zs: env (lf_zero_shift_const lf) = Some (ScalarBinding (Bits (Integer W32) (4 * (Z.of_nat lane / 4))));
  alo_mask: env (ef_mask (lf_eight lf)) = Some (ScalarBinding (Bits (Integer W32) 15));
  alo_shifts: forall j, (j < 8)%nat -> env (nth j (ef_shifts (lf_eight lf)) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)));
  alo_act: ef_activation (lf_eight lf) = ef_activation (awq_s_eight s);
  alo_ldq: length (ef_dequant (lf_eight lf)) = 8%nat;
  alo_lx: length (ef_x (lf_eight lf)) = 8%nat
}.

Lemma awq_lanes_prefix_exec : forall lanes start fuel iw cfg ctx s tile_k_const chunk_op env mem rem local final
  qw_b qz_b sc_v act_v wbase zbase sbase chunk (accs:nat -> Z) (per_word:nat -> list (Z * Z)) (W:nat),
  (start + length lanes <= 32)%nat ->
  0 <= chunk ->
  (Z.to_nat chunk * 128 + (start + length lanes) * 4 <= W)%nat ->
  awq_row_env_ok iw s env qw_b qz_b sc_v act_v wbase zbase sbase ->
  lookup_runtime_view env (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  env tile_k_const = Some (ScalarBinding (Bits Index 1024)) ->
  env chunk_op = Some (ScalarBinding (Bits Index chunk)) ->
  Z.of_nat W * 8 < scalar_modulus iw Index ->
  (forall w, (w < W)%nat ->
    awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (Z.of_nat w) = Some (per_word w)) ->
  (forall i, (i < length lanes)%nat ->
    let lf := nth i lanes (hd (nth 0 lanes (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) lanes) in
    awq_lane_ok s env chunk_op (start + i) lf /\
    env (lf_carry_in lf) = Some (fp32_binding (accs (start + i)%nat))) ->
  eval_instruction_prefix fuel iw cfg ctx (flat_map (render_awq_lane_fold s tile_k_const) lanes) env mem = Returned (rem, (local, final)) ->
  final = mem /\
  existing_bindings_preserved env local /\
  (forall i, (i < length lanes)%nat ->
    let lf := nth i lanes (hd (nth 0 lanes (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) lanes) in
    local (lf_result lf) = Some (fp32_binding (fma_chain (accs (start + i)%nat)
      (flat_map per_word (seq (Z.to_nat chunk * 128 + (start + i) * 4) 4))))).
Proof.
  induction lanes as [|lf rest IH];intros start fuel iw cfg ctx s tile_k_const chunk_op env mem rem local final
    qw_b qz_b sc_v act_v wbase zbase sbase chunk accs per_word W
    Hlen Hc HW Hok Eact Etk Ech HW8 Hpw Hlanes Run.
  - cbn [flat_map eval_instruction_prefix] in Run;inversion Run;subst;repeat split;[intros ? ? H;exact H|intros ? H;cbn in H;lia].
  - cbn [flat_map] in Run;destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [P1 P2]]]].
    destruct (Hlanes 0%nat ltac:(cbn;lia)) as [Hok0 Ecarry0];cbn [nth] in Hok0,Ecarry0;rewrite Nat.add_0_r in Hok0,Ecarry0.
    destruct Hok0 as [Hch0 Elk0 Elg0 Ezs0 Em0 Esh0 Eact0 Hldq0 Hlx0].
    assert (Hw3_lt:(Z.to_nat chunk * 128 + start * 4 + 3 < W)%nat) by (cbn [length] in HW;lia).
    assert (Hch_eq:Z.of_nat (Z.to_nat chunk) = chunk) by (apply Z2Nat.id;exact Hc).
    destruct (awq_lane_fold_exec fuel iw cfg ctx s tile_k_const lf env mem f1 e1 m1 qw_b qz_b sc_v act_v wbase zbase sbase chunk start (accs start)
      Hok Hldq0 Hlx0 Etk ltac:(rewrite Hch0;exact Ech) Elk0 Elg0 Ezs0 Ecarry0 Em0 Esh0
      ltac:(rewrite Eact0;exact Eact) Hc ltac:(cbn [length] in Hlen;lia) ltac:(lia) P1)
      as [-> [ts0 [ts1 [ts2 [ts3 [Ht0 [Ht1 [Ht2 [Ht3 [Eres0 Pres1]]]]]]]]]].
    assert (Hts_eq:ts0 ++ ts1 ++ ts2 ++ ts3 = flat_map per_word (seq (Z.to_nat chunk * 128 + start * 4) 4)).
    { cbn [seq flat_map];rewrite app_nil_r.
      pose proof (Hpw (Z.to_nat chunk * 128 + start * 4 + 0)%nat ltac:(lia)) as Hp0.
      pose proof (Hpw (Z.to_nat chunk * 128 + start * 4 + 1)%nat ltac:(lia)) as Hp1.
      pose proof (Hpw (Z.to_nat chunk * 128 + start * 4 + 2)%nat ltac:(lia)) as Hp2.
      pose proof (Hpw (Z.to_nat chunk * 128 + start * 4 + 3)%nat ltac:(lia)) as Hp3.
      replace (Z.of_nat (Z.to_nat chunk * 128 + start * 4 + 0)) with (chunk * 128 + Z.of_nat start * 4 + 0) in Hp0 by lia.
      replace (Z.of_nat (Z.to_nat chunk * 128 + start * 4 + 1)) with (chunk * 128 + Z.of_nat start * 4 + 1) in Hp1 by lia.
      replace (Z.of_nat (Z.to_nat chunk * 128 + start * 4 + 2)) with (chunk * 128 + Z.of_nat start * 4 + 2) in Hp2 by lia.
      replace (Z.of_nat (Z.to_nat chunk * 128 + start * 4 + 3)) with (chunk * 128 + Z.of_nat start * 4 + 3) in Hp3 by lia.
      rewrite Ht0 in Hp0;inversion Hp0;subst ts0.
      rewrite Ht1 in Hp1;inversion Hp1;subst ts1.
      rewrite Ht2 in Hp2;inversion Hp2;subst ts2.
      rewrite Ht3 in Hp3;inversion Hp3;subst ts3.
      rewrite Nat.add_0_r;
      replace (S (S (S (Z.to_nat chunk * 128 + start * 4)))) with (Z.to_nat chunk * 128 + start * 4 + 3)%nat by lia;
      replace (S (S (Z.to_nat chunk * 128 + start * 4))) with (Z.to_nat chunk * 128 + start * 4 + 2)%nat by lia;
      replace (S (Z.to_nat chunk * 128 + start * 4)) with (Z.to_nat chunk * 128 + start * 4 + 1)%nat by lia;
      reflexivity. }
    rewrite Hts_eq in Eres0.
    assert (Hok1:awq_row_env_ok iw s e1 qw_b qz_b sc_v act_v wbase zbase sbase).
    { destruct Hok;constructor;try (apply Pres1;assumption);try (eapply awq_pres_view;[exact Pres1|assumption]);assumption. }
    assert (Hlanes1:forall i, (i < length rest)%nat ->
      let lf' := nth i rest (hd (nth 0 rest (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) rest) in
      awq_lane_ok s e1 chunk_op (S start + i) lf' /\ e1 (lf_carry_in lf') = Some (fp32_binding (accs (S start + i)%nat))).
    { intros i Hi;destruct (Hlanes (S i) ltac:(cbn [length];lia)) as [Hoki Eci];cbn [nth] in Hoki,Eci.
      replace (start + S i)%nat with (S start + i)%nat in Hoki,Eci by lia.
      assert (Hnth_eq:nth i rest (hd (nth 0 rest (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) rest) =
                      nth i rest (hd lf (lf :: rest))) by (apply nth_indep;exact Hi).
      rewrite Hnth_eq;split;[|apply Pres1;exact Eci].
      destruct Hoki;constructor;try (apply Pres1;assumption);try assumption;intros j Hj;apply Pres1;auto. }
    destruct (IH (S start) f1 iw cfg ctx s tile_k_const chunk_op e1 mem rem local final qw_b qz_b sc_v act_v wbase zbase sbase chunk accs per_word W
      ltac:(cbn [length] in Hlen;lia) Hc ltac:(cbn [length] in HW;lia) Hok1 (awq_pres_view env e1 _ _ Pres1 Eact)
      (Pres1 _ _ Etk) (Pres1 _ _ Ech) HW8 Hpw Hlanes1 P2)
      as [-> [Pres2 Hres_rest]].
    split;[reflexivity|split;[intros id w Hw;apply Pres2,Pres1;exact Hw|]].
    intros i Hi;destruct i as [|i'].
    + cbn [nth];rewrite Nat.add_0_r;apply Pres2;exact Eres0.
    + cbn [nth];replace (start + S i')%nat with (S start + i')%nat by lia.
      rewrite (nth_indep rest (hd lf (lf :: rest)) (hd (nth 0 rest (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) rest))
        by (cbn [length] in Hi;lia).
      apply Hres_rest;cbn [length] in Hi;lia.
Qed.

Lemma awq_nth_map : forall {A B} (f:A -> B) (l:list A) (da:A) (db:B) (i:nat),
  (i < length l)%nat -> nth i (map f l) db = f (nth i l da).
Proof.
  intros A B f l da db i Hi;rewrite (nth_indep (map f l) db (f da) ltac:(rewrite length_map;exact Hi));apply map_nth.
Qed.

Lemma awq_bind_runtime_values_nth : forall ids env vals next i,
  bind_runtime_values env ids vals = Returned next ->
  (i < length ids)%nat ->
  next (nth i ids 0%nat) = Some (nth i vals (ScalarBinding (Bits Index 0))).
Proof.
  induction ids as [|id ids IH];intros env [|v vals] next i H Hi;cbn in H,Hi;try discriminate;try lia.
  unfold bind_fresh in H;destruct (env id) eqn:Eid;cbn [bind_execution] in H;[discriminate|].
  destruct i as [|i'].
  - cbn [nth];eapply bind_runtime_values_preserves_existing;[exact H|cbn beta;rewrite Nat.eqb_refl;reflexivity].
  - cbn [nth];eapply IH;[exact H|lia].
Qed.

(** ** 3. Candidate 32-carry tile loop *)
Lemma awq_lookup_bindings_map_fp32 : forall env ids vals,
  length ids = length vals ->
  (forall i, (i < length ids)%nat -> env (nth i ids 0%nat) = Some (fp32_binding (nth i vals 0))) ->
  lookup_bindings env ids = Returned (map fp32_binding vals).
Proof.
  intros env;induction ids as [|id ids IH];intros [|v vals] Hlen Hnth;cbn in Hlen;try lia;[reflexivity|].
  cbn [lookup_bindings lookup_binding map].
  pose proof (Hnth 0%nat ltac:(cbn [length];lia)) as H0;cbn [nth] in H0;rewrite H0;cbn [bind_execution].
  rewrite (IH vals ltac:(lia) (fun i Hi => Hnth (S i) ltac:(cbn [length];lia)));reflexivity.
Qed.

Lemma awq_candidate_tile_run : forall fuel iw cfg ctx s c env mem
  qw_b qz_b sc_v act_v wbase zbase sbase (W full ch:nat) (accs:nat -> Z) (per_word:nat -> list (Z * Z)) out_vals out_mem,
  let blk := fun b => flat_map per_word (seq (b * 4) 4) in
  length (ac_lanes c) = 32%nat ->
  (ch <= full)%nat ->
  (full * 128 <= W)%nat ->
  awq_row_env_ok iw s env qw_b qz_b sc_v act_v wbase zbase sbase ->
  lookup_runtime_view env (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  env (ac_tile_k_const c) = Some (ScalarBinding (Bits Index 1024)) ->
  Z.of_nat W * 8 < scalar_modulus iw Index ->
  (forall w, (w < W)%nat ->
    awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (Z.of_nat w) = Some (per_word w)) ->
  (forall l, (l < 32)%nat ->
    let lf := nth l (ac_lanes c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)) in
    awq_lane_ok s env (ac_chunk_ind c) l lf) ->
  run_typed_for fuel iw (runtime_arguments_check iw (repeat fma_f32 32))
    (fun iv carried m =>
      bind_execution (bind_runtime_values env (ac_chunk_ind c :: map lf_carry_in (ac_lanes c)) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => eval_region_in_context fuel iw cfg ctx YieldExit (repeat fma_f32 32)
          (fma_region_of (flat_map (render_awq_lane_fold s (ac_tile_k_const c)) (ac_lanes c)) YieldExit (map lf_result (ac_lanes c)))
          local m))
    (Z.of_nat ch) (Z.of_nat full) 1 (map (fun l => fp32_binding (accs l)) (seq 0 32)) mem = Returned (out_vals, out_mem) ->
  out_mem = mem /\
  out_vals = map (fun l => fp32_binding (fma_chain (accs l) (flat_map (fun t => blk (t * 32 + l)%nat) (seq ch (full - ch))))) (seq 0 32).
Proof.
  intros fuel iw cfg ctx s c env mem qw_b qz_b sc_v act_v wbase zbase sbase W full.
  assert (Hgen:forall rem_fuel ch accs per_word out_vals out_mem,
    let blk := fun b => flat_map per_word (seq (b * 4) 4) in
    length (ac_lanes c) = 32%nat ->
    (ch <= full)%nat -> (full * 128 <= W)%nat ->
    awq_row_env_ok iw s env qw_b qz_b sc_v act_v wbase zbase sbase ->
    lookup_runtime_view env (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
    env (ac_tile_k_const c) = Some (ScalarBinding (Bits Index 1024)) ->
    Z.of_nat W * 8 < scalar_modulus iw Index ->
    (forall w, (w < W)%nat ->
      awq_eval_word_terms iw cfg ctx mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
        (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (Z.of_nat w) = Some (per_word w)) ->
    (forall l, (l < 32)%nat ->
      let lf := nth l (ac_lanes c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)) in
      awq_lane_ok s env (ac_chunk_ind c) l lf) ->
    run_typed_for rem_fuel iw (runtime_arguments_check iw (repeat fma_f32 32))
      (fun iv carried m =>
        bind_execution (bind_runtime_values env (ac_chunk_ind c :: map lf_carry_in (ac_lanes c)) (ScalarBinding (make_bits iw Index iv) :: carried))
          (fun local => eval_region_in_context fuel iw cfg ctx YieldExit (repeat fma_f32 32)
            (fma_region_of (flat_map (render_awq_lane_fold s (ac_tile_k_const c)) (ac_lanes c)) YieldExit (map lf_result (ac_lanes c)))
            local m))
      (Z.of_nat ch) (Z.of_nat full) 1 (map (fun l => fp32_binding (accs l)) (seq 0 32)) mem = Returned (out_vals, out_mem) ->
    out_mem = mem /\
    out_vals = map (fun l => fp32_binding (fma_chain (accs l) (flat_map (fun t => blk (t * 32 + l)%nat) (seq ch (full - ch))))) (seq 0 32)).
  { induction rem_fuel as [|rf IH];intros ch accs per_word out_vals out_mem blk
      Hlen Hle HW Hok Eact Etk HW8 Hpw Hlanes Run.
    - cbn [run_typed_for] in Run.
      destruct (Z.of_nat ch <? Z.of_nat full) eqn:Lt;[discriminate|apply Z.ltb_ge in Lt].
      assert (ch = full) by lia;subst ch;rewrite Nat.sub_diag;inversion Run;subst;split;[reflexivity|reflexivity].
    - cbn [run_typed_for] in Run.
      destruct (Z.of_nat ch <? Z.of_nat full) eqn:Lt.
      + apply Z.ltb_lt in Lt.
        destruct (signed_index_rangeb iw (Z.of_nat ch + 1));[|discriminate].
        unfold check_typed_region_result in Run.
        destruct (bind_runtime_values env (ac_chunk_ind c :: map lf_carry_in (ac_lanes c))
          (ScalarBinding (make_bits iw Index (Z.of_nat ch)) :: map (fun l => fp32_binding (accs l)) (seq 0 32)))
          as [be| | | |] eqn:Bbe;cbn [bind_execution] in Run;try discriminate.
        destruct (eval_region_in_context fuel iw cfg ctx YieldExit (repeat fma_f32 32) _ be mem)
          as [[v_step m_step]| | | |] eqn:Ebody;cbn [bind_execution] in Run;try discriminate.
        destruct (runtime_arguments_check iw (repeat fma_f32 32) v_step);cbn [bind_execution] in Run;[|discriminate].
        assert (Hbe_pres:existing_bindings_preserved env be) by (intros id v Hv;eapply bind_runtime_values_preserves_existing;[exact Bbe|exact Hv]).
        assert (Ech_be:be (ac_chunk_ind c) = Some (ScalarBinding (Bits Index (Z.of_nat ch)))).
        { pose proof (awq_bind_runtime_values_nth _ env _ be 0%nat Bbe ltac:(cbn;lia)) as H0;cbn [nth] in H0.
          rewrite awq_make_bits_id in H0 by lia;exact H0. }
        assert (Ecarries:forall l, (l < 32)%nat ->
          be (lf_carry_in (nth l (ac_lanes c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)))) =
            Some (fp32_binding (accs l))).
        { intros l Hl.
          pose proof (awq_bind_runtime_values_nth _ env _ be (S l) Bbe ltac:(cbn;rewrite length_map;lia)) as Hsl.
          cbn [nth] in Hsl.
          rewrite (awq_nth_map _ _ (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) in Hsl by lia.
          rewrite (awq_nth_map _ _ 0%nat) in Hsl by (rewrite length_seq;lia).
          rewrite seq_nth in Hsl by lia;rewrite Nat.add_0_l in Hsl;exact Hsl. }
        unfold fma_region_of in Ebody;rewrite region_prefix_execution in Ebody.
        destruct (eval_instruction_prefix fuel iw cfg ctx _ be mem) as [[rem' [fin_env fin_mem]]| | | |] eqn:Hrun;
          cbn [bind_execution] in Ebody;try discriminate.
        destruct rem' as [|rem''];
          [cbn [eval_region_in_context] in Ebody;destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in Ebody;discriminate|].
        cbn [eval_region_in_context] in Ebody.
        destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in Ebody;try discriminate.
        unfold check_runtime_region_result,check_typed_region_result in Ebody;cbn [exit_eqb] in Ebody.
        destruct (lookup_bindings fin_env (map lf_result (ac_lanes c))) as [res_vs| | | |] eqn:Hres;
          cbn [bind_execution] in Ebody;try discriminate.
        destruct (runtime_arguments_check iw (repeat fma_f32 32) res_vs);[|discriminate];inversion Ebody;subst v_step fin_mem.
        assert (Hok_be:awq_row_env_ok iw s be qw_b qz_b sc_v act_v wbase zbase sbase).
        { destruct Hok;constructor;try (apply Hbe_pres;assumption);try (eapply awq_pres_view;[exact Hbe_pres|assumption]);assumption. }
        assert (Hlanes_be:forall i, (i < length (ac_lanes c))%nat ->
          let lf := nth i (ac_lanes c) (hd (nth 0 (ac_lanes c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) (ac_lanes c)) in
          awq_lane_ok s be (ac_chunk_ind c) (0 + i) lf /\ be (lf_carry_in lf) = Some (fp32_binding (accs (0 + i)%nat))).
        { intros i Hi;rewrite Nat.add_0_l;rewrite (nth_indep _ _ (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) by exact Hi.
          split;[|apply Ecarries;lia].
          destruct (Hlanes i ltac:(lia));constructor;try (apply Hbe_pres;assumption);try assumption;intros j Hj;apply Hbe_pres;auto. }
        destruct (awq_lanes_prefix_exec (ac_lanes c) 0%nat fuel iw cfg ctx s (ac_tile_k_const c) (ac_chunk_ind c) be mem (S rem'') fin_env m_step
          qw_b qz_b sc_v act_v wbase zbase sbase (Z.of_nat ch) accs per_word W
          ltac:(lia) ltac:(lia) ltac:(rewrite Nat2Z.id;lia) Hok_be (awq_pres_view env be _ _ Hbe_pres Eact)
          (Hbe_pres _ _ Etk) Ech_be HW8 Hpw Hlanes_be Hrun)
          as [-> [_ Hfin_lanes]].
        set (accs':=fun l => fma_chain (accs l) (blk (ch * 32 + l)%nat)).
        assert (Hres_eq:res_vs = map (fun l => fp32_binding (accs' l)) (seq 0 32)).
        { assert (Hlb:lookup_bindings fin_env (map lf_result (ac_lanes c)) = Returned (map fp32_binding (map accs' (seq 0 32)))).
          { apply awq_lookup_bindings_map_fp32;[rewrite !length_map,length_seq;lia|].
            intros i Hi;rewrite length_map in Hi.
            rewrite (awq_nth_map _ _ (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) by exact Hi.
            rewrite (awq_nth_map _ _ 0%nat) by (rewrite length_seq;lia);rewrite seq_nth by lia.
            pose proof (Hfin_lanes i Hi) as Hfl;cbn [Nat.add] in Hfl.
            rewrite (nth_indep _ _ (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) in Hfl by exact Hi.
            rewrite Nat2Z.id in Hfl;unfold accs',blk;rewrite !Nat.add_0_l;replace ((ch * 32 + i) * 4)%nat with (ch * 128 + i * 4)%nat by lia;exact Hfl. }
          rewrite Hres in Hlb;inversion Hlb;rewrite <-map_map;reflexivity. }
        subst res_vs;replace (Z.of_nat ch + 1) with (Z.of_nat (S ch)) in Run by lia.
        destruct (IH (S ch) accs' per_word out_vals out_mem Hlen ltac:(lia) HW Hok Eact Etk HW8 Hpw Hlanes Run)
          as [-> ->].
        split;[reflexivity|apply map_ext_in;intros l Hl].
        replace (full - ch)%nat with (S (full - S ch))%nat by lia;cbn [seq flat_map].
        unfold accs',fma_chain;rewrite fold_left_app;reflexivity.
      + apply Z.ltb_ge in Lt;assert (ch = full) by lia;subst ch;rewrite Nat.sub_diag;inversion Run;subst;split;[reflexivity|reflexivity]. }
  intros;eapply Hgen;eauto.
Qed.

(** ** 4. Helper: extract [wbase, zbase, sbase] in range from a successful serial word-0 execution *)
Lemma awq_load_idx_not_poison : forall iw cfg ctx mem vb v res,
  eval_runtime_memref_load iw cfg ctx mem vb [v] = Returned res ->
  exists x, v = Bits Index x.
Proof.
  intros iw cfg ctx mem vb v res H.
  assert (Hres:exists d off, resolve_memref_access iw d [v] = Returned off).
  { destruct vb as [|d| |fmt d].
    - unfold eval_runtime_memref_load,traced_runtime_memref_load in H;cbn in H;discriminate.
    - rewrite runtime_integer_load_compatibility in H.
      destruct (eval_memref_load iw cfg ctx mem d [v]) as [sv| | | |] eqn:Hm;cbn [bind_execution] in H;try discriminate.
      unfold eval_memref_load in Hm.
      destruct (admit_descriptor iw cfg mem d) as [[]| | | |];cbn [bind_execution] in Hm;try discriminate.
      destruct (resolve_memref_access iw d [v]) as [off| | | |] eqn:Hr;cbn [bind_execution] in Hm;try discriminate.
      exists d,off;exact Hr.
    - unfold eval_runtime_memref_load,traced_runtime_memref_load in H;cbn in H;discriminate.
    - destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ H) as [? [_ [_ Hm]]].
      unfold eval_memref_load in Hm.
      destruct (admit_descriptor iw cfg mem d) as [[]| | | |];cbn [bind_execution] in Hm;try discriminate.
      destruct (resolve_memref_access iw d [v]) as [off| | | |] eqn:Hr;cbn [bind_execution] in Hm;try discriminate.
      exists d,off;exact Hr. }
  destruct Hres as [d [off Hr]].
  unfold resolve_memref_access in Hr.
  destruct (decode_indices iw [v]) as [idxs|] eqn:Hd;[|discriminate].
  destruct v as [[|] x|];cbn [decode_indices] in Hd;try discriminate.
  exists x;reflexivity.
Qed.

Lemma awq_add_then_load_lhs : forall iw cfg ctx e a b props r_idx r_ld view mem f1 f2 e1 e2 m1 m2,
  eval_instruction_in_context iw cfg ctx f1 (eval_region_in_context f1 iw cfg ctx)
    (ScalarInstruction r_idx (awq_idx_bin Add props) [a; b]) e mem = Returned (e1, m1) ->
  eval_instruction_in_context iw cfg ctx f2 (eval_region_in_context f2 iw cfg ctx)
    (LoadInstruction r_ld view [r_idx]) e1 m1 = Returned (e2, m2) ->
  exists x, e a = Some (ScalarBinding (Bits Index x)) /\ 0 <= x < scalar_modulus iw Index.
Proof.
  intros iw cfg ctx e a b props r_idx r_ld view mem f1 f2 e1 e2 m1 m2 S1 S2.
  destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S1) as [-> [vs [v [L1 [Ev1 [F1 ->]]]]]].
  destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ S2) as [-> [vb [ivs [val [_ [Li [Ld _]]]]]]].
  cbn [lookup_scalars] in Li;rewrite Nat.eqb_refl in Li;cbn [bind_execution] in Li;inversion Li;subst ivs.
  destruct (awq_load_idx_not_poison _ _ _ _ _ _ _ Ld) as [rx ->].
  cbn [lookup_scalars] in L1;destruct (e a) as [[va| | |]|] eqn:Ea;cbn [bind_execution] in L1;try discriminate.
  destruct (e b) as [[vb'| | |]|] eqn:Eb;cbn [bind_execution] in L1;try discriminate.
  inversion L1;subst vs.
  unfold eval_scalar in Ev1;destruct (validate_scalar_operation iw _);[|discriminate].
  destruct (scalar_arguments_check iw _ _) eqn:Chk;[|discriminate].
  destruct va as [[w|] x|t];cbn in Chk;try discriminate.
  - apply andb_true_iff in Chk as [Hx _];apply andb_true_iff in Hx as [Hx0 Hx1];
      apply Z.leb_le in Hx0;apply Z.ltb_lt in Hx1.
    exists x;split;[reflexivity|exact (conj Hx0 Hx1)].
  - destruct t;cbn in Chk;try discriminate;destruct vb';cbn in Ev1;discriminate.
Qed.

Definition awq_serial_header_defs (s:awq_source_shape) : list nat :=
  let ef := awq_s_eight s in
  [ef_k ef; awq_s_group s; awq_s_zero_chunk s; awq_s_zero_index s; awq_s_zero_word s;
   awq_s_zero_lane s; awq_s_zero_shift_idx s; awq_s_zero_shift s; awq_s_zp_shifted s;
   awq_s_zp s; awq_s_zp32 s; ef_neg_zp ef; awq_s_scale_index s; awq_s_scale16 s;
   ef_scale ef; awq_s_weight_index s; ef_packed ef].

Lemma awq_extract_bases_from_word0 : forall fuel iw cfg ctx s env mem rem local final,
  (forall id, In id [awq_weight_base s; awq_zero_base s; awq_scale_base s] -> ~ In id (awq_serial_header_defs s)) ->
  eval_instruction_prefix fuel iw cfg ctx (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) env mem = Returned (rem, (local, final)) ->
  exists wbase zbase sbase,
    env (awq_weight_base s) = Some (ScalarBinding (Bits Index wbase)) /\ 0 <= wbase < scalar_modulus iw Index /\
    env (awq_zero_base s) = Some (ScalarBinding (Bits Index zbase)) /\ 0 <= zbase < scalar_modulus iw Index /\
    env (awq_scale_base s) = Some (ScalarBinding (Bits Index sbase)) /\ 0 <= sbase < scalar_modulus iw Index.
Proof.
  intros fuel iw cfg ctx s env mem rem local final Hnh Run.
  unfold render_awq_serial_word_body in Run;rewrite awq_region_spine_of in Run;cbn [fst] in Run.
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Run) as [fh [eh [mh [P_hdr _]]]].
  assert (Hstep_unchanged:forall f r insn e m e' m' id,
    eval_instruction_in_context iw cfg ctx f (eval_region_in_context f iw cfg ctx) insn e m = Returned (e', m') ->
    match insn with
    | ScalarInstruction r' _ _ | LoadInstruction r' _ _ | FloatingInstruction r' _ _ => r' = r
    | _ => False end ->
    id <> r ->
    e' id = e id).
  { intros f r insn e m e' m' id Step Hr Hne.
    destruct insn;try contradiction;subst result.
    - destruct (awq_scalar_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Step) as [_ [? [? [_ [_ [_ ->]]]]]];
        destruct (Nat.eqb id r) eqn:E;[apply Nat.eqb_eq in E;contradiction|reflexivity].
    - destruct (awq_load_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Step) as [_ [? [? [? [_ [_ [_ [_ ->]]]]]]]];
        destruct (Nat.eqb id r) eqn:E;[apply Nat.eqb_eq in E;contradiction|reflexivity].
    - destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Step) as [_ [? [? [_ [_ [_ ->]]]]]];
        destruct (Nat.eqb id r) eqn:E;[apply Nat.eqb_eq in E;contradiction|reflexivity]. }
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ P_hdr) as [f1 [e1 [m1 [-> [_ [S1 R1]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [-> [_ [S2 R2]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R2) as [f3 [e3 [m3 [-> [_ [S3 R3]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R3) as [f4 [e4 [m4 [-> [_ [S4 R4]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R4) as [f5 [e5 [m5 [-> [_ [S5 R5]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R5) as [f6 [e6 [m6 [-> [_ [S6 R6]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R6) as [f7 [e7 [m7 [-> [_ [S7 R7]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R7) as [f8 [e8 [m8 [-> [_ [S8 R8]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R8) as [f9 [e9 [m9 [-> [_ [S9 R9]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R9) as [f10 [e10 [m10 [-> [_ [S10 R10]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R10) as [f11 [e11 [m11 [-> [_ [S11 R11]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R11) as [f12 [e12 [m12 [-> [_ [S12 R12]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R12) as [f13 [e13 [m13 [-> [_ [S13 R13]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R13) as [f14 [e14 [m14 [-> [_ [S14 R14]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R14) as [f15 [e15 [m15 [-> [_ [S15 R15]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R15) as [f16 [e16 [m16 [-> [_ [S16 R16]]]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ R16) as [f17 [e17 [m17 [-> [_ [S17 R17]]]]]].
  destruct (awq_add_then_load_lhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S4 S5) as [zb [Ezb Hzb_rng]].
  destruct (awq_add_then_load_lhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S13 S14) as [sb [Esb Hsb_rng]].
  destruct (awq_add_then_load_lhs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S16 S17) as [wb [Ewb Hwb_rng]].
  assert (Hnot:forall id r, In id [awq_weight_base s; awq_zero_base s; awq_scale_base s] -> In r (awq_serial_header_defs s) -> id <> r).
  { intros id r Hi Hr ->;exact (Hnh r Hi Hr). }
  assert (H3:forall id, In id [awq_weight_base s; awq_zero_base s; awq_scale_base s] -> e3 id = env id).
  { intros id Hi.
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S3 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S2 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S1 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    reflexivity. }
  assert (H12:forall id, In id [awq_weight_base s; awq_zero_base s; awq_scale_base s] -> e12 id = env id).
  { intros id Hi.
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S12 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S11 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S10 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S9 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S8 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S7 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S6 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S5 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S4 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    apply H3;exact Hi. }
  assert (H15:forall id, In id [awq_weight_base s; awq_zero_base s; awq_scale_base s] -> e15 id = env id).
  { intros id Hi.
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S15 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S14 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    rewrite (Hstep_unchanged _ _ _ _ _ _ _ _ S13 eq_refl);[|apply (Hnot _ _ Hi);unfold awq_serial_header_defs;cbn;tauto].
    apply H12;exact Hi. }
  rewrite (H3 (awq_zero_base s) ltac:(cbn;tauto)) in Ezb.
  rewrite (H12 (awq_scale_base s) ltac:(cbn;tauto)) in Esb.
  rewrite (H15 (awq_weight_base s) ltac:(cbn;tauto)) in Ewb.
  exists wb,zb,sb;auto 7.
Qed.

(** ** 5. Row, outer, and kernel memory relations & simulation theorems *)
Definition awq_observation_limit (obs:fma_slot_observation) : Z :=
  let terms := map fma_term_word (observed_terms obs) in
  if terms_finiteb terms then reassociated_fma_fp16_output_budget (length terms) (term_units_norm terms) else 0.

Definition awq_row_memory_relation (excluded:nat) (order:byte_order) (initial:byte_memory)
  (observations:list fma_slot_observation) (original candidate:byte_memory) : Prop :=
  memories_agree_except excluded original initial /\
  memories_agree_except excluded candidate initial /\
  Forall (fun obs => fp16_output_slot excluded (observed_slot obs)) observations /\
  numerical_memory_observation order (map observed_slot observations)
    (latest_budget awq_observation_limit observations) original candidate.

Lemma awq_row_relation_initial : forall excluded order initial,
  awq_row_memory_relation excluded order initial [] initial initial.
Proof.
  intros excluded order initial;split;[intros ? ?;reflexivity|];split;[intros ? ?;reflexivity|];split;[constructor|].
  split;[apply memory_headers_equiv_refl|];split;[|intros slot []].
  intros id address _;destruct (initial id);[reflexivity|exact I].
Qed.

(** Static parameters & root/row invariants needed by [awq_row_step] and [awq_kernel_step] *)
Record awq_sim_params (iw:index_width) (s:awq_source_shape) (c:awq_candidate_shape)
  (base excluded:nat) (views:list nat) (tree:join_tree) (W:nat) (Bs Bx:Z) : Prop := {
  asp_iw: 2^32 <= scalar_modulus iw Index;
  asp_W_pos: (W > 0)%nat;
  asp_W_mod16: (W mod 16 = 0)%nat;
  asp_W_bound: Z.of_nat (8 * W) <= 65536;
  asp_Bs_rng: -24 <= Bs <= 16;
  asp_Bx_rng: -24 <= Bx <= 16;
  asp_norm_cap: Z.of_nat (8 * W) * 2^(Bs + Bx + 4 + 48) <= 32768 * 2^48;
  asp_lanes32: length (ac_lanes c) = 32%nat;
  asp_tails_len: length (ac_tails c) = ((W mod 128) / 4)%nat;
  asp_partials32: length (ac_partials c) = 32%nat;
  asp_tree: describe_join_tree (awq_final_lane_ids c) (awq_fold_result s) (ac_tree c) = Some tree;
  asp_final_nodup: NoDup (awq_final_lane_ids c);
  asp_rebind_word: exists ch, awq_insns_rebind_ok [awq_fold_carry s] (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) = Some ch;
  asp_post_avoids: forallb (awq_insn_avoids [awq_fold_result s; awq_trunc_result s]) (awq_row_post_after_trunc s) = true;
  asp_ldq: length (ef_dequant (awq_s_eight s)) = 8%nat;
  asp_lx: length (ef_x (awq_s_eight s)) = 8%nat;
  asp_acc_in: ef_acc_in (awq_s_eight s) = awq_fold_carry s;
  asp_qw_in: In (awq_qweight s) views;
  asp_qz_in: In (awq_qzeros s) views;
  asp_sc_in: In (awq_scales s) views;
  asp_act_in: In (ef_activation (awq_s_eight s)) views;
  asp_setup_transport: forallb (transport_instructionb views) (awq_row_setup s) = true;
  asp_post_transport: forallb (transport_instructionb views) (awq_row_post_after_trunc s) = true;
  asp_outer_setup_transport: forallb (transport_instructionb views) (awq_outer_setup s) = true;
  asp_setup_scoped: scoped_prefix (fun id => (id < base)%nat) (fun id => id) (awq_row_setup s) (awq_row_setup s);
  asp_post_lt: forallb (awq_insn_lt base) (awq_row_post_after_trunc s) = true;
  asp_outer_setup_scoped: scoped_prefix (fun id => (id < base)%nat) (fun id => id) (awq_outer_setup s) (awq_outer_setup s);
  asp_row_ind_lt: (loop_induction (awq_row s) < base)%nat;
  asp_outer_ind_lt: (loop_induction (awq_outer s) < base)%nat;
  asp_row_bounds_lt: (loop_lower (awq_row s) < base)%nat /\ (loop_upper (awq_row s) < base)%nat /\ (loop_step (awq_row s) < base)%nat;
  asp_outer_bounds_lt: (loop_lower (awq_outer s) < base)%nat /\ (loop_upper (awq_outer s) < base)%nat /\ (loop_step (awq_outer s) < base)%nat;
  asp_fold_res_lt: (awq_fold_result s < base)%nat;
  asp_trunc_res_lt: (awq_trunc_result s < base)%nat;
  asp_store_view_lt: (awq_store_view s < base)%nat;
  asp_store_idxs_lt: Forall (fun id => (id < base)%nat) (awq_store_indices s);
  asp_store_view_not_avoid: awq_store_view s <> awq_fold_result s /\ awq_store_view s <> awq_trunc_result s;
  asp_store_idxs_not_avoid: Forall (fun id => id <> awq_fold_result s /\ id <> awq_trunc_result s) (awq_store_indices s);
  asp_bases_lt: (awq_weight_base s < base)%nat /\ (awq_zero_base s < base)%nat /\ (awq_scale_base s < base)%nat;
  asp_bases_not_word_ind: awq_weight_base s <> awq_word_ind s /\ awq_zero_base s <> awq_word_ind s /\ awq_scale_base s <> awq_word_ind s;
  asp_bases_not_carry: awq_weight_base s <> awq_fold_carry s /\ awq_zero_base s <> awq_fold_carry s /\ awq_scale_base s <> awq_fold_carry s;
  asp_bases_not_header: forall id, In id [awq_weight_base s; awq_zero_base s; awq_scale_base s] -> ~ In id (awq_serial_header_defs s)
}.

Record awq_serial_constants (iw:index_width) (s:awq_source_shape) (W:nat) (env:runtime_environment) : Prop := {
  asc_zero: env (awq_zero_const s) = Some (ScalarBinding (Bits Index 0));
  asc_one: env (awq_one_const s) = Some (ScalarBinding (Bits Index 1));
  asc_four: env (awq_four_const s) = Some (ScalarBinding (Bits Index 4));
  asc_eight: env (awq_eight_const s) = Some (ScalarBinding (Bits Index 8));
  asc_sixteen: env (awq_sixteen_const s) = Some (ScalarBinding (Bits Index 16));
  asc_W: env (awq_weight_width s) = Some (ScalarBinding (Bits Index (Z.of_nat W)));
  asc_init: env (awq_initial s) = Some (fp32_binding 0);
  asc_neg_one: env (awq_neg_one s) = Some (fp32_binding awq_neg_one_word);
  asc_mask: env (ef_mask (awq_s_eight s)) = Some (ScalarBinding (Bits (Integer W32) 15));
  asc_shifts: forall j, (j < 8)%nat -> env (nth j (ef_shifts (awq_s_eight s)) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)))
}.

Lemma awq_serial_constants_preserve : forall iw s W e1 e2,
  existing_bindings_preserved e1 e2 ->
  awq_serial_constants iw s W e1 ->
  awq_serial_constants iw s W e2.
Proof.
  intros iw s W e1 e2 Pres H;destruct H;constructor;try (apply Pres;assumption).
  intros j Hj;apply Pres;auto.
Qed.

Record awq_root_constants (iw:index_width) (s:awq_source_shape) (c:awq_candidate_shape) (W:nat) (env:runtime_environment) : Prop := {
  arc_zero: env (awq_zero_const s) = Some (ScalarBinding (Bits Index 0));
  arc_one: env (awq_one_const s) = Some (ScalarBinding (Bits Index 1));
  arc_four: env (awq_four_const s) = Some (ScalarBinding (Bits Index 4));
  arc_eight: env (awq_eight_const s) = Some (ScalarBinding (Bits Index 8));
  arc_sixteen: env (awq_sixteen_const s) = Some (ScalarBinding (Bits Index 16));
  arc_W: env (awq_weight_width s) = Some (ScalarBinding (Bits Index (Z.of_nat W)));
  arc_init: env (awq_initial s) = Some (fp32_binding 0);
  arc_neg_one: env (awq_neg_one s) = Some (fp32_binding awq_neg_one_word);
  arc_mask: env (ef_mask (awq_s_eight s)) = Some (ScalarBinding (Bits (Integer W32) 15));
  arc_shifts: forall j, (j < 8)%nat -> env (nth j (ef_shifts (awq_s_eight s)) 0%nat) = Some (ScalarBinding (Bits (Integer W32) (4 * Z.of_nat j)));
  arc_tile_k: env (ac_tile_k_const c) = Some (ScalarBinding (Bits Index 1024));
  arc_full_tiles: env (ac_full_tiles_const c) = Some (ScalarBinding (Bits Index (Z.of_nat (W / 128))));
  arc_lanes: forall l, (l < 32)%nat ->
    awq_lane_ok s env (ac_chunk_ind c) l (nth l (ac_lanes c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)));
  arc_tails: forall l, (l < length (ac_tails c))%nat ->
    let lf := nth l (ac_tails c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)) in
    awq_lane_ok s env (ac_full_tiles_const c) l lf /\ lf_carry_in lf = nth l (ac_partials c) 0%nat
}.

Lemma awq_root_constants_preserve : forall iw s c W e1 e2,
  existing_bindings_preserved e1 e2 ->
  awq_root_constants iw s c W e1 ->
  awq_root_constants iw s c W e2.
Proof.
  intros iw s c W e1 e2 Pres H;destruct H;constructor;try (apply Pres;assumption).
  - intros j Hj;apply Pres;auto.
  - intros l Hl;destruct (arc_lanes0 l Hl);constructor;try (apply Pres;assumption);try assumption;intros j Hj;apply Pres;auto.
  - intros l Hl;destruct (arc_tails0 l Hl) as [Hok Hc];split;[|exact Hc].
    destruct Hok;constructor;try (apply Pres;assumption);try assumption;intros j Hj;apply Pres;auto.
Qed.

Lemma awq_norm_le_cap : forall W Bs Bx,
  -24 <= Bs <= 16 -> -24 <= Bx <= 16 ->
  Z.of_nat (8 * W) * 2^(Bs + Bx + 4 + 48) <= 32768 * 2^48 ->
  Z.of_nat (8 * W) * 2^(Bs + Bx + 4 + 298) <= 2^313.
Proof.
  intros W Bs Bx HBs HBx Hcap.
  replace (Bs + Bx + 4 + 298) with ((Bs + Bx + 4 + 48) + 250) by lia.
  rewrite Z.pow_add_r by lia.
  assert (Hp:0 <= 2^250) by (apply Z.pow_nonneg;lia).
  assert (Hmul:Z.of_nat (8 * W) * 2^(Bs + Bx + 4 + 48) * 2^250 <= 32768 * 2^48 * 2^250)
    by (apply Z.mul_le_mono_nonneg_r;assumption).
  replace (32768 * 2^48 * 2^250) with (2^313) in Hmul by reflexivity.
  lia.
Qed.

Lemma awq_truncf_zero : forall hw iw,
  eval_floating_in hw iw awq_truncf [fma_zero_binding] = Returned (FloatingBinding (FloatBits Binary16 (fp16_trunc_word 0))).
Proof.
  intros hw iw;unfold awq_truncf,fma_zero_binding,fp32_binding,fp16_trunc_word.
  cbn [eval_floating_in];unfold eval_floating;
    cbn [floating_operation_check floating_operation_operands runtime_arguments_check runtime_binding_check
         floating_value_format floating_format_eqb floating_value_validb eval_floating_payload floating_operation_result].
  assert (H0:floating_compute_format_sat Binary32 Binary16 NearestEven false 0 = Some 0) by (vm_compute;reflexivity).
  assert (H1:floating_compute_format Binary32 Binary16 NearestEven 0 = Some 0) by (vm_compute;reflexivity).
  rewrite H0,H1;vm_compute;reflexivity.
Qed.

Lemma awq_prefix_remaining_le : forall insns fuel iw cfg ctx env mem rem local final,
  eval_instruction_prefix fuel iw cfg ctx insns env mem = Returned (rem, (local, final)) ->
  (rem <= fuel)%nat.
Proof.
  induction insns as [|insn rest IH];intros fuel iw cfg ctx env mem rem local final Run;
    cbn [eval_instruction_prefix] in Run;[inversion Run;lia|].
  destruct (check_execution_context iw ctx) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
  destruct fuel as [|fuel];[discriminate|].
  destruct (eval_instruction_in_context iw cfg ctx fuel (eval_region_in_context fuel iw cfg ctx) insn env mem)
    as [[next state]| | | |];cbn [bind_execution] in Run;try discriminate.
  apply IH in Run;lia.
Qed.

(** ** Row step: serial [render_awq_row_body] vs candidate [render_awq_row_body] *)
Theorem awq_row_step : forall iw cfg ctx s c base excluded views tree W Bs Bx
  outer_orig outer_cand row orig_fuel cand_fuel ofuel initial observations
  orig_mem cand_mem orig_start cand_start orig_final cand_final
  qw_b qz_b sc_v act_v out_v,
  awq_sim_params iw s c base excluded views tree W Bs Bx ->
  check_execution_context iw ctx = Returned tt ->
  (orig_fuel <= ofuel)%nat ->
  (forall id, (id < base)%nat -> outer_cand id = outer_orig id) ->
  bind_runtime_values outer_orig [loop_induction (awq_row s)] [ScalarBinding (make_bits iw Index row)] = Returned orig_start ->
  bind_runtime_values outer_cand [loop_induction (awq_row s)] [ScalarBinding (make_bits iw Index row)] = Returned cand_start ->
  awq_root_constants iw s c W cand_start ->
  awq_serial_constants iw s W orig_start ->
  views_avoid excluded views orig_start ->
  views_avoid excluded views cand_start ->
  lookup_runtime_view orig_start (awq_qweight s) = Returned qw_b ->
  lookup_runtime_view orig_start (awq_qzeros s) = Returned qz_b ->
  lookup_runtime_view orig_start (awq_scales s) = Returned (FloatingMemrefBinding Binary16 sc_v) ->
  lookup_runtime_view orig_start (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  lookup_runtime_view cand_start (awq_qweight s) = Returned qw_b ->
  lookup_runtime_view cand_start (awq_qzeros s) = Returned qz_b ->
  lookup_runtime_view cand_start (awq_scales s) = Returned (FloatingMemrefBinding Binary16 sc_v) ->
  lookup_runtime_view cand_start (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  orig_start (awq_store_view s) = Some (FloatingMemrefBinding Binary16 out_v) ->
  view_allocation out_v = excluded ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) initial sc_v idx = Some raw -> half_value_premise_wordb Bs raw = true) ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) initial act_v idx = Some raw -> half_value_premise_wordb Bx raw = true) ->
  awq_row_memory_relation excluded (config_byte_order cfg) initial observations orig_mem cand_mem ->
  eval_region_in_context orig_fuel iw cfg ctx YieldExit [] (render_awq_row_body s [render_awq_serial_fold s]) orig_start orig_mem = Returned ([], orig_final) ->
  eval_region_in_context cand_fuel iw cfg ctx YieldExit []
    (render_awq_row_body s (render_awq_candidate_tile s c :: flat_map (render_awq_lane_fold s (ac_tile_k_const c)) (ac_tails c) ++ ac_tree c))
    cand_start cand_mem = Returned ([], cand_final) ->
  exists obs,
    awq_observe_row iw cfg ctx ofuel s outer_orig initial row = Returned [obs] /\
    awq_row_memory_relation excluded (config_byte_order cfg) initial (observations ++ [obs]) orig_final cand_final.
Proof.
  intros iw cfg ctx s c base excluded views tree W Bs Bx
    outer_orig outer_cand row orig_fuel cand_fuel ofuel initial observations
    orig_mem cand_mem orig_start cand_start orig_final cand_final
    qw_b qz_b sc_v act_v out_v
    Hsp Hctx Hof Hagree Borig Bcand Rcand Rorig Av_o Av_c Eqw_o Eqz_o Esc_o Eact_o Eqw_c Eqz_c Esc_c Eact_c Eout_o Hout_alloc
    Hprem_sc Hprem_act Hrel Run_o Run_c.
  destruct Hrel as [Hmo_init [Hmc_init [Hslots Hnum]]].
  assert (Hmo_mc:memories_agree_except excluded orig_mem cand_mem).
  { intros id Hid;rewrite (Hmo_init id Hid),(Hmc_init id Hid);reflexivity. }
  assert (Hstart_agree:forall id, (id < base)%nat -> cand_start id = orig_start id).
  { intros id Hid.
    unfold bind_runtime_values,bind_fresh in Borig,Bcand.
    destruct (outer_orig (loop_induction (awq_row s))) eqn:Eo;cbn [bind_execution] in Borig;[discriminate|].
    destruct (outer_cand (loop_induction (awq_row s))) eqn:Ec;cbn [bind_execution] in Bcand;[discriminate|].
    inversion Borig;inversion Bcand;subst.
    destruct (Nat.eqb id (loop_induction (awq_row s)));[reflexivity|apply Hagree;exact Hid]. }
  (* Views avoid excluded *)
  assert (Aqw:forall v, binding_view qw_b = Some v -> view_allocation v <> excluded).
  { destruct (Av_o _ (asp_qw_in _ _ _ _ _ _ _ _ _ _ Hsp)) as [b [Eb Hab]].
    unfold lookup_runtime_view in Eqw_o;rewrite Eb in Eqw_o;destruct b;try discriminate;inversion Eqw_o;subst;exact Hab. }
  assert (Aqz:forall v, binding_view qz_b = Some v -> view_allocation v <> excluded).
  { destruct (Av_o _ (asp_qz_in _ _ _ _ _ _ _ _ _ _ Hsp)) as [b [Eb Hab]].
    unfold lookup_runtime_view in Eqz_o;rewrite Eb in Eqz_o;destruct b;try discriminate;inversion Eqz_o;subst;exact Hab. }
  assert (Asc:view_allocation sc_v <> excluded).
  { destruct (Av_o _ (asp_sc_in _ _ _ _ _ _ _ _ _ _ Hsp)) as [b [Eb Hab]].
    unfold lookup_runtime_view in Esc_o;rewrite Eb in Esc_o;destruct b;try discriminate;inversion Esc_o;subst;apply Hab;reflexivity. }
  assert (Aact:view_allocation act_v <> excluded).
  { destruct (Av_o _ (asp_act_in _ _ _ _ _ _ _ _ _ _ Hsp)) as [b [Eb Hab]].
    unfold lookup_runtime_view in Eact_o;rewrite Eb in Eact_o;destruct b;try discriminate;inversion Eact_o;subst;apply Hab;reflexivity. }
  (* Unpack original and candidate row bodies *)
  unfold render_awq_row_body,fma_region_of in Run_o,Run_c.
  rewrite region_prefix_execution in Run_o,Run_c.
  destruct (eval_instruction_prefix orig_fuel iw cfg ctx _ orig_start orig_mem) as [[rem_o [e_o_fin m_o_fin]]| | | |] eqn:Po;
    cbn [bind_execution] in Run_o;try discriminate.
  destruct rem_o as [|rem_o'];[cbn [eval_region_in_context] in Run_o;rewrite Hctx in Run_o;discriminate|].
  cbn [eval_region_in_context] in Run_o;rewrite Hctx in Run_o;cbn [bind_execution exit_eqb] in Run_o.
  unfold check_runtime_region_result,check_typed_region_result in Run_o;cbn in Run_o;inversion Run_o;subst m_o_fin.
  destruct (eval_instruction_prefix cand_fuel iw cfg ctx _ cand_start cand_mem) as [[rem_c [e_c_fin m_c_fin]]| | | |] eqn:Pc;
    cbn [bind_execution] in Run_c;try discriminate.
  destruct rem_c as [|rem_c'];[cbn [eval_region_in_context] in Run_c;rewrite Hctx in Run_c;discriminate|].
  cbn [eval_region_in_context] in Run_c;rewrite Hctx in Run_c;cbn [bind_execution exit_eqb] in Run_c.
  unfold check_runtime_region_result,check_typed_region_result in Run_c;cbn in Run_c;inversion Run_c;subst m_c_fin.
  (* 1. row_setup *)
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Po) as [fo1 [eo1 [mo1 [Po_setup Po_rest]]]].
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Pc) as [fc1 [ec1 [mc1 [Pc_setup Pc_rest]]]].
  destruct (transport_prefix _ _ _ _ _ excluded views orig_start orig_mem initial _ _ _
    (asp_setup_transport _ _ _ _ _ _ _ _ _ _ Hsp) Hmo_init Av_o Po_setup) as [-> Po_setup_init].
  destruct (transport_prefix _ _ _ _ _ excluded views cand_start cand_mem initial _ _ _
    (asp_setup_transport _ _ _ _ _ _ _ _ _ _ Hsp) Hmc_init Av_c Pc_setup) as [-> Pc_setup_init].
  assert (Hagree1:forall id, (id < base)%nat -> ec1 id = eo1 id).
  { destruct (scoped_prefix_execution _ _ orig_fuel (fun id => (id < base)%nat) (fun id => id) iw cfg ctx orig_start cand_start initial _ _ _
      Hctx (fun _ _ _ _ H => H) (fun id Hid => eq_sym (Hstart_agree id Hid)) (asp_setup_scoped _ _ _ _ _ _ _ _ _ _ Hsp) Po_setup_init)
      as [ec1' [Pc_setup' Hsc1]].
    pose proof (prefix_complete_more_fuel _ orig_fuel (Nat.max orig_fuel cand_fuel) iw cfg ctx cand_start initial _ _ _ (Nat.le_max_l _ _) Pc_setup') as Hm1.
    pose proof (prefix_complete_more_fuel _ cand_fuel (Nat.max orig_fuel cand_fuel) iw cfg ctx cand_start initial _ _ _ (Nat.le_max_r _ _) Pc_setup_init) as Hm2.
    rewrite Hm1 in Hm2;inversion Hm2;subst ec1'.
    intros id Hid;symmetry;exact (Hsc1 id Hid). }
  assert (Po1_pres:existing_bindings_preserved orig_start eo1) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Po_setup|exact H]).
  assert (Pc1_pres:existing_bindings_preserved cand_start ec1) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Pc_setup|exact H]).
  assert (Hfo1_le:(fo1 <= ofuel)%nat) by (pose proof (awq_prefix_remaining_le _ _ _ _ _ _ _ _ _ _ Po_setup);lia).
  (* 2. Split fold vs post *)
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Po_rest) as [fo2 [eo2 [mo2 [Po_fold Po_post]]]].
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Pc_rest) as [fc2 [ec2 [mc2 [Pc_fold Pc_post]]]].
  (* Unpack original serial fold *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Po_fold) as [fo_f [eo2' [mo2' [-> [_ [So_fold Ro_fold]]]]]].
  cbn [eval_instruction_prefix] in Ro_fold;injection Ro_fold as -> -> ->.
  unfold render_awq_serial_fold,eval_instruction_in_context in So_fold;rewrite Hctx in So_fold;cbn [bind_execution] in So_fold.
  pose proof (awq_serial_constants_preserve _ _ _ _ _ Po1_pres Rorig) as Rorig1.
  pose proof (awq_root_constants_preserve _ _ _ _ _ _ Pc1_pres Rcand) as Rcand1.
  unfold lookup_scalar in So_fold.
  rewrite (asc_zero _ _ _ _ Rorig1),(asc_W _ _ _ _ Rorig1),(asc_one _ _ _ _ Rorig1) in So_fold;cbn [bind_execution] in So_fold.
  cbn [lookup_bindings lookup_binding] in So_fold;rewrite (asc_init _ _ _ _ Rorig1) in So_fold;cbn [bind_execution length Nat.eqb andb] in So_fold.
  unfold bind_instruction_results,eval_runtime_for,eval_typed_for in So_fold.
  destruct (scalar_arguments_check iw [Index; Index; Index] [Bits Index 0; Bits Index (Z.of_nat W); Bits Index 1] &&
            runtime_arguments_check iw [fma_f32] [fp32_binding 0]);[|cbn [bind_execution] in So_fold;discriminate].
  assert (HW_small:0 <= Z.of_nat W < 2^31) by (pose proof (asp_W_bound _ _ _ _ _ _ _ _ _ _ Hsp);lia).
  rewrite (awq_signed_bits_id iw 0 (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia)),
          (awq_signed_bits_id iw (Z.of_nat W) (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) HW_small),
          (awq_signed_bits_id iw 1 (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia)) in So_fold.
  change (0 <? 1) with true in So_fold.
  destruct (run_typed_for fo2 iw (runtime_arguments_check iw [fma_f32]) _ 0 (Z.of_nat W) 1 [fp32_binding 0] orig_mem)
    as [[vo_fold mo_fold]| | | |] eqn:Hloop_o;cbn [bind_execution] in So_fold;try discriminate.
  (* Extract wbase, zbase, sbase from word 0 (since W > 0) *)
  assert (Hbases:exists wbase zbase sbase,
    eo1 (awq_weight_base s) = Some (ScalarBinding (Bits Index wbase)) /\ 0 <= wbase < scalar_modulus iw Index /\
    eo1 (awq_zero_base s) = Some (ScalarBinding (Bits Index zbase)) /\ 0 <= zbase < scalar_modulus iw Index /\
    eo1 (awq_scale_base s) = Some (ScalarBinding (Bits Index sbase)) /\ 0 <= sbase < scalar_modulus iw Index).
  { destruct fo2 as [|fo2'];[cbn [run_typed_for] in Hloop_o;destruct (0 <? Z.of_nat W) eqn:Lt;[discriminate|apply Z.ltb_ge in Lt;pose proof (asp_W_pos _ _ _ _ _ _ _ _ _ _ Hsp);lia]|].
    cbn [run_typed_for] in Hloop_o;destruct (0 <? Z.of_nat W) eqn:Lt;[|apply Z.ltb_ge in Lt;pose proof (asp_W_pos _ _ _ _ _ _ _ _ _ _ Hsp);lia].
    destruct (signed_index_rangeb iw (0 + 1));[|discriminate].
    unfold check_typed_region_result in Hloop_o.
    destruct (bind_runtime_values eo1 [awq_word_ind s; awq_fold_carry s] [ScalarBinding (make_bits iw Index 0); fp32_binding 0])
      as [be0| | | |] eqn:B0;cbn [bind_execution] in Hloop_o;try discriminate.
    destruct (eval_region_in_context (S fo2') iw cfg ctx YieldExit [fma_f32] (render_awq_serial_word_body s) be0 orig_mem)
      as [[v0 m0]| | | |] eqn:E0;cbn [bind_execution] in Hloop_o;try discriminate.
    unfold render_awq_serial_word_body,fma_region_of in E0;rewrite region_prefix_execution in E0.
    destruct (eval_instruction_prefix (S fo2') iw cfg ctx _ be0 orig_mem) as [[rem0 [fe0 fm0]]| | | |] eqn:R0;
      cbn [bind_execution] in E0;try discriminate.
    assert (R0':eval_instruction_prefix (S fo2') iw cfg ctx (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) be0 orig_mem = Returned (rem0, (fe0, fm0))).
    { unfold render_awq_serial_word_body;rewrite awq_region_spine_of;cbn [fst];exact R0. }
    destruct (awq_extract_bases_from_word0 _ _ _ _ _ _ _ _ _ _ (asp_bases_not_header _ _ _ _ _ _ _ _ _ _ Hsp) R0')
      as [wb [zb [sb [Ewb [Hwb_r [Ezb [Hzb_r [Esb Hsb_r]]]]]]]].
    destruct (asp_bases_not_word_ind _ _ _ _ _ _ _ _ _ _ Hsp) as [Hwnw [Hznw Hsnw]].
    destruct (asp_bases_not_carry _ _ _ _ _ _ _ _ _ _ Hsp) as [Hwnc [Hznc Hsnc]].
    rewrite (bind_runtime_values_frame _ _ _ _ (awq_weight_base s) B0 ltac:(cbn;intros [H|[H|[]]];congruence)) in Ewb.
    rewrite (bind_runtime_values_frame _ _ _ _ (awq_zero_base s) B0 ltac:(cbn;intros [H|[H|[]]];congruence)) in Ezb.
    rewrite (bind_runtime_values_frame _ _ _ _ (awq_scale_base s) B0 ltac:(cbn;intros [H|[H|[]]];congruence)) in Esb.
    exists wb,zb,sb;auto 7. }
  destruct Hbases as [wbase [zbase [sbase [Ewb_o [Hwb_r [Ezb_o [Hzb_r [Esb_o Hsb_r]]]]]]]].
  (* Build awq_row_env_ok for eo1 and ec1 *)
  destruct (asp_bases_lt _ _ _ _ _ _ _ _ _ _ Hsp) as [Hwlt [Hzlt Hslt]].
  assert (Hok_o:awq_row_env_ok iw s eo1 qw_b qz_b sc_v act_v wbase zbase sbase).
  { constructor;try (eapply asc_zero;exact Rorig1);try (eapply asc_one;exact Rorig1);
    try (eapply asc_four;exact Rorig1);try (eapply asc_eight;exact Rorig1);
    try (eapply asc_sixteen;exact Rorig1);try (eapply asc_neg_one;exact Rorig1);
    try (eapply awq_pres_view;[exact Po1_pres|assumption]);try assumption.
    exact (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp). }
  assert (Hok_c:awq_row_env_ok iw s ec1 qw_b qz_b sc_v act_v wbase zbase sbase).
  { constructor;try (eapply arc_zero;exact Rcand1);try (eapply arc_one;exact Rcand1);
    try (eapply arc_four;exact Rcand1);try (eapply arc_eight;exact Rcand1);
    try (eapply arc_sixteen;exact Rcand1);try (eapply arc_neg_one;exact Rcand1);
    try (eapply awq_pres_view;[exact Pc1_pres|assumption]);
    try (rewrite (Hagree1 _ Hwlt);exact Ewb_o);
    try (rewrite (Hagree1 _ Hzlt);exact Ezb_o);
    try (rewrite (Hagree1 _ Hslt);exact Esb_o);try assumption.
    exact (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp). }
  (* Execute serial fold loop *)
  destruct (asp_rebind_word _ _ _ _ _ _ _ _ _ _ Hsp) as [ch_reb Hreb_ok].
  assert (HW8_lt:Z.of_nat W * 8 < scalar_modulus iw Index)
    by (pose proof (asp_W_bound _ _ _ _ _ _ _ _ _ _ Hsp);pose proof (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp);lia).
  destruct (awq_serial_loop_run fo2 ofuel iw cfg ctx s eo1 orig_mem qw_b qz_b sc_v act_v wbase zbase sbase W 0%nat 0 vo_fold mo_fold ch_reb
    ltac:(lia) Hreb_ok Hok_o (asp_ldq _ _ _ _ _ _ _ _ _ _ Hsp) (asp_lx _ _ _ _ _ _ _ _ _ _ Hsp)
    (asc_mask _ _ _ _ Rorig1) (asc_shifts _ _ _ _ Rorig1)
    (awq_pres_view _ _ _ _ Po1_pres Eact_o) (asp_acc_in _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia) HW8_lt Hloop_o)
    as [-> [per_word [Hpw_o [-> Hobs_o]]]].
  rewrite Nat.sub_0_r in *.
  set (all_terms:=flat_map per_word (seq 0 W)) in *.
  (* Bind awq_fold_result in serial *)
  unfold bind_runtime_values,bind_fresh in So_fold.
  destruct (eo1 (awq_fold_result s)) eqn:Ffr_o;cbn [bind_execution] in So_fold;[discriminate|].
  inversion So_fold;subst eo2 mo2.
  (* Transport per_word to initial and cand_mem *)
  assert (Hpw_init:forall w, (w < W)%nat ->
    awq_eval_word_terms iw cfg ctx initial qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (Z.of_nat w) = Some (per_word w)).
  { intros w Hw;rewrite <-(awq_eval_word_terms_transport iw cfg ctx excluded orig_mem initial qw_b qz_b sc_v act_v wbase zbase sbase (Z.of_nat w)
      Hmo_init Aqw Aqz Asc Aact);apply Hpw_o;lia. }
  assert (Hpw_c:forall w, (w < W)%nat ->
    awq_eval_word_terms iw cfg ctx cand_mem qw_b qz_b (FloatingMemrefBinding Binary16 sc_v)
      (FloatingMemrefBinding Binary16 act_v) wbase zbase sbase (Z.of_nat w) = Some (per_word w)).
  { intros w Hw;rewrite (awq_eval_word_terms_transport iw cfg ctx excluded cand_mem initial qw_b qz_b sc_v act_v wbase zbase sbase (Z.of_nat w)
      Hmc_init Aqw Aqz Asc Aact);apply Hpw_init;exact Hw. }
  (* 3. Execute candidate fold: tile loop :: tails ++ tree *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Pc_fold) as [fc_t [ec_t [mc_t [-> [_ [Sc_tile Rc_after_tile]]]]]].
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Rc_after_tile) as [fc_tr [ec_tr [mc_tr [Pc_tails Pc_tree]]]].
  (* 3a. Candidate 32-carry tile loop *)
  unfold render_awq_candidate_tile,eval_instruction_in_context in Sc_tile;rewrite Hctx in Sc_tile;cbn [bind_execution] in Sc_tile.
  unfold lookup_scalar in Sc_tile.
  rewrite (arc_zero _ _ _ _ _ Rcand1),(arc_full_tiles _ _ _ _ _ Rcand1),(arc_one _ _ _ _ _ Rcand1) in Sc_tile;cbn [bind_execution] in Sc_tile.
  rewrite (asp_lanes32 _ _ _ _ _ _ _ _ _ _ Hsp) in Sc_tile.
  assert (Hlb_init:lookup_bindings ec1 (repeat (awq_initial s) 32) = Returned (map (fun _ => fp32_binding 0) (seq 0 32))).
  { assert (Hlb:lookup_bindings ec1 (repeat (awq_initial s) 32) = Returned (map fp32_binding (repeat 0 32))).
    { apply awq_lookup_bindings_map_fp32;[rewrite !repeat_length;reflexivity|].
      intros i Hi;rewrite repeat_length in Hi;
        rewrite (nth_indep (repeat (awq_initial s) 32) 0%nat (awq_initial s) ltac:(rewrite repeat_length;exact Hi)),!nth_repeat;
        exact (arc_init _ _ _ _ _ Rcand1). }
    rewrite Hlb;f_equal;vm_compute;reflexivity. }
  rewrite Hlb_init in Sc_tile;cbn [bind_execution] in Sc_tile.
  rewrite length_map,(asp_lanes32 _ _ _ _ _ _ _ _ _ _ Hsp),(asp_partials32 _ _ _ _ _ _ _ _ _ _ Hsp) in Sc_tile;
    cbn [length Nat.eqb andb] in Sc_tile.
  unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Sc_tile.
  destruct (scalar_arguments_check iw [Index; Index; Index] [Bits Index 0; Bits Index (Z.of_nat (W / 128)); Bits Index 1] &&
            runtime_arguments_check iw (repeat fma_f32 32) (map (fun _ => fp32_binding 0) (seq 0 32)));
    [|cbn [bind_execution] in Sc_tile;discriminate].
  assert (Hfull_small:0 <= Z.of_nat (W / 128) < 2^31) by (pose proof (Nat.Div0.div_le_upper_bound W 128 W ltac:(lia));lia).
  rewrite (awq_signed_bits_id iw 0 (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia)),
          (awq_signed_bits_id iw (Z.of_nat (W / 128)) (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) Hfull_small),
          (awq_signed_bits_id iw 1 (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia)) in Sc_tile.
  change (0 <? 1) with true in Sc_tile.
  destruct (run_typed_for fc_t iw (runtime_arguments_check iw (repeat fma_f32 32)) _ 0 (Z.of_nat (W / 128)) 1
    (map (fun _ => fp32_binding 0) (seq 0 32)) cand_mem) as [[vc_tile mc_tile]| | | |] eqn:Hloop_c;
    cbn [bind_execution] in Sc_tile;try discriminate.
  assert (Hfull_le:(W / 128 * 128 <= W)%nat) by (pose proof (Nat.div_mod W 128 ltac:(lia));lia).
  destruct (awq_candidate_tile_run fc_t iw cfg ctx s c ec1 cand_mem qw_b qz_b sc_v act_v wbase zbase sbase W (W / 128)%nat 0%nat (fun _ => 0) per_word vc_tile mc_tile
    (asp_lanes32 _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia) Hfull_le Hok_c (awq_pres_view _ _ _ _ Pc1_pres Eact_c)
    (arc_tile_k _ _ _ _ _ Rcand1) HW8_lt Hpw_c (arc_lanes _ _ _ _ _ Rcand1) Hloop_c)
    as [-> ->].
  rewrite Nat.sub_0_r in *.
  set (blk:=fun b => flat_map per_word (seq (b * 4) 4)) in *.
  set (tile_acc:=fun l => fma_chain 0 (flat_map (fun t => blk (t * 32 + l)%nat) (seq 0 (W / 128)))) in *.
  destruct (bind_runtime_values ec1 (ac_partials c) _)
    as [ec_t'| | | |] eqn:Bpart;cbn [bind_execution] in Sc_tile;try discriminate.
  injection Sc_tile as <- <-.
  assert (Pt_pres:existing_bindings_preserved ec1 ec_t') by (intros ? ? H;eapply bind_runtime_values_preserves_existing;[exact Bpart|exact H]).
  assert (Epart:forall l, (l < 32)%nat -> ec_t' (nth l (ac_partials c) 0%nat) = Some (fp32_binding (tile_acc l))).
  { intros l Hl;pose proof (awq_bind_runtime_values_nth _ ec1 _ ec_t' l Bpart ltac:(rewrite (asp_partials32 _ _ _ _ _ _ _ _ _ _ Hsp);exact Hl)) as Hn.
    rewrite (awq_nth_map _ _ 0%nat) in Hn by (rewrite length_seq;exact Hl);rewrite seq_nth in Hn by exact Hl;rewrite Nat.add_0_l in Hn;exact Hn. }
  (* 3b. Candidate static tail lanes *)
  assert (Htail_lt:((W mod 128) / 4 < 32)%nat).
  { pose proof (Nat.mod_upper_bound W 128 ltac:(lia));apply Nat.Div0.div_lt_upper_bound;lia. }
  assert (HW_decomp:W = ((W / 128 * 32 + (W mod 128) / 4) * 4)%nat).
  { pose proof (Nat.div_mod W 128 ltac:(lia)) as Hdm.
    pose proof (Nat.div_mod W 16 ltac:(lia)) as Hdm16.
    pose proof (asp_W_mod16 _ _ _ _ _ _ _ _ _ _ Hsp) as Hm16.
    assert (Hm4:((W mod 128) mod 4 = 0)%nat).
    { replace (W mod 128)%nat with ((4 * (W / 16) - 32 * (W / 128)) * 4)%nat by lia.
      apply Nat.Div0.mod_mul. }
    pose proof (Nat.div_mod (W mod 128) 4 ltac:(lia));lia. }
  assert (Hok_t:awq_row_env_ok iw s ec_t' qw_b qz_b sc_v act_v wbase zbase sbase).
  { destruct Hok_c;constructor;try (apply Pt_pres;assumption);try (eapply awq_pres_view;[exact Pt_pres|assumption]);assumption. }
  pose proof (awq_root_constants_preserve _ _ _ _ _ _ Pt_pres Rcand1) as Rcand_t.
  assert (Htails_ok:forall i, (i < length (ac_tails c))%nat ->
    let lf := nth i (ac_tails c) (hd (nth 0 (ac_tails c) (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) (ac_tails c)) in
    awq_lane_ok s ec_t' (ac_full_tiles_const c) (0 + i) lf /\ ec_t' (lf_carry_in lf) = Some (fp32_binding (tile_acc (0 + i)%nat))).
  { intros i Hi;rewrite Nat.add_0_l;rewrite (nth_indep _ _ (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) by exact Hi.
    destruct (arc_tails _ _ _ _ _ Rcand_t i Hi) as [Hoki Hci];split;[exact Hoki|].
    rewrite Hci;apply Epart;rewrite (asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp) in Hi;lia. }
  destruct (awq_lanes_prefix_exec (ac_tails c) 0%nat fc_t iw cfg ctx s (ac_tile_k_const c) (ac_full_tiles_const c) ec_t' cand_mem fc_tr ec_tr mc_tr
    qw_b qz_b sc_v act_v wbase zbase sbase (Z.of_nat (W / 128)) tile_acc per_word W
    ltac:(rewrite (asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);lia) ltac:(lia)
    ltac:(rewrite Nat2Z.id,(asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);lia)
    Hok_t (awq_pres_view _ _ _ _ Pt_pres (awq_pres_view _ _ _ _ Pc1_pres Eact_c))
    (arc_tile_k _ _ _ _ _ Rcand_t) (arc_full_tiles _ _ _ _ _ Rcand_t) HW8_lt Hpw_c Htails_ok Pc_tails)
    as [-> [Ptr_pres Htail_res]].
  (* 3c. Show every final lane id l < 32 equals fma_chain 0 (lane_terms awq_lane_assign l all_terms) *)
  assert (Hblk_len:forall b, (b < W / 128 * 32 + (W mod 128) / 4)%nat -> length (blk b) = 32%nat).
  { intros b Hb;unfold blk;cbn [seq flat_map];rewrite app_nil_r,!length_app.
    assert (Hpw8:forall w, (w < W)%nat -> length (per_word w) = 8%nat).
    { intros w Hw;pose proof (Hpw_c w Hw) as Hw';unfold awq_eval_word_terms in Hw'.
      destruct (awq_eval_zp_scale _ _ _ _ _ _ _ _ _);[|discriminate].
      destruct p;destruct (eval_runtime_memref_load _ _ _ _ qw_b _) as [v| | | |];try discriminate.
      destruct v as [ [ [ [| | | |] | ] pk | ] | | | ];try discriminate;eapply awq_eval_word_eight_length;exact Hw'. }
    rewrite (Hpw8 (b * 4)%nat ltac:(lia)),(Hpw8 (S (b * 4))%nat ltac:(lia)),
            (Hpw8 (S (S (b * 4)))%nat ltac:(lia)),(Hpw8 (S (S (S (b * 4))))%nat ltac:(lia));reflexivity. }
  set (blk':=fun b => if (b <? W / 128 * 32 + (W mod 128) / 4)%nat then blk b else repeat (0, 0) 32).
  assert (Hblk'_len:forall b, length (blk' b) = 32%nat).
  { intros b;unfold blk';destruct (Nat.ltb_spec b (W / 128 * 32 + (W mod 128) / 4));[apply Hblk_len;lia|apply repeat_length]. }
  assert (Hall_blk':all_terms = flat_map blk' (seq 0 (W / 128 * 32 + (W mod 128) / 4))).
  { unfold all_terms;rewrite HW_decomp at 1;rewrite <-awq_flat_map_seq_mul4.
    apply awq_flat_map_ext_in;intros b Hb;apply in_seq in Hb;unfold blk';
      destruct (Nat.ltb_spec b (W / 128 * 32 + (W mod 128) / 4));[reflexivity|lia]. }
  assert (Hfinal_lanes:forall l, (l < length (awq_final_lane_ids c))%nat ->
    ec_tr (nth l (awq_final_lane_ids c) 0%nat) = Some (fp32_binding (fma_chain 0 (lane_terms awq_lane_assign l all_terms)))).
  { intros l Hl.
    assert (Hflen:length (awq_final_lane_ids c) = 32%nat).
    { unfold awq_final_lane_ids;rewrite length_app,length_map,length_skipn,(asp_partials32 _ _ _ _ _ _ _ _ _ _ Hsp),
        (asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);lia. }
    assert (Hl32:(l < 32)%nat) by lia.
    rewrite Hall_blk',awq_lane_terms_tiled_tail by (try exact Hblk'_len;lia).
    assert (Htile_ext:flat_map (fun t => blk' (t * 32 + l)%nat) (seq 0 (W / 128)) =
                      flat_map (fun t => blk (t * 32 + l)%nat) (seq 0 (W / 128))).
    { apply awq_flat_map_ext_in;intros t Ht;apply in_seq in Ht;unfold blk';
        destruct (Nat.ltb_spec (t * 32 + l) (W / 128 * 32 + (W mod 128) / 4));[reflexivity|lia]. }
    rewrite Htile_ext.
    unfold awq_final_lane_ids.
    destruct (Nat.ltb_spec l ((W mod 128) / 4)) as [Hlt|Hge].
    - rewrite app_nth1 by (rewrite length_map,(asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);exact Hlt).
      rewrite (awq_nth_map _ _ (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s)))
        by (rewrite (asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);exact Hlt).
      pose proof (Htail_res l ltac:(rewrite (asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);exact Hlt)) as Htr.
      cbn [Nat.add] in Htr;rewrite Nat2Z.id in Htr.
      rewrite (nth_indep _ _ (Build_awq_lane_fold 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (awq_s_eight s))) in Htr
        by (rewrite (asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);exact Hlt).
      rewrite Htr;f_equal;f_equal;unfold tile_acc,fma_chain;rewrite fold_left_app;f_equal.
      unfold blk';destruct (Nat.ltb_spec (W / 128 * 32 + l) (W / 128 * 32 + (W mod 128) / 4));[|lia];unfold blk;
        replace ((W / 128 * 32 + l) * 4)%nat with (W / 128 * 128 + l * 4)%nat by lia;reflexivity.
    - rewrite app_nth2 by (rewrite length_map,(asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);exact Hge).
      rewrite length_map,nth_skipn;replace (length (ac_tails c) + (l - length (ac_tails c)))%nat with l
        by (rewrite (asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);lia).
      rewrite app_nil_r;apply Ptr_pres,Epart;exact Hl32. }
  (* 3d. Candidate join tree *)
  destruct (join_tree_execution (awq_final_lane_ids c) (awq_fold_result s) (ac_tree c) tree
    (fun l => fp32_binding (fma_chain 0 (lane_terms awq_lane_assign l all_terms))) fc_tr iw cfg ctx ec_tr cand_mem fc2 ec2 mc2
    (asp_tree _ _ _ _ _ _ _ _ _ _ Hsp) (asp_final_nodup _ _ _ _ _ _ _ _ _ _ Hsp) Hfinal_lanes Pc_tree)
    as [[-> Efold_c] Ptree_pres].
  rewrite join_bind_words in Efold_c by (intros l _;eexists;reflexivity).
  assert (Efold_c':ec2 (awq_fold_result s) = Some (fp32_binding (reassociated_candidate awq_lane_assign tree all_terms))).
  { unfold reassociated_candidate;rewrite Efold_c;f_equal;f_equal;apply join_eval_ext;intros l _;reflexivity. }
  (* 4. Numerical accuracy theorem: reassociated_fma_fp16_chains_budget *)
  assert (Hterms_bdd:Forall (fun t => term_finiteb t = true /\ Z.abs (term_product t) <= 2^(Bs + Bx + 4 + 298)) all_terms).
  { unfold all_terms;apply Forall_flat_map;rewrite Forall_forall;intros w Hw;apply in_seq in Hw.
    eapply awq_word_terms_bounded;[exact (asp_Bs_rng _ _ _ _ _ _ _ _ _ _ Hsp)|exact (asp_Bx_rng _ _ _ _ _ _ _ _ _ _ Hsp)|
      exact Hprem_sc|exact Hprem_act|apply Hpw_init;lia]. }
  assert (Hall_len:length all_terms = (8 * W)%nat).
  { rewrite Hall_blk';assert (L:forall n, length (flat_map blk' (seq 0 n)) = (n * 32)%nat).
    { induction n as [|n IHn];[reflexivity|rewrite seq_S,flat_map_app;cbn [flat_map];rewrite app_nil_r,length_app,IHn,Hblk'_len;lia]. }
    rewrite L;lia. }
  destruct (awq_terms_norm_bound all_terms (2^(Bs + Bx + 4 + 298)) ltac:(apply Z.pow_nonneg;lia) Hterms_bdd) as [Hall_fin Hall_norm].
  rewrite Hall_len in Hall_norm.
  assert (Hnorm_le:term_units_norm all_terms <= 2^313).
  { eapply Z.le_trans;[exact Hall_norm|apply awq_norm_le_cap;
      [exact (asp_Bs_rng _ _ _ _ _ _ _ _ _ _ Hsp)|exact (asp_Bx_rng _ _ _ _ _ _ _ _ _ _ Hsp)|exact (asp_norm_cap _ _ _ _ _ _ _ _ _ _ Hsp)]]. }
  assert (Hleaves:Permutation (join_leaves tree) (seq 0 32)).
  { pose proof (describe_join_tree_leaves _ _ _ _ (asp_tree _ _ _ _ _ _ _ _ _ _ Hsp)) as Hp.
    replace (length (awq_final_lane_ids c)) with 32%nat in Hp
      by (unfold awq_final_lane_ids;rewrite length_app,length_map,length_skipn,(asp_partials32 _ _ _ _ _ _ _ _ _ _ Hsp),(asp_tails_len _ _ _ _ _ _ _ _ _ _ Hsp);lia).
    exact Hp. }
  assert (Hassign_rng:forall k, (awq_lane_assign k < 32)%nat) by (intros k;unfold awq_lane_assign;apply Nat.mod_upper_bound;lia).
  pose proof (reassociated_fma_fp16_chains_budget all_terms awq_lane_assign 32%nat tree
    Hall_fin ltac:(rewrite Hall_len;pose proof (asp_W_pos _ _ _ _ _ _ _ _ _ _ Hsp);pose proof (asp_W_bound _ _ _ _ _ _ _ _ _ _ Hsp);lia)
    Hnorm_le Hleaves (fun k _ => Hassign_rng k)) as Hbudget.
  (* 5. Post-fold: truncf + awq_row_post_after_trunc + store *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Po_post) as [fo3 [eo3 [mo3 [-> [_ [So_tr Ro_after_tr]]]]]].
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Ro_after_tr) as [fo4 [eo4 [mo4 [Po_after Po_st]]]].
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Pc_post) as [fc3 [ec3 [mc3 [-> [_ [Sc_tr Rc_after_tr]]]]]].
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Rc_after_tr) as [fc4 [ec4 [mc4 [Pc_after Pc_st]]]].
  (* 5a. truncf in serial and candidate *)
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ So_tr) as [-> [vso_tr [vo_tr [Lo_tr [Evo_tr [Fo_tr ->]]]]]].
  cbn [lookup_bindings lookup_binding] in Lo_tr;rewrite Nat.eqb_refl in Lo_tr;cbn [bind_execution] in Lo_tr;inversion Lo_tr;subst vso_tr.
  assert (Hvalid_o:floating_raw_valid Binary32 (fma_chain 0 all_terms)).
  { unfold awq_truncf in Evo_tr;cbn [eval_floating_in] in Evo_tr;unfold eval_floating in Evo_tr.
    destruct (floating_operation_check _ && runtime_arguments_check iw _ _) eqn:B;[|discriminate].
    cbn in B;rewrite andb_true_r in B;apply floating_raw_validb_spec;exact B. }
  apply awq_eval_truncf in Evo_tr;[|exact Hvalid_o];subst vo_tr.
  destruct (awq_float_step_inv _ _ _ _ _ _ _ _ _ _ _ _ Sc_tr) as [-> [vsc_tr [vc_tr [Lc_tr [Evc_tr [Fc_tr ->]]]]]].
  cbn [lookup_bindings lookup_binding] in Lc_tr;rewrite Efold_c' in Lc_tr;cbn [bind_execution] in Lc_tr;inversion Lc_tr;subst vsc_tr.
  assert (Hvalid_c:floating_raw_valid Binary32 (reassociated_candidate awq_lane_assign tree all_terms)).
  { unfold awq_truncf in Evc_tr;cbn [eval_floating_in] in Evc_tr;unfold eval_floating in Evc_tr.
    destruct (floating_operation_check _ && runtime_arguments_check iw _ _) eqn:B;[|discriminate].
    cbn in B;rewrite andb_true_r in B;apply floating_raw_validb_spec;exact B. }
  apply awq_eval_truncf in Evc_tr;[|exact Hvalid_c];subst vc_tr.
  set (eo3':=fun id => if Nat.eqb id (awq_trunc_result s) then Some (FloatingBinding (FloatBits Binary16 (fp16_trunc_word (fma_chain 0 all_terms))))
                       else if Nat.eqb id (awq_fold_result s) then Some (fp32_binding (fma_chain 0 all_terms)) else eo1 id) in *.
  set (ec3':=fun id => if Nat.eqb id (awq_trunc_result s) then Some (FloatingBinding (FloatBits Binary16 (fp16_trunc_word (reassociated_candidate awq_lane_assign tree all_terms))))
                       else ec2 id) in *.
  (* 5b. awq_row_post_after_trunc in serial, candidate, and observer *)
  assert (Po3_pres:existing_bindings_preserved eo1 eo3').
  { intros id v Hv;unfold eo3'.
    destruct (Nat.eqb id (awq_trunc_result s)) eqn:Et;[apply Nat.eqb_eq in Et;subst;
      destruct (Nat.eqb (awq_trunc_result s) (awq_fold_result s)) in Fo_tr;[discriminate|congruence]|].
    destruct (Nat.eqb id (awq_fold_result s)) eqn:Ef;[apply Nat.eqb_eq in Ef;subst;congruence|exact Hv]. }
  assert (Pc3_pres:existing_bindings_preserved ec1 ec3').
  { intros id v Hv;unfold ec3'.
    assert (Hec2:ec2 id = Some v).
    { rewrite Ptree_pres;[exact (Ptr_pres _ _ (Pt_pres _ _ Hv))|rewrite (Ptr_pres _ _ (Pt_pres _ _ Hv));discriminate]. }
    destruct (Nat.eqb id (awq_trunc_result s)) eqn:Et;[apply Nat.eqb_eq in Et;subst;congruence|exact Hec2]. }
  destruct (transport_prefix _ _ _ _ _ excluded views eo3' orig_mem initial _ _ _
    (asp_post_transport _ _ _ _ _ _ _ _ _ _ Hsp) Hmo_init (views_avoid_extend _ _ _ _ (fun id v H => Po3_pres _ _ (Po1_pres _ _ H)) Av_o) Po_after)
    as [-> Po_after_init].
  destruct (transport_prefix _ _ _ _ _ excluded views ec3' cand_mem initial _ _ _
    (asp_post_transport _ _ _ _ _ _ _ _ _ _ Hsp) Hmc_init (views_avoid_extend _ _ _ _ (fun id v H => Pc3_pres _ _ (Pc1_pres _ _ H)) Av_c) Pc_after)
    as [-> Pc_after_init].
  assert (Hpost_agree:forall id v, (id < base)%nat -> ~ In id [awq_fold_result s; awq_trunc_result s] -> eo4 id = Some v -> ec4 id = Some v).
  { eapply awq_prefix_avoid_scoped_both;[exact (asp_post_avoids _ _ _ _ _ _ _ _ _ _ Hsp)|exact (asp_post_lt _ _ _ _ _ _ _ _ _ _ Hsp)|
      |exact Po_after_init|exact Pc_after_init].
    intros id v Hid Hna Heo3;unfold eo3' in Heo3.
    destruct (Nat.eqb id (awq_trunc_result s)) eqn:Et;[apply Nat.eqb_eq in Et;exfalso;apply Hna;cbn;auto|].
    destruct (Nat.eqb id (awq_fold_result s)) eqn:Ef;[apply Nat.eqb_eq in Ef;exfalso;apply Hna;cbn;auto|].
    apply Pc3_pres;rewrite (Hagree1 id Hid);exact Heo3. }
  (* 5c. StoreInstruction in serial and candidate *)
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Po_st) as [fo5 [eo5 [mo5 [-> [_ [So_st Ro_st]]]]]].
  cbn [eval_instruction_prefix] in Ro_st;injection Ro_st as -> -> ->.
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Pc_st) as [fc5 [ec5 [mc5 [-> [_ [Sc_st Rc_st]]]]]].
  cbn [eval_instruction_prefix] in Rc_st;injection Rc_st as -> -> ->.
  unfold eval_instruction_in_context in So_st,Sc_st;rewrite Hctx in So_st,Sc_st;cbn [bind_execution] in So_st,Sc_st.
  assert (Po4_pres:existing_bindings_preserved eo3' eo4) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Po_after|exact H]).
  assert (Pc4_pres:existing_bindings_preserved ec3' ec4) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Pc_after|exact H]).
  assert (Eout_o4:eo4 (awq_store_view s) = Some (FloatingMemrefBinding Binary16 out_v)) by (apply Po4_pres,Po3_pres,Po1_pres;exact Eout_o).
  assert (Eout_c4:ec4 (awq_store_view s) = Some (FloatingMemrefBinding Binary16 out_v)).
  { destruct (asp_store_view_not_avoid _ _ _ _ _ _ _ _ _ _ Hsp) as [Hv1 Hv2].
    apply Hpost_agree;[exact (asp_store_view_lt _ _ _ _ _ _ _ _ _ _ Hsp)|cbn;intros [H|[H|[]]];congruence|exact Eout_o4]. }
  unfold lookup_runtime_view in So_st,Sc_st;rewrite Eout_o4 in So_st;rewrite Eout_c4 in Sc_st;cbn [bind_execution] in So_st,Sc_st.
  assert (Etr_o4:eo4 (awq_trunc_result s) = Some (FloatingBinding (FloatBits Binary16 (fp16_trunc_word (fma_chain 0 all_terms)))))
    by (apply Po4_pres;unfold eo3';rewrite Nat.eqb_refl;reflexivity).
  assert (Etr_c4:ec4 (awq_trunc_result s) = Some (FloatingBinding (FloatBits Binary16 (fp16_trunc_word (reassociated_candidate awq_lane_assign tree all_terms)))))
    by (apply Pc4_pres;unfold ec3';rewrite Nat.eqb_refl;reflexivity).
  unfold lookup_binding in So_st,Sc_st;rewrite Etr_o4 in So_st;rewrite Etr_c4 in Sc_st;cbn [bind_execution] in So_st,Sc_st.
  destruct (lookup_scalars eo4 (awq_store_indices s)) as [st_idxs| | | |] eqn:Lst_o;cbn [bind_execution] in So_st;try discriminate.
  assert (Lst_c:lookup_scalars ec4 (awq_store_indices s) = Returned st_idxs).
  { clear -Lst_o Hpost_agree Hsp.
    pose proof (asp_store_idxs_lt _ _ _ _ _ _ _ _ _ _ Hsp) as Hlt.
    pose proof (asp_store_idxs_not_avoid _ _ _ _ _ _ _ _ _ _ Hsp) as Hna.
    revert st_idxs Lst_o;induction (awq_store_indices s) as [|i is IHs];intros vs L;[inversion L;reflexivity|].
    inversion Hlt as [|? ? Hi Hlt'];inversion Hna as [|? ? [Hni1 Hni2] Hna'];subst.
    cbn [lookup_scalars] in L |- *;destruct (eo4 i) as [[vi| | |]|] eqn:Ei;cbn [bind_execution] in L;try discriminate.
    rewrite (Hpost_agree i _ Hi ltac:(cbn;intros [H|[H|[]]];congruence) Ei);cbn [bind_execution].
    destruct (lookup_scalars eo4 is) as [vr| | | |] eqn:Lr;cbn [bind_execution] in L;try discriminate.
    inversion L;subst;rewrite (IHs Hlt' Hna' vr eq_refl);reflexivity. }
  rewrite Lst_c in Sc_st;cbn [bind_execution] in Sc_st.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context ctx) orig_mem (FloatingMemrefBinding Binary16 out_v) st_idxs _)
    as [m_o_st| | | |] eqn:Wo;cbn [bind_execution] in So_st;try discriminate;inversion So_st;subst m_o_st.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context ctx) cand_mem (FloatingMemrefBinding Binary16 out_v) st_idxs _)
    as [m_c_st| | | |] eqn:Wc;cbn [bind_execution] in Sc_st;try discriminate;inversion Sc_st;subst m_c_st.
  destruct (fp16_store_effect _ _ _ _ _ _ _ _ Wo) as [ro [offset [orig_alloc [Hro [Hro_v [Hres_o [Halign [Horig_p Horig_w]]]]]]]].
  inversion Hro;subst ro.
  destruct (fp16_store_effect _ _ _ _ _ _ _ _ Wc) as [rc [offset' [cand_alloc [Hrc [Hrc_v [Hres_c [_ [Hcand_p Hcand_w]]]]]]]].
  inversion Hrc;subst rc;rewrite Hres_o in Hres_c;inversion Hres_c;subst offset'.
  rewrite Hout_alloc in Horig_p,Horig_w,Hcand_p,Hcand_w.
  (* 6. Observer agreement on awq_observe_row *)
  set (slot:={|output_format:=Binary16;output_allocation:=excluded;output_offset:=offset|}).
  set (obs_terms:=map (fun '(a, b) => (fp32_binding a, fp32_binding b)) all_terms).
  set (obs:={|observed_slot:=slot;observed_terms:=obs_terms|}).
  assert (Hobs_map:map fma_term_word obs_terms = all_terms).
  { unfold obs_terms;rewrite map_map;transitivity (map (fun x => x) all_terms);[|apply map_id].
    apply map_ext;intros [a b];reflexivity. }
  assert (Hobs_fin:terms_finiteb all_terms = true).
  { unfold terms_finiteb;rewrite forallb_forall;rewrite Forall_forall in Hall_fin;exact Hall_fin. }
  exists obs;split.
  - (* awq_observe_row = Returned [obs] *)
    unfold awq_observe_row;rewrite Borig;cbn [bind_execution].
    rewrite (prefix_complete_more_fuel _ orig_fuel ofuel iw cfg ctx orig_start initial _ _ _ Hof Po_setup_init);cbn [bind_execution].
    (* awq_observe_fold *)
    assert (Hobs_fold:awq_observe_fold iw cfg ctx ofuel s eo1 initial = Returned obs_terms).
    { unfold awq_observe_fold,fma_loop_bounds,awq_fold_header;cbn [loop_lower loop_upper loop_step].
      unfold lookup_scalar;rewrite (asc_zero _ _ _ _ Rorig1),(asc_W _ _ _ _ Rorig1),(asc_one _ _ _ _ Rorig1);cbn [bind_execution].
      rewrite (awq_signed_bits_id iw 0 (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia)),
              (awq_signed_bits_id iw (Z.of_nat W) (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) HW_small),
              (awq_signed_bits_id iw 1 (asp_iw _ _ _ _ _ _ _ _ _ _ Hsp) ltac:(lia)).
      change (0 <? 1) with true.
      (* Transport awq_observe_word from orig_mem to initial via fma_collect extensionality *)
      assert (Hobs_word_eq:forall z ts, 0 <= z < Z.of_nat W ->
        awq_observe_word iw cfg ctx ofuel s eo1 orig_mem z = Returned ts ->
        awq_observe_word iw cfg ctx ofuel s eo1 initial z = Returned ts).
      { intros z ts Hz Hoz.
        assert (Htr_word:forallb (transport_instructionb views) (fst (fst (fma_region_spine (render_awq_serial_word_body s)))) = true).
        { unfold render_awq_serial_word_body;rewrite awq_region_spine_of;cbn [fst].
          rewrite forallb_app,andb_true_iff;split;[|].
          - (* 17 header insns *)
            cbn [forallb transport_instructionb transport_primitiveb].
            assert (Hqz:existsb (Nat.eqb (awq_qzeros s)) views = true) by (apply existsb_exists;exists (awq_qzeros s);split;[exact (asp_qz_in _ _ _ _ _ _ _ _ _ _ Hsp)|apply Nat.eqb_refl]).
            assert (Hsc:existsb (Nat.eqb (awq_scales s)) views = true) by (apply existsb_exists;exists (awq_scales s);split;[exact (asp_sc_in _ _ _ _ _ _ _ _ _ _ Hsp)|apply Nat.eqb_refl]).
            assert (Hqw:existsb (Nat.eqb (awq_qweight s)) views = true) by (apply existsb_exists;exists (awq_qweight s);split;[exact (asp_qw_in _ _ _ _ _ _ _ _ _ _ Hsp)|apply Nat.eqb_refl]).
            rewrite Hqz,Hsc,Hqw;reflexivity.
          - (* render_awq_eight_fmas *)
            assert (Hact:existsb (Nat.eqb (ef_activation (awq_s_eight s))) views = true) by (apply existsb_exists;exists (ef_activation (awq_s_eight s));split;[exact (asp_act_in _ _ _ _ _ _ _ _ _ _ Hsp)|apply Nat.eqb_refl]).
            cbn [render_awq_eight_fmas flat_map map seq awq_sitofp_order awq_unpack_one awq_sitofp_one awq_fma_step_insns app forallb transport_instructionb transport_primitiveb].
            rewrite !Hact;reflexivity. }
        unfold awq_observe_word in Hoz |- *;destruct (fma_region_spine (render_awq_serial_word_body s)) as [[winsns ?] ?] eqn:Hsp_w.
        cbn [fst] in Htr_word.
        destruct (bind_runtime_values eo1 [awq_word_ind s; awq_fold_carry s] [ScalarBinding (make_bits iw Index z); fma_zero_binding])
          as [loc| | | |] eqn:Bloc;cbn [bind_execution] in Hoz |- *;try discriminate.
        assert (Av_loc:views_avoid excluded views loc)
          by (eapply views_avoid_bind;[exact Bloc|eapply views_avoid_extend;[exact Po1_pres|exact Av_o]]).
        destruct (eval_instruction_prefix ofuel iw cfg ctx winsns loc orig_mem) as [[rr [ll mm]]| | | |] eqn:Eom;
          cbn [bind_execution] in Hoz;try discriminate.
        destruct (transport_prefix _ _ _ _ _ excluded views loc orig_mem initial _ _ _ Htr_word Hmo_init Av_loc Eom) as [-> ->].
        exact Hoz. }
      assert (Hcoll_eq:forall f lo res, 0 <= lo ->
        fma_collect f (awq_observe_word iw cfg ctx ofuel s eo1 orig_mem) lo (Z.of_nat W) 1 = Returned res ->
        fma_collect f (awq_observe_word iw cfg ctx ofuel s eo1 initial) lo (Z.of_nat W) 1 = Returned res).
      { induction f as [|f IHf];intros lo res Hlo Hc;[exact Hc|].
        cbn [fma_collect] in Hc |- *;destruct (lo <? Z.of_nat W) eqn:Lt;[|exact Hc].
        apply Z.ltb_lt in Lt.
        destruct (awq_observe_word iw cfg ctx ofuel s eo1 orig_mem lo) as [ts| | | |] eqn:Eoz;cbn [bind_execution] in Hc;try discriminate.
        rewrite (Hobs_word_eq lo ts ltac:(lia) Eoz);cbn [bind_execution].
        destruct (fma_collect f (awq_observe_word iw cfg ctx ofuel s eo1 orig_mem) (lo + 1) (Z.of_nat W) 1) as [rest| | | |] eqn:Er;
          cbn [bind_execution] in Hc;try discriminate.
        rewrite (IHf (lo + 1) rest ltac:(lia) Er);exact Hc. }
      exact (Hcoll_eq ofuel 0 obs_terms ltac:(lia) Hobs_o). }
    rewrite Hobs_fold;cbn [bind_execution].
    (* Bind awq_fold_result to fma_zero_binding, run truncf + post_after_trunc, resolve slot *)
    unfold bind_runtime_values,bind_fresh;rewrite Ffr_o;cbn [bind_execution].
    set (eo_f0:=fun id => if Nat.eqb id (awq_fold_result s) then Some fma_zero_binding else eo1 id).
    set (eo3_0:=fun id => if Nat.eqb id (awq_trunc_result s) then Some (FloatingBinding (FloatBits Binary16 (fp16_trunc_word 0))) else eo_f0 id).
    assert (Htr0:eval_instruction_in_context iw cfg ctx (ofuel - 1) (eval_region_in_context (ofuel - 1) iw cfg ctx)
      (FloatingInstruction (awq_trunc_result s) awq_truncf [awq_fold_result s]) eo_f0 initial = Returned (eo3_0, initial)).
    { unfold eval_instruction_in_context;rewrite Hctx;cbn [bind_execution].
      cbn [lookup_bindings lookup_binding];unfold eo_f0;rewrite Nat.eqb_refl;cbn [bind_execution].
      rewrite awq_truncf_zero;cbn [bind_execution];unfold bind_fresh.
      destruct (Nat.eqb (awq_trunc_result s) (awq_fold_result s)) eqn:Etf;
        [discriminate|rewrite Fo_tr;reflexivity]. }
    assert (Hpost_o_more:exists rem_p, eval_instruction_prefix (ofuel - 1) iw cfg ctx (awq_row_post_after_trunc s) eo3' initial =
      Returned (rem_p, (eo4, initial))).
    { eexists;eapply prefix_complete_more_fuel;[|exact Po_after_init].
      pose proof (awq_prefix_remaining_le _ _ _ _ _ _ _ _ _ _ Po_setup);lia. }
    destruct Hpost_o_more as [rem_p Hpost_o_more].
    assert (Hagree3_0:forall id, ~ In id [awq_fold_result s; awq_trunc_result s] -> eo3_0 id = eo3' id).
    { intros id Hna;unfold eo3_0,eo_f0,eo3'.
      destruct (Nat.eqb id (awq_trunc_result s)) eqn:Et;[apply Nat.eqb_eq in Et;exfalso;apply Hna;cbn;auto|].
      destruct (Nat.eqb id (awq_fold_result s)) eqn:Ef;[apply Nat.eqb_eq in Ef;exfalso;apply Hna;cbn;auto|reflexivity]. }
    destruct (awq_prefix_avoid_agree _ _ (ofuel - 1) iw cfg ctx eo3' eo3_0 initial rem_p eo4
      (asp_post_avoids _ _ _ _ _ _ _ _ _ _ Hsp) Hagree3_0 Hpost_o_more) as [eo4_0 [Hpost_0 H4_0]].
    destruct ofuel as [|ofuel'];[pose proof (awq_prefix_remaining_le _ _ _ _ _ _ _ _ _ _ Po_setup);lia|].
    cbn [eval_instruction_prefix];rewrite Hctx;cbn [bind_execution].
    replace (S ofuel' - 1)%nat with ofuel' in Htr0,Hpost_0 by lia.
    rewrite Htr0;cbn [bind_execution];rewrite Hpost_0;cbn [bind_execution].
    unfold awq_store_slot.
    destruct (asp_store_view_not_avoid _ _ _ _ _ _ _ _ _ _ Hsp) as [Hv1 Hv2].
    rewrite (H4_0 (awq_store_view s) ltac:(cbn;intros [H|[H|[]]];congruence)),Eout_o4.
    assert (Lst_0:lookup_scalars eo4_0 (awq_store_indices s) = Returned st_idxs).
    { clear -Lst_o H4_0 Hsp.
      pose proof (asp_store_idxs_not_avoid _ _ _ _ _ _ _ _ _ _ Hsp) as Hna.
      revert st_idxs Lst_o;induction (awq_store_indices s) as [|i is IHs];intros vs L;[inversion L;reflexivity|].
      inversion Hna as [|? ? [Hni1 Hni2] Hna'];subst;cbn [lookup_scalars] in L |- *.
      rewrite (H4_0 i ltac:(cbn;intros [H|[H|[]]];congruence));destruct (eo4 i) as [[vi| | |]|];cbn [bind_execution] in L |- *;try discriminate.
      destruct (lookup_scalars eo4 is) as [vr| | | |] eqn:Lr;cbn [bind_execution] in L;try discriminate.
      inversion L;subst;rewrite (IHs Hna' vr eq_refl);reflexivity. }
    rewrite Lst_0;cbn [bind_execution];rewrite Hres_o;cbn [bind_execution];rewrite Hout_alloc;reflexivity.
  - (* awq_row_memory_relation extends *)
    assert (Hslot_facts:fp16_output_slot excluded slot) by (split;[reflexivity|split;[reflexivity|exact Halign]]).
    split;[eapply memories_agree_except_trans;[apply memories_agree_except_sym;rewrite Horig_w;apply floating_write_agrees|exact Hmo_init]|].
    split;[eapply memories_agree_except_trans;[apply memories_agree_except_sym;rewrite Hcand_w;apply floating_write_agrees|exact Hmc_init]|].
    split;[apply Forall_app;split;[exact Hslots|constructor;[exact Hslot_facts|constructor]]|].
    rewrite Horig_w,Hcand_w.
    apply numerical_observation_same_slots with (first:=slot :: map observed_slot observations).
    { intros other;rewrite map_app,in_app_iff;cbn;tauto. }
    apply (numerical_overwrite_extend _ _ (latest_budget awq_observation_limit observations)).
    + exact Hnum.
    + exact Horig_p.
    + exact Hcand_p.
    + intros other Hin;apply in_map_iff in Hin as [found [<- Found]].
      rewrite Forall_forall in Hslots;destruct (Hslots found Found) as [Fmt [_ OtherAlign]].
      destruct (fp16_slots_equal_or_disjoint slot (observed_slot found) eq_refl Fmt Halign OtherAlign) as [Same|Disj];
        [left;symmetry;exact Same|right;exact Disj].
    + intros other _ Other;unfold latest_budget;rewrite find_observation_app_other;[reflexivity|exact (fun E => Other (eq_sym E))].
    + unfold latest_budget;rewrite find_observation_app_match by reflexivity.
      unfold awq_observation_limit,obs;cbn [observed_terms];rewrite Hobs_map,Hobs_fin;exact Hbudget.
Qed.

Lemma awq_void_steps_lockstep : forall {A} (original candidate:Z->byte_memory->byte_memory->Prop)
  (R:list A->byte_memory->byte_memory->Prop) (observe:Z->execution_outcome (list A))
  (upper step lower:Z) (cnt_o cnt_c fuel:nat) (acc:list A) om om' cm cm',
  void_steps original upper step lower cnt_o om om' ->
  void_steps candidate upper step lower cnt_c cm cm' ->
  (cnt_o <= fuel)%nat ->
  R acc om cm ->
  (forall i cur m1 m1' m2 m2',
    R cur m1 m2 -> original i m1 m1' -> candidate i m2 m2' ->
    exists more, observe i = Returned more /\ R (cur ++ more) m1' m2') ->
  exists more, fma_collect fuel observe lower upper step = Returned more /\ R (acc ++ more) om' cm'.
Proof.
  intros A original candidate R observe upper step lower cnt_o cnt_c fuel acc om om' cm cm' So.
  revert cnt_c fuel acc cm cm'.
  induction So as [idx mem Stop|idx cnt mem mid fin Active Step Rest IH];intros cnt_c fuel acc cm cm' Sc Hfuel Hrel Hstep.
  - inversion Sc;subst;[|lia].
    exists [];split;[destruct fuel;cbn [fma_collect];destruct (idx <? upper) eqn:Lt;[apply Z.ltb_lt in Lt;lia|reflexivity|apply Z.ltb_lt in Lt;lia|reflexivity]|rewrite app_nil_r;exact Hrel].
  - inversion Sc as [? ? Hge|? cnt_c' ? cmid ? _ Cstep Crest];subst;[lia|].
    destruct fuel as [|fuel'];[lia|].
    destruct (Hstep idx acc mem mid cm cmid Hrel Step Cstep) as [more1 [Hobs1 Hrel1]].
    destruct (IH cnt_c' fuel' (acc ++ more1) cmid cm' Crest ltac:(lia) Hrel1 Hstep) as [more2 [Hobs2 Hrel2]].
    exists (more1 ++ more2);split;[|rewrite app_assoc;exact Hrel2].
    cbn [fma_collect];destruct (idx <? upper) eqn:Lt;[|apply Z.ltb_ge in Lt;lia].
    rewrite Hobs1;cbn [bind_execution];rewrite Hobs2;reflexivity.
Qed.

(** ** Outer step: lifting [awq_row_step] across [awq_row] *)
Theorem awq_outer_step : forall iw cfg ctx s c base excluded views tree W Bs Bx
  root_orig root_cand outer orig_fuel cand_fuel ofuel initial observations
  orig_mem cand_mem orig_start cand_start orig_final cand_final
  qw_b qz_b sc_v act_v out_v,
  awq_sim_params iw s c base excluded views tree W Bs Bx ->
  check_execution_context iw ctx = Returned tt ->
  (orig_fuel <= ofuel)%nat ->
  (forall id, (id < base)%nat -> root_cand id = root_orig id) ->
  bind_runtime_values root_orig [loop_induction (awq_outer s)] [ScalarBinding (make_bits iw Index outer)] = Returned orig_start ->
  bind_runtime_values root_cand [loop_induction (awq_outer s)] [ScalarBinding (make_bits iw Index outer)] = Returned cand_start ->
  awq_root_constants iw s c W cand_start ->
  awq_serial_constants iw s W orig_start ->
  views_avoid excluded views orig_start ->
  views_avoid excluded views cand_start ->
  lookup_runtime_view orig_start (awq_qweight s) = Returned qw_b ->
  lookup_runtime_view orig_start (awq_qzeros s) = Returned qz_b ->
  lookup_runtime_view orig_start (awq_scales s) = Returned (FloatingMemrefBinding Binary16 sc_v) ->
  lookup_runtime_view orig_start (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  lookup_runtime_view cand_start (awq_qweight s) = Returned qw_b ->
  lookup_runtime_view cand_start (awq_qzeros s) = Returned qz_b ->
  lookup_runtime_view cand_start (awq_scales s) = Returned (FloatingMemrefBinding Binary16 sc_v) ->
  lookup_runtime_view cand_start (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  orig_start (awq_store_view s) = Some (FloatingMemrefBinding Binary16 out_v) ->
  view_allocation out_v = excluded ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) initial sc_v idx = Some raw -> half_value_premise_wordb Bs raw = true) ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) initial act_v idx = Some raw -> half_value_premise_wordb Bx raw = true) ->
  awq_row_memory_relation excluded (config_byte_order cfg) initial observations orig_mem cand_mem ->
  eval_region_in_context orig_fuel iw cfg ctx YieldExit []
    (fma_region_of (awq_outer_setup s ++ [render_void_loop (awq_row s) (render_awq_row_body s [render_awq_serial_fold s])]) YieldExit [])
    orig_start orig_mem = Returned ([], orig_final) ->
  eval_region_in_context cand_fuel iw cfg ctx YieldExit []
    (fma_region_of (awq_outer_setup s ++ [render_void_loop (awq_row s)
      (render_awq_row_body s (render_awq_candidate_tile s c :: flat_map (render_awq_lane_fold s (ac_tile_k_const c)) (ac_tails c) ++ ac_tree c))]) YieldExit [])
    cand_start cand_mem = Returned ([], cand_final) ->
  exists more,
    awq_observe_outer iw cfg ctx ofuel s root_orig initial outer = Returned more /\
    awq_row_memory_relation excluded (config_byte_order cfg) initial (observations ++ more) orig_final cand_final.
Proof.
  intros iw cfg ctx s c base excluded views tree W Bs Bx
    root_orig root_cand outer orig_fuel cand_fuel ofuel initial observations
    orig_mem cand_mem orig_start cand_start orig_final cand_final
    qw_b qz_b sc_v act_v out_v
    Hsp Hctx Hof Hagree Borig Bcand Rcand Rorig Av_o Av_c Eqw_o Eqz_o Esc_o Eact_o Eqw_c Eqz_c Esc_c Eact_c Eout_o Hout_alloc
    Hprem_sc Hprem_act Hrel Run_o Run_c.
  pose proof Hrel as [Hmo_init [Hmc_init _]].
  assert (Hstart_agree:forall id, (id < base)%nat -> cand_start id = orig_start id).
  { intros id Hid;unfold bind_runtime_values,bind_fresh in Borig,Bcand.
    destruct (root_orig (loop_induction (awq_outer s)));cbn [bind_execution] in Borig;[discriminate|].
    destruct (root_cand (loop_induction (awq_outer s)));cbn [bind_execution] in Bcand;[discriminate|].
    inversion Borig;inversion Bcand;subst;destruct (Nat.eqb id (loop_induction (awq_outer s)));[reflexivity|apply Hagree;exact Hid]. }
  unfold fma_region_of in Run_o,Run_c;rewrite region_prefix_execution in Run_o,Run_c.
  destruct (eval_instruction_prefix orig_fuel iw cfg ctx _ orig_start orig_mem) as [[rem_o [eo_fin mo_fin]]| | | |] eqn:Po;
    cbn [bind_execution] in Run_o;try discriminate.
  destruct rem_o as [|rem_o'];[cbn [eval_region_in_context] in Run_o;rewrite Hctx in Run_o;discriminate|].
  cbn [eval_region_in_context] in Run_o;rewrite Hctx in Run_o;cbn [bind_execution exit_eqb] in Run_o;
    unfold check_runtime_region_result,check_typed_region_result in Run_o;cbn in Run_o;inversion Run_o;subst mo_fin.
  destruct (eval_instruction_prefix cand_fuel iw cfg ctx _ cand_start cand_mem) as [[rem_c [ec_fin mc_fin]]| | | |] eqn:Pc;
    cbn [bind_execution] in Run_c;try discriminate.
  destruct rem_c as [|rem_c'];[cbn [eval_region_in_context] in Run_c;rewrite Hctx in Run_c;discriminate|].
  cbn [eval_region_in_context] in Run_c;rewrite Hctx in Run_c;cbn [bind_execution exit_eqb] in Run_c;
    unfold check_runtime_region_result,check_typed_region_result in Run_c;cbn in Run_c;inversion Run_c;subst mc_fin.
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Po) as [fo1 [eo1 [mo1 [Po_setup Po_loop]]]].
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Pc) as [fc1 [ec1 [mc1 [Pc_setup Pc_loop]]]].
  destruct (transport_prefix _ _ _ _ _ excluded views orig_start orig_mem initial _ _ _
    (asp_outer_setup_transport _ _ _ _ _ _ _ _ _ _ Hsp) Hmo_init Av_o Po_setup) as [-> Po_setup_init].
  destruct (transport_prefix _ _ _ _ _ excluded views cand_start cand_mem initial _ _ _
    (asp_outer_setup_transport _ _ _ _ _ _ _ _ _ _ Hsp) Hmc_init Av_c Pc_setup) as [-> Pc_setup_init].
  assert (Hagree1:forall id, (id < base)%nat -> ec1 id = eo1 id).
  { destruct (scoped_prefix_execution _ _ orig_fuel (fun id => (id < base)%nat) (fun id => id) iw cfg ctx orig_start cand_start initial _ _ _
      Hctx (fun _ _ _ _ H => H) (fun id Hid => eq_sym (Hstart_agree id Hid)) (asp_outer_setup_scoped _ _ _ _ _ _ _ _ _ _ Hsp) Po_setup_init)
      as [ec1' [Pc_setup' Hsc1]].
    pose proof (prefix_complete_more_fuel _ orig_fuel (Nat.max orig_fuel cand_fuel) iw cfg ctx cand_start initial _ _ _ (Nat.le_max_l _ _) Pc_setup') as Hm1.
    pose proof (prefix_complete_more_fuel _ cand_fuel (Nat.max orig_fuel cand_fuel) iw cfg ctx cand_start initial _ _ _ (Nat.le_max_r _ _) Pc_setup_init) as Hm2.
    rewrite Hm1 in Hm2;inversion Hm2;subst ec1';intros id Hid;symmetry;exact (Hsc1 id Hid). }
  assert (Po1_pres:existing_bindings_preserved orig_start eo1) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Po_setup|exact H]).
  assert (Pc1_pres:existing_bindings_preserved cand_start ec1) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Pc_setup|exact H]).
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Po_loop) as [fo2 [eo2 [mo2 [-> [_ [So_loop Ro_loop]]]]]].
  cbn [eval_instruction_prefix] in Ro_loop;injection Ro_loop as -> -> ->.
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Pc_loop) as [fc2 [ec2 [mc2 [-> [_ [Sc_loop Rc_loop]]]]]].
  cbn [eval_instruction_prefix] in Rc_loop;injection Rc_loop as -> -> ->.
  destruct (void_loop_run _ _ _ _ _ _ _ _ _ _ _ So_loop) as [-> [lo_o [hi_o [st_o [cnt_o [Hb_o [Hpos_o [Hcnt_o Hsteps_o]]]]]]]].
  destruct (void_loop_run _ _ _ _ _ _ _ _ _ _ _ Sc_loop) as [-> [lo_c [hi_c [st_c [cnt_c [Hb_c [Hpos_c [_ Hsteps_c]]]]]]]].
  assert (Hb_eq:fma_loop_bounds iw ec1 (awq_row s) = fma_loop_bounds iw eo1 (awq_row s)).
  { destruct (asp_row_bounds_lt _ _ _ _ _ _ _ _ _ _ Hsp) as [Hl [Hu Hs]].
    unfold fma_loop_bounds,lookup_scalar;rewrite (Hagree1 _ Hl),(Hagree1 _ Hu),(Hagree1 _ Hs);reflexivity. }
  rewrite Hb_eq,Hb_o in Hb_c;inversion Hb_c;subst lo_c hi_c st_c.
  assert (Hfo2_le:(S rem_o' <= ofuel)%nat) by (pose proof (awq_prefix_remaining_le _ _ _ _ _ _ _ _ _ _ Po_setup);lia).
  destruct (awq_void_steps_lockstep _ _ (awq_row_memory_relation excluded (config_byte_order cfg) initial)
    (awq_observe_row iw cfg ctx ofuel s eo1 initial) hi_o st_o lo_o cnt_o cnt_c ofuel observations orig_mem orig_final cand_mem cand_final
    Hsteps_o Hsteps_c ltac:(lia) Hrel) as [more [Hcoll Hrel_fin]].
  - intros row obs_cur m_o m_o' m_c m_c' Hrel_cur [os [Bos Eos]] [cs [Bcs Ecs]].
    assert (Hone:exists obs,
      awq_observe_row iw cfg ctx ofuel s eo1 initial row = Returned [obs] /\
      awq_row_memory_relation excluded (config_byte_order cfg) initial (obs_cur ++ [obs]) m_o' m_c').
    { eapply awq_row_step;[exact Hsp|exact Hctx|exact Hfo2_le|exact Hagree1|exact Bos|exact Bcs|
        apply (awq_root_constants_preserve _ _ _ _ _ _ (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H)) Rcand)|
        apply (awq_serial_constants_preserve _ _ _ _ _ (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H)) Rorig)|
        eapply views_avoid_bind;[exact Bos|eapply views_avoid_extend;[exact Po1_pres|exact Av_o]]|
        eapply views_avoid_bind;[exact Bcs|eapply views_avoid_extend;[exact Pc1_pres|exact Av_c]]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Eqw_o]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Eqz_o]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Esc_o]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Eact_o]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Eqw_c]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Eqz_c]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Esc_c]|
        eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Eact_c]|
        apply (bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ Eout_o))|
        exact Hout_alloc|exact Hprem_sc|exact Hprem_act|exact Hrel_cur|exact Eos|exact Ecs]. }
    destruct Hone as [obs [Hobs Hrel']];exists [obs];split;[exact Hobs|exact Hrel'].
  - exists more;split;[|exact Hrel_fin].
    unfold awq_observe_outer;rewrite Borig;cbn [bind_execution].
    rewrite (prefix_complete_more_fuel _ orig_fuel ofuel iw cfg ctx orig_start initial _ _ _ Hof Po_setup_init);cbn [bind_execution].
    rewrite Hb_o;cbn [bind_execution];exact Hcoll.
Qed.

(** ** Kernel step: lifting [awq_outer_step] across [awq_outer] and [awq_prefix] *)
Theorem awq_kernel_step : forall iw cfg ctx s c base excluded views tree W Bs Bx
  env initial orig_fuel cand_fuel ofuel orig_vals orig_final cand_vals cand_final
  qw_b qz_b sc_v act_v out_v,
  awq_sim_params iw s c base excluded views tree W Bs Bx ->
  check_execution_context iw ctx = Returned tt ->
  (orig_fuel <= ofuel)%nat ->
  views_avoid excluded views env ->
  lookup_runtime_view env (awq_qweight s) = Returned qw_b ->
  lookup_runtime_view env (awq_qzeros s) = Returned qz_b ->
  lookup_runtime_view env (awq_scales s) = Returned (FloatingMemrefBinding Binary16 sc_v) ->
  lookup_runtime_view env (ef_activation (awq_s_eight s)) = Returned (FloatingMemrefBinding Binary16 act_v) ->
  env (awq_store_view s) = Some (FloatingMemrefBinding Binary16 out_v) ->
  view_allocation out_v = excluded ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) initial sc_v idx = Some raw -> half_value_premise_wordb Bs raw = true) ->
  (forall idx raw, half_premise_word iw cfg (execution_access_context ctx) initial act_v idx = Some raw -> half_value_premise_wordb Bx raw = true) ->
  (forall fuel rem local final,
    eval_instruction_prefix fuel iw cfg ctx (awq_prefix s ++ ac_extra c) env initial = Returned (rem, (local, final)) ->
    final = initial /\ awq_root_constants iw s c W local /\
    forall pre_rem pre_loc pre_fin,
      eval_instruction_prefix fuel iw cfg ctx (awq_prefix s) env initial = Returned (pre_rem, (pre_loc, pre_fin)) ->
      pre_fin = initial /\ (forall id, (id < base)%nat -> local id = pre_loc id) /\ awq_serial_constants iw s W pre_loc) ->
  eval_region_in_context orig_fuel iw cfg ctx ReturnExit [] (render_awq_source s) env initial = Returned (orig_vals, orig_final) ->
  eval_region_in_context cand_fuel iw cfg ctx ReturnExit [] (render_awq_candidate s c) env initial = Returned (cand_vals, cand_final) ->
  orig_vals = [] /\ cand_vals = [] /\
  exists observations,
    awq_observe_kernel iw cfg ctx ofuel s env initial = Returned observations /\
    Forall (fun obs => fp16_output_slot excluded (observed_slot obs)) observations /\
    numerical_memory_observation (config_byte_order cfg) (map observed_slot observations)
      (latest_budget awq_observation_limit observations) orig_final cand_final.
Proof.
  intros iw cfg ctx s c base excluded views tree W Bs Bx
    env initial orig_fuel cand_fuel ofuel orig_vals orig_final cand_vals cand_final
    qw_b qz_b sc_v act_v out_v
    Hsp Hctx Hof Av Eqw Eqz Esc Eact Eout Hout_alloc Hprem_sc Hprem_act Hpre Run_o Run_c.
  unfold render_awq_source,render_awq_candidate,render_awq_kernel,fma_region_of in Run_o,Run_c.
  cbn [app] in Run_o;rewrite region_prefix_execution in Run_o,Run_c.
  destruct (eval_instruction_prefix orig_fuel iw cfg ctx _ env initial) as [[rem_o [eo_fin mo_fin]]| | | |] eqn:Po;
    cbn [bind_execution] in Run_o;try discriminate.
  destruct rem_o as [|rem_o'];[cbn [eval_region_in_context] in Run_o;rewrite Hctx in Run_o;discriminate|].
  cbn [eval_region_in_context] in Run_o;rewrite Hctx in Run_o;cbn [bind_execution exit_eqb] in Run_o;
    unfold check_runtime_region_result,check_typed_region_result in Run_o;cbn in Run_o;inversion Run_o;subst orig_vals mo_fin.
  destruct (eval_instruction_prefix cand_fuel iw cfg ctx _ env initial) as [[rem_c [ec_fin mc_fin]]| | | |] eqn:Pc;
    cbn [bind_execution] in Run_c;try discriminate.
  destruct rem_c as [|rem_c'];[cbn [eval_region_in_context] in Run_c;rewrite Hctx in Run_c;discriminate|].
  cbn [eval_region_in_context] in Run_c;rewrite Hctx in Run_c;cbn [bind_execution exit_eqb] in Run_c;
    unfold check_runtime_region_result,check_typed_region_result in Run_c;cbn in Run_c;inversion Run_c;subst cand_vals mc_fin.
  destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Po) as [fo1 [eo1 [mo1 [Po_pre Po_loop]]]].
  rewrite app_assoc in Pc;destruct (awq_prefix_app_inv _ _ _ _ _ _ _ _ _ _ _ Pc) as [fc1 [ec1 [mc1 [Pc_pre Pc_loop]]]].
  set (mfuel:=Nat.max orig_fuel cand_fuel).
  pose proof (prefix_complete_more_fuel _ orig_fuel mfuel iw cfg ctx env initial _ _ _ (Nat.le_max_l _ _) Po_pre) as Po_pre_m.
  pose proof (prefix_complete_more_fuel _ cand_fuel mfuel iw cfg ctx env initial _ _ _ (Nat.le_max_r _ _) Pc_pre) as Pc_pre_m.
  destruct (Hpre mfuel _ ec1 mc1 Pc_pre_m) as [-> [Rcand Hpre_o]].
  destruct (Hpre_o _ eo1 mo1 Po_pre_m) as [-> [Hagree Rorig]].
  assert (Po1_pres:existing_bindings_preserved env eo1) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Po_pre|exact H]).
  assert (Pc1_pres:existing_bindings_preserved env ec1) by (intros ? ? H;eapply instruction_prefix_preserves_existing;[exact Pc_pre|exact H]).
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Po_loop) as [fo2 [eo2 [mo2 [-> [_ [So_loop Ro_loop]]]]]].
  cbn [eval_instruction_prefix] in Ro_loop;injection Ro_loop as -> -> ->.
  destruct (awq_prefix_cons_inv _ _ _ _ _ _ _ _ _ _ _ Pc_loop) as [fc2 [ec2 [mc2 [-> [_ [Sc_loop Rc_loop]]]]]].
  cbn [eval_instruction_prefix] in Rc_loop;injection Rc_loop as -> -> ->.
  destruct (void_loop_run _ _ _ _ _ _ _ _ _ _ _ So_loop) as [-> [lo_o [hi_o [st_o [cnt_o [Hb_o [Hpos_o [Hcnt_o Hsteps_o]]]]]]]].
  destruct (void_loop_run _ _ _ _ _ _ _ _ _ _ _ Sc_loop) as [-> [lo_c [hi_c [st_c [cnt_c [Hb_c [Hpos_c [_ Hsteps_c]]]]]]]].
  assert (Hb_eq:fma_loop_bounds iw ec1 (awq_outer s) = fma_loop_bounds iw eo1 (awq_outer s)).
  { destruct (asp_outer_bounds_lt _ _ _ _ _ _ _ _ _ _ Hsp) as [Hl [Hu Hs]].
    unfold fma_loop_bounds,lookup_scalar;rewrite (Hagree _ Hl),(Hagree _ Hu),(Hagree _ Hs);reflexivity. }
  rewrite Hb_eq,Hb_o in Hb_c;inversion Hb_c;subst lo_c hi_c st_c.
  assert (Hfo2_le:(S rem_o' <= ofuel)%nat) by (pose proof (awq_prefix_remaining_le _ _ _ _ _ _ _ _ _ _ Po_pre);lia).
  destruct (awq_void_steps_lockstep _ _ (awq_row_memory_relation excluded (config_byte_order cfg) initial)
    (awq_observe_outer iw cfg ctx ofuel s eo1 initial) hi_o st_o lo_o cnt_o cnt_c ofuel [] initial orig_final initial cand_final
    Hsteps_o Hsteps_c ltac:(lia) (awq_row_relation_initial excluded (config_byte_order cfg) initial))
    as [observations [Hcoll [_ [_ [Hslots Hnum]]]]].
  - intros outer obs_cur m_o m_o' m_c m_c' Hrel_cur [os [Bos Eos]] [cs [Bcs Ecs]].
    eapply awq_outer_step;[exact Hsp|exact Hctx|exact Hfo2_le|exact Hagree|exact Bos|exact Bcs|
      apply (awq_root_constants_preserve _ _ _ _ _ _ (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ H) Rcand)|
      apply (awq_serial_constants_preserve _ _ _ _ _ (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ H) Rorig)|
      eapply views_avoid_bind;[exact Bos|eapply views_avoid_extend;[exact Po1_pres|exact Av]]|
      eapply views_avoid_bind;[exact Bcs|eapply views_avoid_extend;[exact Pc1_pres|exact Av]]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Eqw]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Eqz]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Esc]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ H))|exact Eact]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Eqw]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Eqz]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Esc]|
      eapply awq_pres_view;[exact (fun id v H => bind_runtime_values_preserves_existing _ _ _ _ Bcs _ _ (Pc1_pres _ _ H))|exact Eact]|
      apply (bind_runtime_values_preserves_existing _ _ _ _ Bos _ _ (Po1_pres _ _ Eout))|
      exact Hout_alloc|exact Hprem_sc|exact Hprem_act|exact Hrel_cur|exact Eos|exact Ecs].
  - split;[reflexivity|split;[reflexivity|exists observations;split;[|split;[exact Hslots|exact Hnum]]]].
    unfold awq_observe_kernel.
    rewrite (prefix_complete_more_fuel _ orig_fuel ofuel iw cfg ctx env initial _ _ _ Hof Po_pre);cbn [bind_execution].
    rewrite Hb_o;cbn [bind_execution];exact Hcoll.
Qed.



