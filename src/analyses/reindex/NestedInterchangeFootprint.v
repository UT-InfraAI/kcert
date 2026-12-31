(** * Generalized loop interchange for nested structured bodies, outer-invariant
    base offsets, cross-iteration disjoint multi-store footprints, and enclosing
    void loops.
    Extends [InterchangeJoint], [InterchangeFootprint], and [EquivReplacement]:
    - bodies may contain nested [ForInstruction] (void or carried), [IfInstruction],
      [DimInstruction], and [CastInstruction];
    - parameterized fuel uses [structured_region_budget_transport] so source and
      target runs match a single [nested_interchange_step (Nat.max f1 f2)];
    - [nested_affine_index] tracks arbitrary outer loop-invariant linear bases
      in addition to [(outer, inner)] and constants;
    - same-view accesses may either coincide or satisfy cross-iteration disjoint
      affine offset bounds (supporting 1D and 2D unroll-and-jam);
    - [certify_nested_equiv_replacement_path] recurses through enclosing void
      [ForInstruction]s, transporting [byte_memory_equiv] via [region_memory_equiv].
    No axiom, no premise, closed under the global context. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome
  RuntimeBinding RuntimeTypes StaticTypes MixedOperands Structured RuntimeStructured StructuredIR
  RuntimeMemory SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref MemoryEquivalence
  MemoryTotality LaunchContext ThreadStep KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments
  execution.TerminalValueLoopExecution execution.OrdinaryLoopResults execution.StructuredFuelTransport
  execution.StructuredBodyCorrespondence execution.StructuredEquality execution.StructuredBindingFrame
  execution.IterationFootprints execution.IterationIndependence
  memory.RankOneAccess memory.IndexProvenance
  admission.LoopAdmission admission.ProgramAdmission admission.MappedLoopAdmission admission.PreciseContextualAdmission
  contextual.ContextualAdmission
  reindex.IterationPermutation reindex.InterchangeNest reindex.InterchangeJoint
  reindex.StraightLineFootprint reindex.InterchangeFootprint reindex.RegionMemoryEquiv
  reindex.EquivReplacement reindex.CoalesceNest.
Import ListNotations.
Open Scope list_scope.
Open Scope Z_scope.

(** ** Pointwise environment extensionality for structured evaluation. *)

Definition env_equiv (e1 e2 : runtime_environment) : Prop :=
  forall x, e1 x = e2 x.

Lemma env_equiv_refl : forall e, env_equiv e e.
Proof. intros e x; reflexivity. Qed.

Lemma lookup_scalar_ext : forall e1 e2 id,
  env_equiv e1 e2 -> lookup_scalar e1 id = lookup_scalar e2 id.
Proof. intros e1 e2 id Eq; unfold lookup_scalar; rewrite Eq; reflexivity. Qed.

Lemma lookup_scalars_ext : forall ids e1 e2,
  env_equiv e1 e2 -> lookup_scalars e1 ids = lookup_scalars e2 ids.
Proof.
  induction ids as [|id rest IH]; intros e1 e2 Eq; [reflexivity|].
  cbn [lookup_scalars]; rewrite Eq, (IH _ _ Eq); reflexivity.
Qed.

Lemma lookup_binding_ext : forall e1 e2 id,
  env_equiv e1 e2 -> lookup_binding e1 id = lookup_binding e2 id.
Proof. intros e1 e2 id Eq; unfold lookup_binding; rewrite Eq; reflexivity. Qed.

Lemma lookup_bindings_ext : forall ids e1 e2,
  env_equiv e1 e2 -> lookup_bindings e1 ids = lookup_bindings e2 ids.
Proof.
  induction ids as [|id rest IH]; intros e1 e2 Eq; [reflexivity|].
  cbn [lookup_bindings]; rewrite Eq, (IH _ _ Eq); reflexivity.
Qed.

Lemma lookup_runtime_view_ext : forall e1 e2 id,
  env_equiv e1 e2 -> lookup_runtime_view e1 id = lookup_runtime_view e2 id.
Proof. intros e1 e2 id Eq; unfold lookup_runtime_view; rewrite Eq; reflexivity. Qed.

Lemma resolve_index_operand_ext : forall iw e1 e2 op,
  env_equiv e1 e2 -> resolve_index_operand iw e1 op = resolve_index_operand iw e2 op.
Proof. intros iw e1 e2 [v|id] Eq; cbn; [reflexivity | rewrite Eq; reflexivity]. Qed.

Lemma resolve_index_operands_ext : forall iw ops e1 e2,
  env_equiv e1 e2 -> resolve_index_operands iw e1 ops = resolve_index_operands iw e2 ops.
Proof.
  intros iw ops; induction ops as [|op rest IH]; intros e1 e2 Eq; [reflexivity|].
  cbn [resolve_index_operands]; rewrite (resolve_index_operand_ext iw _ _ op Eq), (IH _ _ Eq); reflexivity.
Qed.

Lemma eval_runtime_view_cast_ext : forall iw e1 e2 src ty,
  env_equiv e1 e2 -> eval_runtime_view_cast iw e1 src ty = eval_runtime_view_cast iw e2 src ty.
Proof. intros iw e1 e2 src ty Eq; unfold eval_runtime_view_cast; rewrite (lookup_runtime_view_ext _ _ _ Eq); reflexivity. Qed.

Lemma eval_runtime_view_subview_ext : forall iw e1 e2 src os ns ss ty,
  env_equiv e1 e2 ->
  eval_runtime_view_subview iw e1 src os ns ss ty = eval_runtime_view_subview iw e2 src os ns ss ty.
Proof.
  intros iw e1 e2 src os ns ss ty Eq; unfold eval_runtime_view_subview.
  rewrite (lookup_runtime_view_ext _ _ _ Eq),
    (resolve_index_operands_ext iw os _ _ Eq),
    (resolve_index_operands_ext iw ns _ _ Eq),
    (resolve_index_operands_ext iw ss _ _ Eq); reflexivity.
Qed.

Lemma bind_fresh_ext : forall e1 e2 id v local,
  env_equiv e1 e2 -> bind_fresh e1 id v = Returned local ->
  exists after, bind_fresh e2 id v = Returned after /\ env_equiv local after.
Proof.
  intros e1 e2 id v local Eq Bind; unfold bind_fresh in Bind |- *.
  rewrite <- (Eq id); destruct (e1 id); [discriminate|].
  inversion Bind; subst; eexists; split; [reflexivity|].
  intros x; destruct (Nat.eqb x id); [reflexivity | apply Eq].
Qed.

Lemma bind_runtime_values_ext : forall ids e1 e2 vs local,
  env_equiv e1 e2 -> bind_runtime_values e1 ids vs = Returned local ->
  exists after, bind_runtime_values e2 ids vs = Returned after /\ env_equiv local after.
Proof.
  induction ids as [|id rest IH]; intros e1 e2 [|v vs] local Eq Bind; cbn in Bind |- *; try discriminate.
  - inversion Bind; subst; exists e2; split; [reflexivity | exact Eq].
  - destruct (bind_fresh e1 id v) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Bind; try discriminate.
    destruct (bind_fresh_ext _ _ _ _ _ Eq H1) as [mid2 [H2 Eq2]].
    rewrite H2; cbn [bind_execution]; exact (IH _ _ _ _ Eq2 Bind).
Qed.

Lemma bind_binding_result_ext : forall e1 e2 id outcome memory local final,
  env_equiv e1 e2 -> bind_binding_result e1 id outcome memory = Returned (local, final) ->
  exists after, bind_binding_result e2 id outcome memory = Returned (after, final) /\ env_equiv local after.
Proof.
  intros e1 e2 id outcome memory local final Eq Run; unfold bind_binding_result in Run |- *.
  destruct outcome as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
  destruct (bind_fresh e1 id v) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
  inversion Run; subst.
  destruct (bind_fresh_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]].
  rewrite H2; cbn [bind_execution]; exists after; auto.
Qed.

Lemma eval_instruction_env_ext : forall iw cfg context fuel run1 run2 instr e1 e2 memory local final,
  (forall expected types body env1 env2 m out w,
    env_equiv env1 env2 -> run1 expected types body env1 m = Returned (out, w) ->
    run2 expected types body env2 m = Returned (out, w)) ->
  env_equiv e1 e2 ->
  eval_instruction_in_context iw cfg context fuel run1 instr e1 memory = Returned (local, final) ->
  exists after,
    eval_instruction_in_context iw cfg context fuel run2 instr e2 memory = Returned (after, final) /\
    env_equiv local after.
Proof.
  intros iw cfg context fuel run1 run2 instr e1 e2 memory local final Runners Eq Run.
  unfold eval_instruction_in_context in Run |- *.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
  destruct instr as [id op operands | id view indices | view value indices | id view dim |
    id src ty | id src os ns ss ty | id op operands | op operands | cond ids types yes no |
    lower upper step induction args initial ids types body | id op operands | name].
  - rewrite <- (lookup_scalars_ext _ _ _ Eq).
    destruct (lookup_scalars e1 operands) as [args|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_scalar iw op args) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (bind_fresh e1 id (ScalarBinding v)) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
    inversion Run; subst.
    destruct (bind_fresh_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]]; rewrite H2; cbn; exists after; auto.
  - rewrite <- (lookup_runtime_view_ext _ _ _ Eq).
    destruct (lookup_runtime_view e1 view) as [d|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    rewrite <- (lookup_scalars_ext _ _ _ Eq).
    destruct (lookup_scalars e1 indices) as [args|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (bind_fresh e1 id v) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
    inversion Run; subst.
    destruct (bind_fresh_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]]; rewrite H2; cbn; exists after; auto.
  - rewrite <- (lookup_runtime_view_ext _ _ _ Eq).
    destruct (lookup_runtime_view e1 view) as [d|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    rewrite <- (lookup_binding_ext _ _ _ Eq).
    destruct (lookup_binding e1 value) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    rewrite <- (lookup_scalars_ext _ _ _ Eq).
    destruct (lookup_scalars e1 indices) as [args|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m'|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    inversion Run; subst; exists e2; auto.
  - rewrite <- (lookup_runtime_view_ext _ _ _ Eq).
    destruct (lookup_runtime_view e1 view) as [d|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    rewrite <- (lookup_scalar_ext _ _ _ Eq).
    destruct (lookup_scalar e1 dim) as [dv|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_runtime_memref_dim iw d dv) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (bind_fresh e1 id (ScalarBinding v)) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
    inversion Run; subst.
    destruct (bind_fresh_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]]; rewrite H2; cbn; exists after; auto.
  - rewrite <- (eval_runtime_view_cast_ext iw _ _ src ty Eq).
    exact (bind_binding_result_ext _ _ _ _ _ _ _ Eq Run).
  - rewrite <- (eval_runtime_view_subview_ext iw _ _ src os ns ss ty Eq).
    exact (bind_binding_result_ext _ _ _ _ _ _ _ Eq Run).
  - destruct context as [ctx | l c]; [discriminate|].
    rewrite <- (lookup_scalars_ext _ _ _ Eq).
    destruct (lookup_scalars e1 operands) as [args|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_gpu_identity iw l c op args) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (bind_fresh e1 id (ScalarBinding v)) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
    inversion Run; subst.
    destruct (bind_fresh_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]]; rewrite H2; cbn; exists after; auto.
  - discriminate.
  - rewrite <- (lookup_scalar_ext _ _ _ Eq).
    destruct (lookup_scalar e1 cond) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Run |- *.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (bits =? 0); unfold check_typed_region_result in Run |- *.
    + destruct (run1 YieldExit types no e1 memory) as [[vs w]|r| |r|r] eqn:Br; cbn [bind_execution] in Run; try discriminate.
      rewrite (Runners _ _ _ _ _ _ _ _ Eq Br); cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in Run |- *; [|discriminate].
      destruct (bind_runtime_values e1 ids vs) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
      inversion Run; subst.
      destruct (bind_runtime_values_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]]; rewrite H2; cbn; exists after; auto.
    + destruct (run1 YieldExit types yes e1 memory) as [[vs w]|r| |r|r] eqn:Br; cbn [bind_execution] in Run; try discriminate.
      rewrite (Runners _ _ _ _ _ _ _ _ Eq Br); cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in Run |- *; [|discriminate].
      destruct (bind_runtime_values e1 ids vs) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
      inversion Run; subst.
      destruct (bind_runtime_values_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]]; rewrite H2; cbn; exists after; auto.
  - rewrite <- (lookup_scalar_ext _ _ lower Eq).
    destruct (lookup_scalar e1 lower) as [lo|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    rewrite <- (lookup_scalar_ext _ _ upper Eq).
    destruct (lookup_scalar e1 upper) as [hi|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    rewrite <- (lookup_scalar_ext _ _ step Eq).
    destruct (lookup_scalar e1 step) as [delta|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    rewrite <- (lookup_bindings_ext _ _ _ Eq).
    destruct (lookup_bindings e1 initial) as [values|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (Nat.eqb (Datatypes.length args) (Datatypes.length types) && Nat.eqb (Datatypes.length ids) (Datatypes.length types)); [|discriminate].
    unfold bind_instruction_results in Run |- *.
    match type of Run with
    | context [eval_runtime_for fuel iw types ?b1 lo hi delta values memory] =>
      match goal with
      | |- context [eval_runtime_for fuel iw types ?b2 lo hi delta values memory] =>
        destruct (eval_runtime_for fuel iw types b1 lo hi delta values memory) as [[out state]|r| |r|r] eqn:Ef;
        cbn [bind_execution] in Run; try discriminate;
        assert (Htr : eval_runtime_for fuel iw types b2 lo hi delta values memory = Returned (out, state) /\ True)
        by (eapply eval_runtime_for_transport with (P := fun _ => True); [|exact I|exact Ef];
            intros iv carried curr next st _ Ebody; cbn beta in Ebody |- *;
            destruct (bind_runtime_values e1 (induction :: args) (ScalarBinding (make_bits iw Index iv) :: carried))
              as [loc1|r| |r|r] eqn:Hb; cbn [bind_execution] in Ebody; try discriminate;
            destruct (bind_runtime_values_ext _ _ _ _ _ Eq Hb) as [loc2 [Hb2 Eq2]];
            rewrite Hb2; cbn [bind_execution]; split; [eapply Runners; eassumption | exact I])
      end
    end.
    destruct Htr as [Ef2 _].
    destruct (bind_runtime_values e1 ids out) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
    inversion Run; subst.
    destruct (bind_runtime_values_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]].
    exists after; rewrite Ef2; cbn [bind_execution]; rewrite H2; cbn [bind_execution]; auto.
  - rewrite <- (lookup_bindings_ext _ _ _ Eq).
    destruct (lookup_bindings e1 operands) as [args|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_floating_in _ iw op args) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (bind_fresh e1 id v) as [mid|r| |r|r] eqn:H1; cbn [bind_execution] in Run; try discriminate.
    inversion Run; subst.
    destruct (bind_fresh_ext _ _ _ _ _ Eq H1) as [after [H2 Eq2]]; rewrite H2; cbn; exists after; auto.
  - discriminate.
Qed.

Theorem eval_region_env_ext : forall fuel iw cfg context expected types region e1 e2 memory out final,
  env_equiv e1 e2 ->
  eval_region_in_context fuel iw cfg context expected types region e1 memory = Returned (out, final) ->
  eval_region_in_context fuel iw cfg context expected types region e2 memory = Returned (out, final).
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types region e1 e2 memory out final Eq Run;
    cbn [eval_region_in_context] in Run |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
  destruct region as [kind ids | instr following].
  - destruct (exit_eqb kind expected); [|discriminate].
    rewrite <- (lookup_bindings_ext _ _ _ Eq); exact Run.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instr e1 memory)
      as [[local mid]|r| |r|r] eqn:Step; cbn [bind_execution] in Run; try discriminate.
    destruct (eval_instruction_env_ext iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      instr e1 e2 memory local mid
      (fun e ts b ev1 ev2 m o w Hq Hr => IH iw cfg context e ts b ev1 ev2 m o w Hq Hr)
      Eq Step) as [after [Step2 Eq2]].
    rewrite Step2; cbn [bind_execution]; exact (IH iw cfg context expected types following local after mid out final Eq2 Run).
Qed.

(** ** Every completed structured region preserves [memory_initialized_extension]. *)

Lemma runtime_store_initialized_extension : forall iw cfg ctx memory binding args value final,
  eval_runtime_memref_store iw cfg ctx memory binding args value = Returned final ->
  memory_initialized_extension memory final.
Proof.
  intros iw cfg ctx memory binding args value final Run.
  rewrite runtime_store_erasure_equation in Run.
  destruct (runtime_view_check binding); [|discriminate].
  destruct (runtime_view_layout binding) as [view|]; [|discriminate].
  destruct (runtime_store_value binding value) as [scalar|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
  eapply memref_store_initialized_extension; exact Run.
Qed.

Lemma run_typed_for_initialized_extension : forall A fuel iw (check : list A -> bool) (body : typed_loop_body A)
    index upper step values memory out final,
  (forall i carried m next w, body i carried m = Returned (next, w) -> memory_initialized_extension m w) ->
  run_typed_for fuel iw check body index upper step values memory = Returned (out, final) ->
  memory_initialized_extension memory final.
Proof.
  intros A fuel; induction fuel as [|fuel IH]; intros iw check body index upper step values memory out final Step Run;
    cbn [run_typed_for] in Run; destruct (index <? upper); try discriminate;
    try (inversion Run; subst; apply memory_initialized_extension_refl).
  destruct (signed_index_rangeb iw (index + step)); [|discriminate].
  unfold check_typed_region_result in Run.
  destruct (body index values memory) as [[next mid]|r| |r|r] eqn:Hbody; cbn [bind_execution] in Run; try discriminate.
  destruct (check next); cbn [bind_execution] in Run; [|discriminate].
  eapply memory_initialized_extension_trans; [exact (Step _ _ _ _ _ Hbody) | exact (IH _ _ _ _ _ _ _ _ _ _ Step Run)].
Qed.

Lemma instruction_initialized_extension : forall iw cfg context fuel run instr env memory local final,
  (forall expected types body e m out w,
    run expected types body e m = Returned (out, w) -> memory_initialized_extension m w) ->
  eval_instruction_in_context iw cfg context fuel run instr env memory = Returned (local, final) ->
  memory_initialized_extension memory final.
Proof.
  intros iw cfg context fuel run instr env memory local final Runners Run.
  unfold eval_instruction_in_context in Run.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
  destruct instr; try discriminate.
  - destruct (lookup_scalars _ _); cbn in Run; try discriminate.
    destruct (eval_scalar _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view _ _); cbn in Run; try discriminate.
    destruct (lookup_scalars _ _); cbn in Run; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view _ _); cbn in Run; try discriminate.
    destruct (lookup_binding _ _); cbn in Run; try discriminate.
    destruct (lookup_scalars _ _); cbn in Run; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m'|r| |r|r] eqn:Hs; cbn in Run; try discriminate.
    inversion Run; subst; eapply runtime_store_initialized_extension; exact Hs.
  - destruct (lookup_runtime_view _ _); cbn in Run; try discriminate.
    destruct (lookup_scalar _ _); cbn in Run; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply memory_initialized_extension_refl.
  - pose proof (bind_binding_result_memory _ _ _ _ _ _ Run) as ->; apply memory_initialized_extension_refl.
  - pose proof (bind_binding_result_memory _ _ _ _ _ _ Run) as ->; apply memory_initialized_extension_refl.
  - destruct context; [discriminate|].
    destruct (lookup_scalars _ _); cbn in Run; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_scalar _ _) as [v|r| |r|r]; cbn in Run; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Run.
    destruct (scalar_arguments_check _ _ _); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (bits =? 0); unfold check_typed_region_result in Run;
    match type of Run with
    | context [run ?e ?t ?b ?ev ?m] =>
      destruct (run e t b ev m) as [[vs w]|r| |r|r] eqn:Hb; cbn [bind_execution] in Run; try discriminate;
      destruct (runtime_arguments_check _ _ vs); cbn [bind_execution] in Run; [|discriminate];
      destruct (bind_runtime_values _ _ vs); cbn [bind_execution] in Run; try discriminate;
      inversion Run; subst; exact (Runners _ _ _ _ _ _ _ Hb)
    end.
  - destruct (lookup_scalar _ _) as [lo_v|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_scalar _ _) as [hi_v|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_scalar _ _) as [st_v|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_bindings _ _) as [init_vs|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (Nat.eqb _ _ && Nat.eqb _ _); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Run.
    destruct (scalar_arguments_check _ _ _ && runtime_arguments_check _ _ _); [|discriminate].
    destruct lo_v, hi_v, st_v; try discriminate; destruct (0 <? signed_bits _ _ _); [|discriminate].
    match type of Run with
    | context [run_typed_for fuel iw ?ck ?cb ?lo ?hi ?st ?vs memory] =>
      destruct (run_typed_for fuel iw ck cb lo hi st vs memory) as [[out w]|r| |r|r] eqn:Hl;
      cbn [bind_execution] in Run; try discriminate;
      destruct (bind_runtime_values _ _ out); cbn [bind_execution] in Run; try discriminate;
      inversion Run; subst;
      eapply (run_typed_for_initialized_extension _ fuel iw ck cb lo hi st vs memory out final); [|exact Hl];
      intros iv carried m next w' Ebody; cbn beta in Ebody;
      destruct (bind_runtime_values _ _ _); cbn [bind_execution] in Ebody; try discriminate;
      exact (Runners _ _ _ _ _ _ _ Ebody)
    end.
  - destruct (lookup_bindings _ _); cbn in Run; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply memory_initialized_extension_refl.
Qed.

Theorem region_initialized_extension : forall fuel iw cfg context expected types region env memory out final,
  eval_region_in_context fuel iw cfg context expected types region env memory = Returned (out, final) ->
  memory_initialized_extension memory final.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types region env memory out final Run;
    cbn [eval_region_in_context] in Run;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
  destruct region as [kind ids | instr following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in Run.
    destruct (lookup_bindings env ids) as [vals|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (runtime_arguments_check iw types vals); cbn [bind_execution] in Run; [|discriminate].
    inversion Run; subst; apply memory_initialized_extension_refl.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instr env memory)
      as [[local mid]|r| |r|r] eqn:Step; cbn [bind_execution] in Run; try discriminate.
    eapply memory_initialized_extension_trans.
    + eapply instruction_initialized_extension; [intros; eapply IH; eassumption | exact Step].
    + exact (IH iw cfg context expected types following local mid out final Run).
Qed.

(** ** Replacement paths recursing through enclosing void [ForInstruction]s. *)

Lemma void_for_equiv_joint : forall first_fuel second_fuel iw (first second : typed_loop_body runtime_binding)
    lower upper step index m1 m2 out final other last (invariant : byte_memory -> Prop),
  0 < step -> lower <= index ->
  invariant m1 -> byte_memory_equiv m1 m2 ->
  (forall i current next written,
    i >= lower -> i < upper -> invariant current ->
    first i [] current = Returned (next, written) ->
    next = [] /\ invariant written) ->
  (forall i current out1 w1 out2 w2,
    i >= lower -> i < upper -> invariant current ->
    first i [] current = Returned (out1, w1) ->
    second i [] current = Returned (out2, w2) ->
    out1 = out2 /\ byte_memory_equiv w1 w2) ->
  (forall i m n out2 w2,
    byte_memory_equiv m n ->
    second i [] m = Returned (out2, w2) ->
    exists w2', second i [] n = Returned (out2, w2') /\ byte_memory_equiv w2 w2') ->
  run_runtime_for first_fuel iw [] first index upper step [] m1 = Returned (out, final) ->
  run_runtime_for second_fuel iw [] second index upper step [] m2 = Returned (other, last) ->
  out = other /\ byte_memory_equiv final last.
Proof.
  intros first_fuel; induction first_fuel as [|first_fuel IH];
    intros second_fuel iw first second lower upper step index m1 m2 out final other last invariant
      Pos Low Inv Equiv Preserve Bodies Transport First Second;
    unfold run_runtime_for in First, Second; destruct (index <? upper) eqn:Active.
  - cbn [run_typed_for] in First; rewrite Active in First; discriminate.
  - rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) 0 iw first index upper step [] m1 (proj1 (Z.ltb_ge _ _) Active)) in First.
    rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) second_fuel iw second index upper step [] m2 (proj1 (Z.ltb_ge _ _) Active)) in Second.
    inversion First; inversion Second; subst; split; [reflexivity | exact Equiv].
  - destruct second_fuel as [|second_fuel]; cbn [run_typed_for] in Second; rewrite Active in Second; [discriminate|].
    cbn [run_typed_for] in First; rewrite Active in First.
    destruct (signed_index_rangeb iw (index + step)); [|discriminate].
    unfold check_typed_region_result in First, Second.
    destruct (first index [] m1) as [[next1 w1]|r| |r|r] eqn:H1; cbn [bind_execution] in First; try discriminate.
    destruct (second index [] m2) as [[next2 w2]|r| |r|r] eqn:H2; cbn [bind_execution] in Second; try discriminate.
    destruct (Preserve index m1 next1 w1 ltac:(lia) (proj1 (Z.ltb_lt _ _) Active) Inv H1) as [-> Inv1].
    destruct (Transport index m2 m1 next2 w2 (byte_memory_equiv_sym _ _ Equiv) H2) as [w2' [H2' Equiv2]].
    destruct (Bodies index m1 [] w1 next2 w2' ltac:(lia) (proj1 (Z.ltb_lt _ _) Active) Inv H1 H2') as [<- Equiv1].
    cbn [runtime_arguments_check bind_execution] in First, Second.
    eapply (IH second_fuel iw first second lower upper step (index + step) w1 w2 out final other last invariant);
      [exact Pos | lia | exact Inv1 | eapply byte_memory_equiv_trans; [exact Equiv1 | apply byte_memory_equiv_sym; exact Equiv2] |
       exact Preserve | exact Bodies | exact Transport | exact First | exact Second].
  - rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) (S first_fuel) iw first index upper step [] m1 (proj1 (Z.ltb_ge _ _) Active)) in First.
    rewrite (run_typed_for_zero_iterations runtime_binding (runtime_arguments_check iw []) second_fuel iw second index upper step [] m2 (proj1 (Z.ltb_ge _ _) Active)) in Second.
    inversion First; inversion Second; subst; split; [reflexivity | exact Equiv].
Qed.

Section NestedEquivPath.
Context (iw : index_width) (scope : thread_execution_context -> Prop)
  (parameters : list (nat * runtime_type)) (schema : input_contract_schema).

Definition equiv_void_loop facts lower upper step induction body candidate geometry localfacts
  (Geometry : check_mapped_loop_geometry iw facts lower upper step geometry = true)
  (Induction : admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) = Some localfacts)
  (nested : equiv_region_rewrite iw scope parameters schema YieldExit localfacts [] body candidate) :
  equiv_instruction_rewrite iw scope parameters schema facts
    (ForInstruction lower upper step induction [] [] [] [] body)
    (ForInstruction lower upper step induction [] [] [] [] candidate).
Proof.
  constructor.
  intros cfg context base env memory first_fuel second_fuel local final other last Scope Context Models Caller Init First Second.
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Geometry Models)
    as [lo [hi [Lo [Hi [Step [LoBits [HiBits [StepBits [Lower [LoBound [Upper [Positive Last]]]]]]]]]]]].
  destruct (actual_loop_runtime_result first_fuel iw cfg context lower upper step induction [] [] [] [] body env memory local final lo hi (geometry_step geometry) [] Context Lo Hi Step eq_refl First)
    as [left [Left BindLeft]].
  destruct (actual_loop_runtime_result second_fuel iw cfg context lower upper step induction [] [] [] [] candidate env memory other last lo hi (geometry_step geometry) [] Context Lo Hi Step eq_refl Second)
    as [right [Right BindRight]].
  rewrite (signed_nonnegative_index iw lo ltac:(lia)), (signed_nonnegative_index iw hi ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)) in Left, Right.
  assert (Entry : forall i, geometry_lower geometry <= i < hi ->
    exists bound, bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index i)] = Returned bound /\
      admission_environment_models iw cfg (execution_access_context context) base localfacts bound /\
      contract_environment iw parameters schema cfg bound).
  { intros i Range.
    assert (Valid : value_well_formed iw (Bits Index i)).
    { unfold value_well_formed; pose proof (index_half_modulus iw); lia. }
    assert (Value : admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) (ScalarBinding (make_bits iw Index i))).
    { exists i; unfold make_bits; rewrite (normalize_bits_small _ _ _ Valid); split; [reflexivity | split; [exact Valid | lia]]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Induction Models Value) as [bound [Bind Bound]].
    exists bound; split; [cbn [bind_runtime_values]; rewrite Bind; reflexivity|].
    split; [exact Bound|].
    eapply contract_environment_preserved; [exact Caller | eapply bind_fresh_preserves_existing; exact Bind]. }
  assert (Preserve : forall i current next written,
    i >= geometry_lower geometry -> i < hi -> memory_initialized_extension base current ->
    ordinary_terminal_loop_body first_fuel iw cfg context env induction [] [] body i [] current = Returned (next, written) ->
    next = [] /\ memory_initialized_extension base written).
  { intros i current next written Low High Initialized Run.
    unfold ordinary_terminal_loop_body in Run.
    destruct (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index i)]) as [bound|r| |r|r];
      cbn [bind_execution] in Run; try discriminate.
    split.
    - pose proof (eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Run) as Typed.
      destruct next; [reflexivity | discriminate].
    - eapply memory_initialized_extension_trans; [exact Initialized | eapply region_initialized_extension; exact Run]. }
  assert (Bodies : forall i current out1 w1 out2 w2,
    i >= geometry_lower geometry -> i < hi -> memory_initialized_extension base current ->
    ordinary_terminal_loop_body first_fuel iw cfg context env induction [] [] body i [] current = Returned (out1, w1) ->
    ordinary_terminal_loop_body second_fuel iw cfg context env induction [] [] candidate i [] current = Returned (out2, w2) ->
    out1 = out2 /\ byte_memory_equiv w1 w2).
  { intros i current out1 w1 out2 w2 Low High Initialized R1 R2.
    destruct (Entry i ltac:(lia)) as [bound [Bind [Bound BoundCaller]]].
    unfold ordinary_terminal_loop_body in R1, R2; rewrite Bind in R1, R2; cbn [bind_execution] in R1, R2.
    exact (equiv_region_joint _ _ _ _ _ _ _ _ _ nested cfg context base bound current first_fuel second_fuel out1 w1 out2 w2
      Scope Context Bound BoundCaller Initialized R1 R2). }
  assert (Transport : forall i m n out2 w2,
    byte_memory_equiv m n ->
    ordinary_terminal_loop_body second_fuel iw cfg context env induction [] [] candidate i [] m = Returned (out2, w2) ->
    exists w2', ordinary_terminal_loop_body second_fuel iw cfg context env induction [] [] candidate i [] n = Returned (out2, w2') /\
      byte_memory_equiv w2 w2').
  { intros i m n out2 w2 Equiv Run; unfold ordinary_terminal_loop_body in Run |- *.
    destruct (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index i)]) as [bound|r| |r|r];
      cbn [bind_execution] in Run |- *; try discriminate.
    exact (region_memory_equiv iw cfg context second_fuel YieldExit [] candidate bound m n out2 w2 Equiv Run). }
  destruct (void_for_equiv_joint first_fuel second_fuel iw _ _ (geometry_lower geometry) hi (geometry_step geometry)
    lo memory memory left final right last (memory_initialized_extension base)
    ltac:(lia) ltac:(lia) Init (byte_memory_equiv_refl _) Preserve Bodies Transport Left Right) as [Same MemEquiv].
  subst right; rewrite BindLeft in BindRight; injection BindRight as <-; split; [reflexivity | exact MemEquiv].
Defined.

Context (checker : forall facts instruction, option (contextual_instruction_admission iw scope facts instruction)).
Context (local : forall facts source candidate, option (equiv_instruction_rewrite iw scope parameters schema facts source candidate)).

Fixpoint certify_nested_equiv_replacement_path expected facts types (path : list nat) source candidate {struct source} :
  option (equiv_region_rewrite iw scope parameters schema expected facts types source candidate).
Proof.
  destruct source as [kind ids | instruction following]; [exact None|].
  destruct candidate as [kind ids | replaced next]; [exact None|].
  destruct path as [|position rest]; [exact None|].
  destruct position as [|position].
  - destruct rest as [|pos rest].
    + destruct (local facts instruction replaced) as [head|]; [|exact None].
      destruct (structured_region_eq_dec following next) as [<-|Different]; [|exact None].
      exact (Some (equiv_rewrite_then_same iw scope parameters schema expected facts types instruction replaced following head)).
    + destruct instruction as [result operation operands | result view indices | view value indices |
        result view dimension | result source ty | result source offsets sizes steps ty |
        result operation operands | operation operands | condition ids branchtypes yes no |
        lower upper step induction arguments initial results carriedtypes body | result operation operands | name].
      all: lazymatch goal with
           | |- option (equiv_region_rewrite _ _ _ _ _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _) _) => idtac
           | _ => exact None
           end.
      destruct arguments; [|exact None]; destruct initial; [|exact None];
        destruct results; [|exact None]; destruct carriedtypes; [|exact None].
      destruct replaced as [result operation operands | result view indices | view value indices |
        result view dimension | result source ty | result source offsets sizes steps ty |
        result operation operands | operation operands | condition ids branchtypes yes no |
        nextlower nextupper nextstep nextinduction nextarguments nextinitial nextresults nexttypes nextbody |
        result operation operands | name].
      all: lazymatch goal with
           | |- option (equiv_region_rewrite _ _ _ _ _ _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _)) => idtac
           | _ => exact None
           end.
      destruct (structured_instruction_eq_dec
        (ForInstruction lower upper step induction [] [] [] [] body)
        (ForInstruction nextlower nextupper nextstep nextinduction nextarguments nextinitial nextresults nexttypes body))
        as [Headers|Different]; [|exact None].
      injection Headers as <- <- <- <- <- <- <- <-.
      destruct (structured_region_eq_dec following next) as [<-|Different]; [|exact None].
      destruct (derive_loop_geometry facts lower upper step) as [geometry|]; [|exact None].
      destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Geometry; [|exact None].
      destruct (admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)))
        as [localfacts|] eqn:Induction; [|exact None].
      destruct (certify_nested_equiv_replacement_path YieldExit localfacts [] (pos :: rest) body nextbody)
        as [nested|]; [|exact None].
      exact (Some (equiv_rewrite_then_same iw scope parameters schema expected facts types _ _ following
        (equiv_void_loop facts lower upper step induction body nextbody geometry localfacts Geometry Induction nested))).
  - destruct (structured_instruction_eq_dec instruction replaced) as [<-|Different]; [|exact None].
    destruct (certify_precise_contextual_instruction iw scope checker facts instruction) as [checked|]; [|exact None].
    destruct (certify_nested_equiv_replacement_path expected (contextual_instruction_next _ _ _ _ checked) types (position :: rest) following next)
      as [tail|]; [|exact None].
    exact (Some (equiv_same_then_rewrite iw scope parameters schema expected facts types instruction following next checked tail)).
Defined.
End NestedEquivPath.

(** ** Parameterized-fuel strided nested interchange step and joint theorem. *)

Definition strided_trip_count (lo hi s : Z) : nat :=
  if lo <? hi then Z.to_nat ((hi - lo + s - 1) / s) else 0%nat.

Lemma strided_trip_count_zero : forall lo hi s,
  0 < s -> strided_trip_count lo hi s = 0%nat -> hi <= lo.
Proof.
  intros lo hi s S Zero; unfold strided_trip_count in Zero.
  destruct (lo <? hi) eqn:Lt; [|apply Z.ltb_ge; exact Lt].
  apply Z.ltb_lt in Lt.
  assert (DivPos : s / s <= (hi - lo + s - 1) / s) by (apply Z.div_le_mono; lia).
  rewrite Z.div_same in DivPos by lia; lia.
Qed.

Lemma strided_trip_count_succ : forall lo hi s n,
  0 < s -> strided_trip_count lo hi s = S n ->
  lo < hi /\ strided_trip_count (lo + s) hi s = n.
Proof.
  intros lo hi s n S Eq; unfold strided_trip_count in Eq |- *.
  destruct (lo <? hi) eqn:Lt; [|discriminate].
  apply Z.ltb_lt in Lt; split; [exact Lt|].
  destruct (lo + s <? hi) eqn:Lt2.
  - apply Z.ltb_lt in Lt2.
    assert (DivEq : (hi - (lo + s) + s - 1) / s = (hi - lo + s - 1) / s - 1).
    { replace (hi - (lo + s) + s - 1) with ((hi - lo + s - 1) + (-1) * s) by ring.
      rewrite Z.div_add by lia; ring. }
    assert (DivGe : s / s <= (hi - (lo + s) + s - 1) / s) by (apply Z.div_le_mono; lia).
    rewrite Z.div_same in DivGe by lia; lia.
  - apply Z.ltb_ge in Lt2.
    assert (Div1 : (hi - lo + s - 1) / s = 1).
    { symmetry; apply Z.div_unique_pos with (r := hi - lo - 1); lia. }
    lia.
Qed.

Lemma strided_trip_count_index_lt : forall lo hi s k,
  0 < s -> (k < strided_trip_count lo hi s)%nat -> lo + Z.of_nat k * s < hi.
Proof.
  intros lo hi s k S K; unfold strided_trip_count in K.
  destruct (lo <? hi) eqn:Lt; [|lia].
  apply Z.ltb_lt in Lt.
  assert (Klt : Z.of_nat k < (hi - lo + s - 1) / s) by lia.
  assert (MulLe : s * ((hi - lo + s - 1) / s) <= hi - lo + s - 1).
  { pose proof (Z.div_mod (hi - lo + s - 1) s ltac:(lia)) as Dm.
    pose proof (Z.mod_pos_bound (hi - lo + s - 1) s S) as Mb; lia. }
  assert (StepLe : s * (Z.of_nat k + 1) <= s * ((hi - lo + s - 1) / s)) by nia.
  nia.
Qed.

Lemma strided_trip_count_upper_bound : forall lo lo_min hi hi_max s,
  0 < s -> lo_min <= lo -> hi <= hi_max ->
  Z.of_nat (strided_trip_count lo hi s) <= (Z.max 0 (hi_max - lo_min) + s - 1) / s.
Proof.
  intros lo lo_min hi hi_max s S Lo Hi; unfold strided_trip_count.
  destruct (lo <? hi) eqn:Lt.
  - apply Z.ltb_lt in Lt.
    assert (Mono : (hi - lo + s - 1) / s <= (Z.max 0 (hi_max - lo_min) + s - 1) / s).
    { apply Z.div_le_mono; lia. }
    assert (Nonneg : 0 <= (hi - lo + s - 1) / s) by (apply Z.div_pos; lia).
    lia.
  - assert (Nonneg : 0 <= (Z.max 0 (hi_max - lo_min) + s - 1) / s) by (apply Z.div_pos; lia).
    lia.
Qed.

Definition nested_interchange_env (env : runtime_environment)
    (outer inner : nat) (lo1 s1 lo2 s2 : Z) (p : nat * nat) : runtime_environment :=
  fun x =>
    if Nat.eqb x inner then Some (ScalarBinding (Bits Index (lo2 + Z.of_nat (snd p) * s2)))
    else if Nat.eqb x outer then Some (ScalarBinding (Bits Index (lo1 + Z.of_nat (fst p) * s1)))
    else env x.

Definition nested_interchange_step (fuel : nat) iw cfg context body env
    outer inner lo1 s1 lo2 s2 rows width (p : nat * nat) (m : byte_memory)
    : execution_outcome byte_memory :=
  if interchange_guard env outer inner rows width p then
    bind_execution
      (eval_region_in_context fuel iw cfg context YieldExit [] body
        (nested_interchange_env env outer inner lo1 s1 lo2 s2 p) m)
      (fun '(_, next) => Returned next)
  else Unsupported "iteration outside the checked nest"%string.

Lemma nested_interchange_body_step :
  forall F iw cfg context body env outer inner lo1 s1 lo2 s2 rows width i j env' f memory out final,
    (f <= F)%nat ->
    interchange_guard env outer inner rows width (i, j) = true ->
    env_equiv env' (nested_interchange_env env outer inner lo1 s1 lo2 s2 (i, j)) ->
    eval_region_in_context f iw cfg context YieldExit [] body env' memory = Returned (out, final) ->
    out = [] /\ nested_interchange_step F iw cfg context body env outer inner lo1 s1 lo2 s2 rows width (i, j) memory = Returned final.
Proof.
  intros F iw cfg context body env outer inner lo1 s1 lo2 s2 rows width i j env' f memory out final
    Fuel Guard Agree Run.
  assert (Out : out = []).
  { pose proof (eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Run) as Typed.
    destruct out; [reflexivity | discriminate]. }
  subst out; split; [reflexivity|].
  unfold nested_interchange_step; rewrite Guard.
  pose proof (eval_region_env_ext f iw cfg context YieldExit [] body env'
    (nested_interchange_env env outer inner lo1 s1 lo2 s2 (i, j)) memory [] final Agree Run) as Moved.
  rewrite (structured_region_budget_transport f F iw cfg context YieldExit [] body
    (nested_interchange_env env outer inner lo1 s1 lo2 s2 (i, j)) memory [] final Fuel Moved).
  reflexivity.
Qed.

Theorem run_typed_for_strided_iterations :
  forall A (check : list A -> bool) (body : typed_loop_body A)
    (step_fn : nat -> byte_memory -> execution_outcome byte_memory)
    n fuel iw lo hi s start memory out final,
    check [] = true ->
    0 < s ->
    n = strided_trip_count (lo + Z.of_nat start * s) hi s ->
    (forall k values current next written,
      (start <= k < start + n)%nat ->
      body (lo + Z.of_nat k * s) values current = Returned (next, written) ->
      values = [] ->
      next = [] /\ step_fn k current = Returned written) ->
    run_typed_for fuel iw check body (lo + Z.of_nat start * s) hi s [] memory = Returned (out, final) ->
    out = [] /\ run_iterations step_fn (seq start n) memory = Returned final.
Proof.
  intros A check body step_fn n; induction n as [|n IH];
    intros fuel iw lo hi s start memory out final Empty StepPos Trip Bodies Run.
  - pose proof (strided_trip_count_zero _ _ _ StepPos (eq_sym Trip)) as Done.
    rewrite run_typed_for_zero_iterations in Run by exact Done.
    inversion Run; subst; split; reflexivity.
  - destruct (strided_trip_count_succ _ _ _ _ StepPos (eq_sym Trip)) as [Active NextTrip].
    destruct fuel as [|fuel]; cbn [run_typed_for] in Run;
      rewrite (proj2 (Z.ltb_lt _ _) Active) in Run; [discriminate|].
    destruct (signed_index_rangeb iw (lo + Z.of_nat start * s + s)); [|discriminate].
    unfold check_typed_region_result in Run.
    destruct (body (lo + Z.of_nat start * s) [] memory) as [[next mid]|r| |r|r] eqn:Head;
      cbn [bind_execution] in Run; try discriminate.
    destruct (Bodies start [] memory next mid ltac:(lia) Head eq_refl) as [Next Step]; subst next.
    rewrite Empty in Run; cbn [bind_execution] in Run.
    replace (lo + Z.of_nat start * s + s) with (lo + Z.of_nat (S start) * s) in Run, NextTrip by lia.
    destruct (IH fuel iw lo hi s (S start) mid out final Empty StepPos (eq_sym NextTrip)
      (fun k values current next written Range Body Values =>
        Bodies k values current next written ltac:(lia) Body Values) Run) as [Out Rest].
    split; [exact Out|]; cbn [seq run_iterations]; rewrite Step; cbn [bind_execution]; exact Rest.
Qed.

Lemma actual_loop_yield_runtime_result_bounded :
  forall fuel iw cfg context lower upper stride induction arguments initial results types body env memory out final
    lower_bits upper_bits stride_bits values,
    check_execution_context iw context = Returned tt ->
    env lower = Some (ScalarBinding (Bits Index lower_bits)) ->
    env upper = Some (ScalarBinding (Bits Index upper_bits)) ->
    env stride = Some (ScalarBinding (Bits Index stride_bits)) ->
    lookup_bindings env initial = Returned values ->
    eval_region_in_context fuel iw cfg context YieldExit types
      (RegionDo (ForInstruction lower upper stride induction arguments initial results types body) (RegionEnd YieldExit results))
      env memory = Returned (out, final) ->
    exists remaining,
      (remaining <= fuel)%nat /\
      run_runtime_for remaining iw types (ordinary_terminal_loop_body remaining iw cfg context env induction arguments types body)
        (signed_bits iw Index lower_bits) (signed_bits iw Index upper_bits) (signed_bits iw Index stride_bits) values memory = Returned (out, final).
Proof.
  intros [|fuel] iw cfg context lower upper stride induction arguments initial results types body env memory out final
    lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Run;
    cbn [eval_region_in_context] in Run; rewrite Context in Run; cbn [bind_execution] in Run; try discriminate.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (ForInstruction lower upper stride induction arguments initial results types body) env memory)
    as [[local middle]|r| |r|r] eqn:Instruction; cbn [bind_execution] in Run; try discriminate.
  destruct (actual_loop_runtime_result fuel iw cfg context lower upper stride induction arguments initial results types body
    env memory local middle lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Instruction)
    as [returned [Loop Bind]].
  pose proof (successful_runtime_results_readback _ _ _ _ Bind) as Lookup.
  destruct fuel as [|fuel]; cbn [eval_region_in_context] in Run; rewrite Context in Run; cbn [bind_execution] in Run; try discriminate.
  unfold check_runtime_region_result, check_typed_region_result in Run; cbn [exit_eqb] in Run; rewrite Lookup in Run; cbn [bind_execution] in Run.
  destruct (runtime_arguments_check iw types returned); cbn [bind_execution] in Run; [|discriminate].
  inversion Run; subst out middle; exists (S fuel); split; [lia | exact Loop].
Qed.

Lemma nested_loop_core :
  forall iw cfg context remaining env induction region memory out final (lo hi s : Z)
    (run : nat -> byte_memory -> execution_outcome byte_memory),
    0 <= lo < scalar_half iw Index ->
    0 <= hi < scalar_half iw Index ->
    0 < s < scalar_half iw Index ->
    (forall k current next written local,
      (k < strided_trip_count lo hi s)%nat ->
      bind_fresh env induction (ScalarBinding (Bits Index (lo + Z.of_nat k * s))) = Returned local ->
      eval_region_in_context remaining iw cfg context YieldExit [] region local current = Returned (next, written) ->
      next = [] /\ run k current = Returned written) ->
    run_runtime_for remaining iw [] (ordinary_terminal_loop_body remaining iw cfg context env induction [] [] region)
      (signed_bits iw Index lo) (signed_bits iw Index hi) (signed_bits iw Index s) [] memory = Returned (out, final) ->
    run_iterations run (seq 0 (strided_trip_count lo hi s)) memory = Returned final.
Proof.
  intros iw cfg context remaining env induction region memory out final lo hi s run Lo Hi S Bodies Loop.
  rewrite (signed_nonnegative_index iw lo Lo), (signed_nonnegative_index iw hi Hi),
    (signed_nonnegative_index iw s ltac:(lia)) in Loop.
  replace lo with (lo + Z.of_nat 0 * s) in Loop at 1 by ring.
  destruct (run_typed_for_strided_iterations runtime_binding (runtime_arguments_check iw [])
    (ordinary_terminal_loop_body remaining iw cfg context env induction [] [] region)
    run (strided_trip_count lo hi s) remaining iw lo hi s 0 memory out final eq_refl ltac:(lia)
    ltac:(replace (lo + Z.of_nat 0 * s) with lo by ring; reflexivity)) as [_ Done]; [|exact Loop|exact Done].
  intros k values current next written K Body Values; subst values.
  unfold ordinary_terminal_loop_body in Body.
  assert (ValLt : lo + Z.of_nat k * s < hi) by (apply strided_trip_count_index_lt; lia).
  assert (ValEq : make_bits iw Index (lo + Z.of_nat k * s) = Bits Index (lo + Z.of_nat k * s)).
  { unfold make_bits; rewrite normalize_bits_small; [reflexivity | pose proof (index_half_modulus iw); nia]. }
  rewrite ValEq in Body.
  destruct (bind_runtime_values env [induction] [ScalarBinding (Bits Index (lo + Z.of_nat k * s))])
    as [local|r| |r|r] eqn:Bind; cbn [bind_execution] in Body; try discriminate.
  apply coalesce_single_binding in Bind; destruct Bind as [_ Bind].
  exact (Bodies k current next written local ltac:(lia) Bind Body).
Qed.

Lemma nested_loop_iterations :
  forall iw cfg context fuel env induction lower upper step region memory out final (lo hi s : Z)
    (run : nat -> byte_memory -> execution_outcome byte_memory),
    check_execution_context iw context = Returned tt ->
    env lower = Some (ScalarBinding (Bits Index lo)) ->
    env upper = Some (ScalarBinding (Bits Index hi)) ->
    env step = Some (ScalarBinding (Bits Index s)) ->
    0 <= lo < scalar_half iw Index ->
    0 <= hi < scalar_half iw Index ->
    0 < s < scalar_half iw Index ->
    (forall k f current next written local,
      (f <= fuel)%nat -> (k < strided_trip_count lo hi s)%nat ->
      bind_fresh env induction (ScalarBinding (Bits Index (lo + Z.of_nat k * s))) = Returned local ->
      eval_region_in_context f iw cfg context YieldExit [] region local current = Returned (next, written) ->
      next = [] /\ run k current = Returned written) ->
    eval_region_in_context fuel iw cfg context YieldExit []
      (RegionDo (ForInstruction lower upper step induction [] [] [] [] region) (RegionEnd YieldExit []))
      env memory = Returned (out, final) ->
    run_iterations run (seq 0 (strided_trip_count lo hi s)) memory = Returned final.
Proof.
  intros iw cfg context fuel env induction lower upper step region memory out final lo hi s run
    Context Lower Upper Step Lo Hi S Bodies Run.
  destruct (actual_loop_yield_runtime_result_bounded fuel iw cfg context lower upper step induction [] [] [] []
    region env memory out final lo hi s [] Context Lower Upper Step eq_refl Run) as [remaining [Le Loop]].
  eapply nested_loop_core; [exact Lo | exact Hi | exact S | | exact Loop].
  intros k current next written local K Bind Body.
  exact (Bodies k remaining current next written local Le K Bind Body).
Qed.

Lemma nested_instruction_iterations :
  forall iw cfg context fuel env induction lower upper step region memory local final (lo hi s : Z)
    (run : nat -> byte_memory -> execution_outcome byte_memory),
    check_execution_context iw context = Returned tt ->
    env lower = Some (ScalarBinding (Bits Index lo)) ->
    env upper = Some (ScalarBinding (Bits Index hi)) ->
    env step = Some (ScalarBinding (Bits Index s)) ->
    0 <= lo < scalar_half iw Index ->
    0 <= hi < scalar_half iw Index ->
    0 < s < scalar_half iw Index ->
    (forall k f current next written local,
      (f <= fuel)%nat -> (k < strided_trip_count lo hi s)%nat ->
      bind_fresh env induction (ScalarBinding (Bits Index (lo + Z.of_nat k * s))) = Returned local ->
      eval_region_in_context f iw cfg context YieldExit [] region local current = Returned (next, written) ->
      next = [] /\ run k current = Returned written) ->
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lower upper step induction [] [] [] [] region) env memory = Returned (local, final) ->
    local = env /\ run_iterations run (seq 0 (strided_trip_count lo hi s)) memory = Returned final.
Proof.
  intros iw cfg context fuel env induction lower upper step region memory local final lo hi s run
    Context Lower Upper Step Lo Hi S Bodies Run.
  destruct (actual_loop_runtime_result fuel iw cfg context lower upper step induction [] [] [] []
    region env memory local final lo hi s [] Context Lower Upper Step eq_refl Run) as [returned [Loop Bind]].
  apply coalesce_empty_binding in Bind; destruct Bind as [-> ->].
  split; [reflexivity|].
  eapply nested_loop_core; [exact Lo | exact Hi | exact S | | exact Loop].
  intros k current next written loc K Bnd Body.
  exact (Bodies k fuel current next written loc (Nat.le_refl _) K Bnd Body).
Qed.

Theorem nested_instruction_pairs :
  forall iw cfg context fuel env first second lower upper step inner_lower inner_upper inner_step
    body memory local final lo1 hi1 s1 lo2 hi2 s2
    (run : nat * nat -> byte_memory -> execution_outcome byte_memory),
    check_execution_context iw context = Returned tt ->
    env lower = Some (ScalarBinding (Bits Index lo1)) ->
    env upper = Some (ScalarBinding (Bits Index hi1)) ->
    env step = Some (ScalarBinding (Bits Index s1)) ->
    env inner_lower = Some (ScalarBinding (Bits Index lo2)) ->
    env inner_upper = Some (ScalarBinding (Bits Index hi2)) ->
    env inner_step = Some (ScalarBinding (Bits Index s2)) ->
    0 <= lo1 < scalar_half iw Index -> 0 <= hi1 < scalar_half iw Index -> 0 < s1 < scalar_half iw Index ->
    0 <= lo2 < scalar_half iw Index -> 0 <= hi2 < scalar_half iw Index -> 0 < s2 < scalar_half iw Index ->
    (forall k l f current next written after,
      (f <= fuel)%nat ->
      (k < strided_trip_count lo1 hi1 s1)%nat ->
      (l < strided_trip_count lo2 hi2 s2)%nat ->
      first <> second -> env first = None -> env second = None ->
      (forall x, after x =
        if Nat.eqb x second then Some (ScalarBinding (Bits Index (lo2 + Z.of_nat l * s2)))
        else if Nat.eqb x first then Some (ScalarBinding (Bits Index (lo1 + Z.of_nat k * s1)))
        else env x) ->
      eval_region_in_context f iw cfg context YieldExit [] body after current = Returned (next, written) ->
      next = [] /\ run (k, l) current = Returned written) ->
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lower upper step first [] [] [] []
        (RegionDo (ForInstruction inner_lower inner_upper inner_step second [] [] [] [] body) (RegionEnd YieldExit [])))
      env memory = Returned (local, final) ->
    local = env /\
    run_iterations run (row_major_pairs (strided_trip_count lo1 hi1 s1) (strided_trip_count lo2 hi2 s2)) memory = Returned final.
Proof.
  intros iw cfg context fuel env first second lower upper step inner_lower inner_upper inner_step
    body memory local final lo1 hi1 s1 lo2 hi2 s2 run
    Context Lower Upper Step InnerLower InnerUpper InnerStep Lo1 Hi1 S1 Lo2 Hi2 S2 Bodies Run.
  pose (row := fun (k : nat) (current : byte_memory) =>
    run_iterations run (map (fun l => (k, l)) (seq 0 (strided_trip_count lo2 hi2 s2))) current).
  destruct (nested_instruction_iterations iw cfg context fuel env first lower upper step
    (RegionDo (ForInstruction inner_lower inner_upper inner_step second [] [] [] [] body) (RegionEnd YieldExit []))
    memory local final lo1 hi1 s1 row Context Lower Upper Step Lo1 Hi1 S1) as [Local Rows]; [|exact Run|].
  { intros k f current next written outer_env Fle K OuterBind OuterRun.
    assert (Preserve : forall x v, env x = Some v -> outer_env x = Some v)
      by (intros; eapply bind_fresh_preserves_existing; eassumption).
    split; [eapply yield_only_region_void; eassumption|].
    unfold row; rewrite run_iterations_map.
    eapply nested_loop_iterations;
      [exact Context | apply Preserve; exact InnerLower | apply Preserve; exact InnerUpper |
       apply Preserve; exact InnerStep | exact Lo2 | exact Hi2 | exact S2 | | exact OuterRun].
    intros l g state after changed inner_env Gle L InnerBind InnerRun.
    destruct (interchange_two_bindings _ _ _ _ _ _ _ OuterBind InnerBind)
      as [Distinct [FirstFresh [SecondFresh Agree]]].
    exact (Bodies k l g state after changed inner_env ltac:(lia) K L Distinct FirstFresh SecondFresh Agree InnerRun). }
  split; [exact Local|].
  clear Run.
  unfold row_major_pairs; revert memory Rows; generalize (seq 0 (strided_trip_count lo1 hi1 s1)) as order.
  induction order as [|k order IH]; intros memory Iterations;
    cbn [flat_map run_iterations] in Iterations |- *; [exact Iterations|].
  rewrite run_iterations_app.
  destruct (row k memory) as [mid|r| |r|r] eqn:Row; cbn [bind_execution] in Iterations; try discriminate.
  unfold row in Row; rewrite Row; cbn [bind_execution]; exact (IH mid Iterations).
Qed.

Theorem nested_interchange_instruction_joint :
  forall iw cfg context source_fuel target_fuel lower upper step outer
    inner_lower inner_upper inner_step inner body env memory
    lo1 hi1 s1 lo2 hi2 s2 reads writes source_local source_memory target_local target_memory,
    check_execution_context iw context = Returned tt ->
    env lower = Some (ScalarBinding (Bits Index lo1)) ->
    env upper = Some (ScalarBinding (Bits Index hi1)) ->
    env step = Some (ScalarBinding (Bits Index s1)) ->
    env inner_lower = Some (ScalarBinding (Bits Index lo2)) ->
    env inner_upper = Some (ScalarBinding (Bits Index hi2)) ->
    env inner_step = Some (ScalarBinding (Bits Index s2)) ->
    0 <= lo1 < scalar_half iw Index -> 0 <= hi1 < scalar_half iw Index -> 0 < s1 < scalar_half iw Index ->
    0 <= lo2 < scalar_half iw Index -> 0 <= hi2 < scalar_half iw Index -> 0 < s2 < scalar_half iw Index ->
    (forall fuel,
      iteration_footprint_law
        (nested_interchange_step fuel iw cfg context body env outer inner lo1 s1 lo2 s2
          (strided_trip_count lo1 hi1 s1) (strided_trip_count lo2 hi2 s2))
        reads writes) ->
    iterations_independent reads writes
      (row_major_pairs (strided_trip_count lo1 hi1 s1) (strided_trip_count lo2 hi2 s2)) ->
    eval_instruction_in_context iw cfg context source_fuel (eval_region_in_context source_fuel iw cfg context)
      (ForInstruction lower upper step outer [] [] [] []
        (RegionDo (ForInstruction inner_lower inner_upper inner_step inner [] [] [] [] body) (RegionEnd YieldExit [])))
      env memory = Returned (source_local, source_memory) ->
    eval_instruction_in_context iw cfg context target_fuel (eval_region_in_context target_fuel iw cfg context)
      (ForInstruction inner_lower inner_upper inner_step inner [] [] [] []
        (RegionDo (ForInstruction lower upper step outer [] [] [] [] body) (RegionEnd YieldExit [])))
      env memory = Returned (target_local, target_memory) ->
    source_local = target_local /\ byte_memory_equiv source_memory target_memory.
Proof.
  intros iw cfg context source_fuel target_fuel lower upper step outer
    inner_lower inner_upper inner_step inner body env memory
    lo1 hi1 s1 lo2 hi2 s2 reads writes source_local source_memory target_local target_memory
    Context Lower Upper Step InnerLower InnerUpper InnerStep Lo1 Hi1 S1 Lo2 Hi2 S2 Law Independent Source Target.
  set (F := Nat.max source_fuel target_fuel).
  set (N1 := strided_trip_count lo1 hi1 s1).
  set (N2 := strided_trip_count lo2 hi2 s2).
  set (run := nested_interchange_step F iw cfg context body env outer inner lo1 s1 lo2 s2 N1 N2).
  destruct (nested_instruction_pairs iw cfg context source_fuel env outer inner lower upper step
    inner_lower inner_upper inner_step body memory source_local source_memory lo1 hi1 s1 lo2 hi2 s2 run
    Context Lower Upper Step InnerLower InnerUpper InnerStep Lo1 Hi1 S1 Lo2 Hi2 S2) as [SourceLocal SourceRun]; [|exact Source|].
  { intros k l f current next written after Fle K L Distinct OuterFresh InnerFresh Agree Body.
    eapply (nested_interchange_body_step F iw cfg context body env outer inner lo1 s1 lo2 s2 N1 N2 k l after f current next written);
      [lia | apply interchange_guard_spec; repeat split; auto | exact Agree | exact Body]. }
  destruct (nested_instruction_pairs iw cfg context target_fuel env inner outer inner_lower inner_upper inner_step
    lower upper step body memory target_local target_memory lo2 hi2 s2 lo1 hi1 s1 (fun q => run (snd q, fst q))
    Context InnerLower InnerUpper InnerStep Lower Upper Step Lo2 Hi2 S2 Lo1 Hi1 S1) as [TargetLocal TargetRun]; [|exact Target|].
  { intros k l f current next written after Fle K L Distinct InnerFresh OuterFresh Agree Body.
    eapply (nested_interchange_body_step F iw cfg context body env outer inner lo1 s1 lo2 s2 N1 N2 l k after f current next written);
      [lia | apply interchange_guard_spec; repeat split; auto | intros x | exact Body].
    rewrite Agree; unfold nested_interchange_env; cbn [fst snd].
    destruct (Nat.eqb x outer) eqn:X, (Nat.eqb x inner) eqn:Y; auto.
    apply Nat.eqb_eq in X, Y; subst; contradiction. }
  rewrite row_major_swap, run_iterations_map in TargetRun.
  rewrite (run_iterations_ext _ _ run) in TargetRun by (intros [i j] m; reflexivity).
  destruct (run_iterations_permutation run reads writes (Law F) _ _ (row_column_permutation N1 N2)
    (row_major_nodup N1 N2) Independent memory source_memory SourceRun) as [other [Other Equiv]].
  unfold N1, N2 in Other; rewrite TargetRun in Other; injection Other as Same; subst other.
  split; [congruence | exact Equiv].
Qed.

(** ** Generalized affine indices with outer loop-invariant linear bases. *)

Record nested_affine_index := {
  na_bases : list (nat * Z);
  na_row : Z;
  na_col : Z;
  na_const : Z;
  na_span : Z
}.

Definition na_var_value (base_env : runtime_environment) (id : nat) : Z :=
  match base_env id with
  | Some (ScalarBinding (Bits Index v)) => v
  | _ => 0
  end.

Fixpoint na_bases_value (base_env : runtime_environment) (bs : list (nat * Z)) : Z :=
  match bs with
  | [] => 0
  | (k, v) :: rest => v * na_var_value base_env k + na_bases_value base_env rest
  end.

Definition na_value (base_env : runtime_environment) (e : nested_affine_index) (row col : Z) : Z :=
  na_bases_value base_env (na_bases e) + na_row e * row + na_col e * col + na_const e.

Definition na_literal (c : Z) : nested_affine_index :=
  {| na_bases := []; na_row := 0; na_col := 0; na_const := c; na_span := 0 |}.
Definition na_row_index : nested_affine_index :=
  {| na_bases := []; na_row := 1; na_col := 0; na_const := 0; na_span := 0 |}.
Definition na_col_index : nested_affine_index :=
  {| na_bases := []; na_row := 0; na_col := 1; na_const := 0; na_span := 0 |}.
Definition na_base_var (id : nat) : nested_affine_index :=
  {| na_bases := [(id, 1)]; na_row := 0; na_col := 0; na_const := 0; na_span := 0 |}.

Fixpoint na_bases_insert (id : nat) (c : Z) (bs : list (nat * Z)) : list (nat * Z) :=
  if c =? 0 then bs
  else match bs with
  | [] => [(id, c)]
  | (k, v) :: rest =>
    if Nat.ltb id k then (id, c) :: (k, v) :: rest
    else if Nat.eqb id k then
      if (c + v) =? 0 then rest else (k, c + v) :: rest
    else (k, v) :: na_bases_insert id c rest
  end.

Fixpoint na_bases_add (xs ys : list (nat * Z)) : list (nat * Z) :=
  match xs with
  | [] => ys
  | (k, v) :: rest => na_bases_insert k v (na_bases_add rest ys)
  end.

Definition na_bases_scale (factor : Z) (bs : list (nat * Z)) : list (nat * Z) :=
  if factor =? 0 then []
  else map (fun '(k, v) => (k, factor * v)) bs.

Definition na_bases_sub (xs ys : list (nat * Z)) : list (nat * Z) :=
  na_bases_add xs (na_bases_scale (-1) ys).

Lemma na_bases_value_insert : forall base_env id c bs,
  na_bases_value base_env (na_bases_insert id c bs) = c * na_var_value base_env id + na_bases_value base_env bs.
Proof.
  intros base_env id c bs; induction bs as [|[k v] rest IH]; cbn [na_bases_insert].
  - destruct (Z.eqb_spec c 0); [subst; cbn; ring | cbn; ring].
  - destruct (Z.eqb_spec c 0) as [->|Hc]; [cbn; ring|].
    destruct (Nat.ltb_spec id k); [cbn; ring|].
    destruct (Nat.eqb_spec id k) as [->|Hne].
    + destruct (Z.eqb_spec (c + v) 0) as [Hz|Hnz]; cbn; [nia | ring].
    + cbn; rewrite IH; ring.
Qed.

Lemma na_bases_value_add : forall base_env xs ys,
  na_bases_value base_env (na_bases_add xs ys) = na_bases_value base_env xs + na_bases_value base_env ys.
Proof.
  intros base_env xs; induction xs as [|[k v] rest IH]; intros ys; cbn; [ring|].
  rewrite na_bases_value_insert, IH; ring.
Qed.

Lemma na_bases_value_scale : forall base_env factor bs,
  na_bases_value base_env (na_bases_scale factor bs) = factor * na_bases_value base_env bs.
Proof.
  intros base_env factor bs; unfold na_bases_scale.
  destruct (Z.eqb_spec factor 0) as [->|_]; [cbn; ring|].
  induction bs as [|[k v] rest IH]; cbn; [ring | rewrite IH; ring].
Qed.

Lemma na_bases_value_sub : forall base_env xs ys,
  na_bases_value base_env (na_bases_sub xs ys) = na_bases_value base_env xs - na_bases_value base_env ys.
Proof.
  intros base_env xs ys; unfold na_bases_sub; rewrite na_bases_value_add, na_bases_value_scale; ring.
Qed.

Definition na_add (lhs rhs : nested_affine_index) : nested_affine_index :=
  {| na_bases := na_bases_add (na_bases lhs) (na_bases rhs);
     na_row := na_row lhs + na_row rhs;
     na_col := na_col lhs + na_col rhs;
     na_const := na_const lhs + na_const rhs;
     na_span := na_span lhs + na_span rhs |}.

Definition na_sub (lhs rhs : nested_affine_index) : nested_affine_index :=
  {| na_bases := na_bases_sub (na_bases lhs) (na_bases rhs);
     na_row := na_row lhs - na_row rhs;
     na_col := na_col lhs - na_col rhs;
     na_const := na_const lhs - na_const rhs - na_span rhs;
     na_span := na_span lhs + na_span rhs |}.

Definition na_scale (factor : Z) (e : nested_affine_index) : nested_affine_index :=
  if 0 <=? factor then
    {| na_bases := na_bases_scale factor (na_bases e);
       na_row := factor * na_row e;
       na_col := factor * na_col e;
       na_const := factor * na_const e;
       na_span := factor * na_span e |}
  else
    {| na_bases := na_bases_scale factor (na_bases e);
       na_row := factor * na_row e;
       na_col := factor * na_col e;
       na_const := factor * na_const e + factor * na_span e;
       na_span := (-factor) * na_span e |}.

Definition na_is_const (e : nested_affine_index) : bool :=
  match na_bases e with [] => true | _ => false end && (na_row e =? 0) && (na_col e =? 0) && (na_span e =? 0).

Definition na_mul (lhs rhs : nested_affine_index) : option nested_affine_index :=
  if na_is_const lhs then Some (na_scale (na_const lhs) rhs)
  else if na_is_const rhs then Some (na_scale (na_const rhs) lhs)
  else None.

Lemma na_value_add_off : forall base_env lhs rhs row col off1 off2,
  0 <= off1 <= na_span lhs -> 0 <= off2 <= na_span rhs ->
  exists off, 0 <= off <= na_span (na_add lhs rhs) /\
    na_value base_env (na_add lhs rhs) row col + off =
    (na_value base_env lhs row col + off1) + (na_value base_env rhs row col + off2).
Proof.
  intros base_env lhs rhs row col off1 off2 H1 H2.
  exists (off1 + off2); unfold na_value, na_add; cbn; rewrite na_bases_value_add; split; lia.
Qed.

Lemma na_value_sub_off : forall base_env lhs rhs row col off1 off2,
  0 <= off1 <= na_span lhs -> 0 <= off2 <= na_span rhs ->
  exists off, 0 <= off <= na_span (na_sub lhs rhs) /\
    na_value base_env (na_sub lhs rhs) row col + off =
    (na_value base_env lhs row col + off1) - (na_value base_env rhs row col + off2).
Proof.
  intros base_env lhs rhs row col off1 off2 H1 H2.
  exists (off1 + (na_span rhs - off2)); unfold na_value, na_sub; cbn; rewrite na_bases_value_sub; split; lia.
Qed.

Lemma na_value_scale_off : forall base_env factor e row col off1,
  0 <= off1 <= na_span e ->
  exists off, 0 <= off <= na_span (na_scale factor e) /\
    na_value base_env (na_scale factor e) row col + off =
    factor * (na_value base_env e row col + off1).
Proof.
  intros base_env factor e row col off1 H1; unfold na_scale.
  destruct (Z.leb_spec 0 factor).
  - exists (factor * off1); unfold na_value; cbn; rewrite na_bases_value_scale; split; nia.
  - exists ((-factor) * (na_span e - off1)); unfold na_value; cbn; rewrite na_bases_value_scale; split; nia.
Qed.

Lemma na_is_const_value : forall base_env e row col off,
  na_is_const e = true -> 0 <= off <= na_span e ->
  na_value base_env e row col + off = na_const e.
Proof.
  intros base_env e row col off Hc Ho; unfold na_is_const in Hc; rewrite !andb_true_iff in Hc.
  destruct Hc as [[[Hb Hr] Hcol] Hs]; apply Z.eqb_eq in Hr, Hcol, Hs.
  unfold na_value; destruct (na_bases e); [cbn; lia | discriminate].
Qed.

Lemma na_value_mul_off : forall base_env lhs rhs e row col off1 off2,
  na_mul lhs rhs = Some e ->
  0 <= off1 <= na_span lhs -> 0 <= off2 <= na_span rhs ->
  exists off, 0 <= off <= na_span e /\
    na_value base_env e row col + off =
    (na_value base_env lhs row col + off1) * (na_value base_env rhs row col + off2).
Proof.
  intros base_env lhs rhs e row col off1 off2 Mul H1 H2; unfold na_mul in Mul.
  destruct (na_is_const lhs) eqn:Hl.
  - injection Mul as <-; rewrite (na_is_const_value _ _ _ _ _ Hl H1).
    exact (na_value_scale_off base_env (na_const lhs) rhs row col off2 H2).
  - destruct (na_is_const rhs) eqn:Hr; [|discriminate].
    injection Mul as <-; rewrite (na_is_const_value _ _ _ _ _ Hr H2).
    destruct (na_value_scale_off base_env (na_const rhs) lhs row col off1 H1) as [off [Hoff Heq]].
    exists off; split; [exact Hoff | nia].
Qed.

Definition na_facts := list (nat * nested_affine_index).

Fixpoint na_lookup (afacts : na_facts) (id : nat) : option nested_affine_index :=
  match afacts with
  | [] => None
  | (k, e) :: rest => if Nat.eqb id k then Some e else na_lookup rest id
  end.

Lemma na_lookup_member : forall afacts id e,
  na_lookup afacts id = Some e -> In (id, e) afacts.
Proof.
  induction afacts as [|[k v] rest IH]; intros id e Eq; cbn in Eq; [discriminate|].
  destruct (Nat.eqb id k) eqn:Hk.
  - apply Nat.eqb_eq in Hk; injection Eq as <-; subst; left; reflexivity.
  - right; exact (IH _ _ Eq).
Qed.

Definition na_remove_ids (ids : list nat) (afacts : na_facts) : na_facts :=
  filter (fun '(k, _) => negb (existsb (Nat.eqb k) ids)) afacts.

Lemma na_remove_ids_incl : forall ids afacts p,
  In p (na_remove_ids ids afacts) -> In p afacts.
Proof.
  intros ids afacts p Hin; unfold na_remove_ids in Hin; apply filter_In in Hin; exact (proj1 Hin).
Qed.

Definition na_env_models iw (base_env : runtime_environment) (row col : Z)
    (afacts : na_facts) (env : runtime_environment) : Prop :=
  forall id e, In (id, e) afacts ->
    exists off, 0 <= off <= na_span e /\
      env id = Some (ScalarBinding (make_bits iw Index (na_value base_env e row col + off))).

Lemma na_env_models_preserved : forall iw base_env row col afacts env local,
  na_env_models iw base_env row col afacts env ->
  existing_bindings_preserved env local ->
  na_env_models iw base_env row col afacts local.
Proof.
  intros iw base_env row col afacts env local Mod Pres id e Hin.
  destruct (Mod id e Hin) as [off [Hoff Henv]]; exists off; split; [exact Hoff | apply Pres; exact Henv].
Qed.

Lemma na_env_models_remove : forall iw base_env row col ids afacts env,
  na_env_models iw base_env row col afacts env ->
  na_env_models iw base_env row col (na_remove_ids ids afacts) env.
Proof.
  intros iw base_env row col ids afacts env Mod id e Hin; apply Mod; eapply na_remove_ids_incl; exact Hin.
Qed.

Definition na_derive_binary (afacts : na_facts) (op : binary_opcode) (first second : nat) : option nested_affine_index :=
  match na_lookup afacts first, na_lookup afacts second with
  | Some lhs, Some rhs =>
    match op with
    | Add => Some (na_add lhs rhs)
    | Sub => Some (na_sub lhs rhs)
    | Mul => na_mul lhs rhs
    | _ => None
    end
  | _, _ => None
  end.

Definition na_derive_scalar (afacts : na_facts) (op : scalar_operation) (operands : list nat) : option nested_affine_index :=
  match scalar_result op with
  | Index =>
    match scalar_instruction op, operands with
    | Constant v, [] => Some (na_literal v)
    | Binary bin, [first; second] => na_derive_binary afacts bin first second
    | _, _ => None
    end
  | _ => None
  end.

Definition na_instruction_facts (afacts : na_facts) (instruction : structured_instruction) : na_facts :=
  match instruction with
  | ScalarInstruction result op operands =>
    match na_derive_scalar afacts op operands with
    | Some e => (result, e) :: na_remove_ids [result] afacts
    | None => na_remove_ids [result] afacts
    end
  | LoadInstruction result _ _
  | FloatingInstruction result _ _
  | DimInstruction result _ _
  | CastInstruction result _ _ => na_remove_ids [result] afacts
  | IfInstruction _ results _ _ _ => na_remove_ids results afacts
  | ForInstruction _ _ _ _ _ _ results _ _ => na_remove_ids results afacts
  | _ => afacts
  end.

Lemma na_derive_scalar_value : forall iw base_env row col afacts env op operands e values value,
  na_env_models iw base_env row col afacts env ->
  na_derive_scalar afacts op operands = Some e ->
  lookup_scalars env operands = Returned values ->
  eval_scalar iw op values = Returned value ->
  exists off, 0 <= off <= na_span e /\ value = make_bits iw Index (na_value base_env e row col + off).
Proof.
  intros iw base_env row col afacts env op operands e values value Mod Derive Lookup Eval.
  unfold na_derive_scalar in Derive.
  destruct (scalar_result op) eqn:Etype; [discriminate|].
  destruct (scalar_instruction op) eqn:Eop; try discriminate.
  - destruct operands; [|discriminate]; injection Derive as <-.
    cbn [lookup_scalars] in Lookup; injection Lookup as <-.
    unfold eval_scalar in Eval; destruct (validate_scalar_operation _ _); [|discriminate].
    destruct (scalar_arguments_check _ _ _); [|discriminate].
    unfold eval_scalar_payload in Eval; rewrite Eop, Etype in Eval; cbn [bind_execution pack_scalar] in Eval.
    injection Eval as <-; exists 0; unfold na_value, na_literal; cbn; split; [lia | f_equal; ring].
  - destruct operands as [|first [|second [|third rest]]]; try discriminate.
    unfold na_derive_binary in Derive.
    destruct (na_lookup afacts first) as [lhs|] eqn:Ef; [|discriminate].
    destruct (na_lookup afacts second) as [rhs|] eqn:Es; [|discriminate].
    destruct (Mod _ _ (na_lookup_member _ _ _ Ef)) as [off1 [Hoff1 Hfirst]].
    destruct (Mod _ _ (na_lookup_member _ _ _ Es)) as [off2 [Hoff2 Hsecond]].
    cbn [lookup_scalars] in Lookup; rewrite Hfirst, Hsecond in Lookup; cbn [bind_execution] in Lookup.
    injection Lookup as <-.
    unfold eval_scalar in Eval; destruct (validate_scalar_operation _ _); [|discriminate].
    destruct (scalar_arguments_check _ _ _); [|discriminate].
    unfold eval_scalar_payload in Eval; rewrite Eop, Etype in Eval.
    destruct opcode; try discriminate.
    + injection Derive as <-; cbn [eval_binary_payload payload_of bind_execution pack_scalar make_bits] in Eval.
      injection Eval as <-.
      destruct (na_value_add_off base_env lhs rhs row col off1 off2 Hoff1 Hoff2) as [off [Hoff Heq]].
      exists off; split; [exact Hoff | rewrite Heq; unfold make_bits; f_equal; apply normalize_affine_add].
    + injection Derive as <-; cbn [eval_binary_payload payload_of bind_execution pack_scalar make_bits] in Eval.
      injection Eval as <-.
      destruct (na_value_sub_off base_env lhs rhs row col off1 off2 Hoff1 Hoff2) as [off [Hoff Heq]].
      exists off; split; [exact Hoff | rewrite Heq; unfold make_bits; f_equal; apply normalize_affine_subtract].
    + cbn [eval_binary_payload payload_of bind_execution pack_scalar make_bits] in Eval.
      injection Eval as <-.
      destruct (na_value_mul_off base_env lhs rhs e row col off1 off2 Derive Hoff1 Hoff2) as [off [Hoff Heq]].
      exists off; split; [exact Hoff | rewrite Heq; unfold make_bits; f_equal; apply normalize_affine_multiply].
Qed.

Theorem na_instruction_facts_sound :
  forall instruction iw cfg context fuel run base_env row col afacts env memory local final,
    na_env_models iw base_env row col afacts env ->
    eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
    na_env_models iw base_env row col (na_instruction_facts afacts instruction) local.
Proof.
  intros instruction iw cfg context fuel run base_env row col afacts env memory local final Mod Run.
  pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Run) as Pres.
  destruct instruction; cbn [na_instruction_facts];
    try (eapply na_env_models_preserved; [exact Mod | exact Pres]);
    try (apply na_env_models_remove; eapply na_env_models_preserved; [exact Mod | exact Pres]).
  destruct (na_derive_scalar afacts operation operands) as [e|] eqn:Derive;
    [|apply na_env_models_remove; eapply na_env_models_preserved; [exact Mod | exact Pres]].
  assert (Hres : exists off, 0 <= off <= na_span e /\
    local result = Some (ScalarBinding (make_bits iw Index (na_value base_env e row col + off)))).
  { unfold eval_instruction_in_context in Run.
    destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_scalars env operands) as [vals|r| |r|r] eqn:El; cbn [bind_execution] in Run; try discriminate.
    destruct (eval_scalar iw operation vals) as [val|r| |r|r] eqn:Ev; cbn [bind_execution] in Run; try discriminate.
    destruct (na_derive_scalar_value _ _ _ _ _ _ _ _ _ _ _ Mod Derive El Ev) as [off [Hoff ->]].
    destruct (bind_fresh _ _ _) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in Run; try discriminate.
    injection Run as <- _; exists off; split; [exact Hoff | eapply bind_fresh_lookup; exact Eb]. }
  intros id held [Pair | Hin].
  - injection Pair as <- <-; exact Hres.
  - destruct (Mod id held (na_remove_ids_incl _ _ _ Hin)) as [off [Hoff Henv]].
    exists off; split; [exact Hoff | apply Pres; exact Henv].
Qed.

Lemma na_fact_exact_index_off : forall iw base_env row col afacts env id e,
  na_env_models iw base_env row col afacts env ->
  na_lookup afacts id = Some e ->
  (forall off, 0 <= off <= na_span e -> 0 <= na_value base_env e row col + off < scalar_modulus iw Index) ->
  exists off, 0 <= off <= na_span e /\
    env id = Some (ScalarBinding (Bits Index (na_value base_env e row col + off))).
Proof.
  intros iw base_env row col afacts env id e Mod Lookup Range.
  destruct (Mod _ _ (na_lookup_member _ _ _ Lookup)) as [off [Hoff Henv]].
  exists off; split; [exact Hoff|].
  rewrite Henv; unfold make_bits; rewrite normalize_bits_small by (apply Range; exact Hoff); reflexivity.
Qed.

(** ** Box bounds, injectivity, and cross-iteration disjointness for [nested_affine_index]. *)

Fixpoint na_bases_eqb (xs ys : list (nat * Z)) : bool :=
  match xs, ys with
  | [], [] => true
  | (k1, v1) :: r1, (k2, v2) :: r2 => Nat.eqb k1 k2 && (v1 =? v2) && na_bases_eqb r1 r2
  | _, _ => false
  end.

Lemma na_bases_eqb_sound : forall xs ys, na_bases_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|[k1 v1] r1 IH]; intros [|[k2 v2] r2] Eq; cbn in Eq; try discriminate; [reflexivity|].
  rewrite !andb_true_iff in Eq; destruct Eq as [[Hk Hv] Hr].
  apply Nat.eqb_eq in Hk; apply Z.eqb_eq in Hv; subst; f_equal; exact (IH _ Hr).
Qed.

Definition na_eqb (e f : nested_affine_index) : bool :=
  na_bases_eqb (na_bases e) (na_bases f) &&
  (na_row e =? na_row f) &&
  (na_col e =? na_col f) &&
  (na_const e =? na_const f) &&
  (na_span e =? na_span f).

Lemma na_eqb_sound : forall e f, na_eqb e f = true -> e = f.
Proof.
  intros [b1 r1 c1 k1 s1] [b2 r2 c2 k2 s2] Eq; unfold na_eqb in Eq; cbn in Eq.
  rewrite !andb_true_iff in Eq; destruct Eq as [[[[Hb Hr] Hc] Hk] Hs].
  apply na_bases_eqb_sound in Hb; apply Z.eqb_eq in Hr, Hc, Hk, Hs; subst; reflexivity.
Qed.

Definition facts_index_bounds_ok (facts : admission_facts) (base_env : runtime_environment) : Prop :=
  forall id lo hi,
    admission_lookup facts id = Some (AdmissionIndex lo hi) ->
    exists bits, base_env id = Some (ScalarBinding (Bits Index bits)) /\ lo <= bits < hi.

Fixpoint na_bases_bounds (facts : admission_facts) (bs : list (nat * Z)) : option (Z * Z) :=
  match bs with
  | [] => Some (0, 0)
  | (k, v) :: rest =>
    match admission_lookup facts k, na_bases_bounds facts rest with
    | Some (AdmissionIndex lo hi), Some (rlo, rhi) =>
      if lo <? hi then
        Some (Z.min (v * lo) (v * (hi - 1)) + rlo, Z.max (v * lo) (v * (hi - 1)) + rhi)
      else None
    | _, _ => None
    end
  end.

Lemma na_bases_bounds_sound : forall facts base_env bs blo bhi,
  facts_index_bounds_ok facts base_env ->
  na_bases_bounds facts bs = Some (blo, bhi) ->
  blo <= na_bases_value base_env bs <= bhi.
Proof.
  intros facts base_env bs; induction bs as [|[k v] rest IH]; intros blo bhi Ok Bnd; cbn in Bnd |- *.
  - injection Bnd as <- <-; lia.
  - destruct (admission_lookup facts k) as [[|lo hi| | | | |]|] eqn:Lk; try discriminate.
    destruct (na_bases_bounds facts rest) as [[rlo rhi]|] eqn:Rb; [|discriminate].
    destruct (lo <? hi) eqn:Lt; [|discriminate]; injection Bnd as <- <-.
    destruct (Ok _ _ _ Lk) as [bits [Henv Hrange]].
    pose proof (IH _ _ Ok eq_refl) as Hr.
    unfold na_var_value; rewrite Henv.
    destruct (Z_le_gt_dec 0 v); [assert (v * lo <= v * bits <= v * (hi - 1)) by nia | assert (v * (hi - 1) <= v * bits <= v * lo) by nia]; lia.
Qed.

Definition na_expr_box_check (facts : admission_facts) (RI JI half : Z) (e : nested_affine_index) : bool :=
  (0 <=? na_span e) &&
  match na_bases_bounds facts (na_bases e) with
  | Some (blo, bhi) =>
    let R := Z.max 0 RI in
    let J := Z.max 0 JI in
    let low := blo + na_const e + Z.min 0 (na_row e * R) + Z.min 0 (na_col e * J) in
    let high := bhi + na_const e + na_span e + Z.max 0 (na_row e * R) + Z.max 0 (na_col e * J) in
    (0 <=? low) && (high <? half)
  | None => false
  end.

Lemma na_expr_box_span_nonneg : forall facts RI JI half e,
  na_expr_box_check facts RI JI half e = true -> 0 <= na_span e.
Proof.
  intros facts RI JI half e Check; unfold na_expr_box_check in Check.
  apply andb_true_iff in Check as [Hs _]; apply Z.leb_le; exact Hs.
Qed.

Theorem na_expr_box_sound : forall facts base_env RI JI half e I J off,
  facts_index_bounds_ok facts base_env ->
  na_expr_box_check facts RI JI half e = true ->
  0 <= I <= RI -> 0 <= J <= JI -> 0 <= off <= na_span e ->
  0 <= na_value base_env e I J + off < half.
Proof.
  intros facts base_env RI JI half e I J off Ok Check Rows Cols Off.
  unfold na_expr_box_check in Check; apply andb_true_iff in Check as [Hs Check].
  destruct (na_bases_bounds facts (na_bases e)) as [[blo bhi]|] eqn:Bb; [|discriminate].
  apply andb_true_iff in Check as [Low High]; apply Z.leb_le in Low, Hs; apply Z.ltb_lt in High.
  pose proof (na_bases_bounds_sound _ _ _ _ _ Ok Bb) as Hb.
  pose proof (affine_term_box (na_row e) I (Z.max 0 RI) ltac:(lia)) as Hr.
  pose proof (affine_term_box (na_col e) J (Z.max 0 JI) ltac:(lia)) as Hc.
  unfold na_value; lia.
Qed.

Definition na_injectiveb (RI JI : Z) (e : nested_affine_index) : bool :=
  ((RI <=? 0) && (JI <=? 0)) ||
  ((RI <=? 0) && negb (na_col e =? 0)) ||
  ((JI <=? 0) && negb (na_row e =? 0)) ||
  (negb (na_col e =? 0) && (Z.abs (na_col e) * (JI + 1) <=? Z.abs (na_row e))) ||
  (negb (na_row e =? 0) && (Z.abs (na_row e) * (RI + 1) <=? Z.abs (na_col e))).

Theorem na_injective_sound : forall base_env RI JI e I I' J J',
  na_injectiveb RI JI e = true ->
  0 <= I <= RI -> 0 <= I' <= RI -> 0 <= J <= JI -> 0 <= J' <= JI ->
  na_value base_env e I J = na_value base_env e I' J' ->
  I = I' /\ J = J'.
Proof.
  intros base_env RI JI e I I' J J' Check Rows Rows' Cols Cols' Same.
  unfold na_value in Same.
  assert (Lin : na_row e * I + na_col e * J = na_row e * I' + na_col e * J') by lia.
  unfold na_injectiveb in Check; repeat rewrite orb_true_iff in Check.
  destruct Check as [[[[C1 | C2] | C3] | C4] | C5]; apply andb_true_iff in C1 ||
    apply andb_true_iff in C2 || apply andb_true_iff in C3 || apply andb_true_iff in C4 || apply andb_true_iff in C5.
  - destruct C1 as [Hr Hc]; apply Z.leb_le in Hr, Hc; lia.
  - destruct C2 as [Hr Hnz]; apply Z.leb_le in Hr; apply negb_true_iff, Z.eqb_neq in Hnz.
    assert (I = I') by lia; subst I'; split; [reflexivity|].
    assert (na_col e * (J - J') = 0) by lia; apply Z.mul_eq_0 in H; destruct H; [contradiction | lia].
  - destruct C3 as [Hc Hnz]; apply Z.leb_le in Hc; apply negb_true_iff, Z.eqb_neq in Hnz.
    assert (J = J') by lia; subst J'; split; [|reflexivity].
    assert (na_row e * (I - I') = 0) by lia; apply Z.mul_eq_0 in H; destruct H; [contradiction | lia].
  - destruct C4 as [Hnz Hdom]; apply negb_true_iff, Z.eqb_neq in Hnz; apply Z.leb_le in Hdom.
    exact (affine_cancel (na_row e) (na_col e) I I' J J' JI Hnz Hdom Cols Cols' Lin).
  - destruct C5 as [Hnz Hdom]; apply negb_true_iff, Z.eqb_neq in Hnz; apply Z.leb_le in Hdom.
    destruct (affine_cancel (na_col e) (na_row e) J J' I I' RI Hnz Hdom Rows Rows' ltac:(lia)); auto.
Qed.

Definition na_dominant_disjointb (a b d_min d_max J_max : Z) : bool :=
  ((0 <? Z.abs b) && (d_max <? Z.abs b) && (Z.abs b * J_max + d_max <? Z.abs a)) ||
  ((Z.abs b * J_max <? d_min) && (Z.abs b * J_max + d_max <? Z.abs a)).

Lemma na_dominant_disjoint_sound : forall a b delta d_min d_max I I' J J' J_max,
  d_min <= Z.abs delta <= d_max ->
  na_dominant_disjointb a b d_min d_max J_max = true ->
  0 <= J <= J_max -> 0 <= J' <= J_max ->
  a * (I - I') + b * (J - J') = delta ->
  I = I' /\ J = J'.
Proof.
  intros a b delta d_min d_max I I' J J' J_max Dbounds Check Cols Cols' Eq.
  assert (Jdiff : Z.abs (J - J') <= J_max) by lia.
  assert (Bmul : Z.abs (b * (J - J')) <= Z.abs b * J_max).
  { rewrite Z.abs_mul; nia. }
  unfold na_dominant_disjointb in Check; apply orb_true_iff in Check as [C1 | C2].
  - rewrite !andb_true_iff in C1; destruct C1 as [[Hb Hd] Ha]; apply Z.ltb_lt in Hb, Hd, Ha.
    destruct (Z.eq_dec I I') as [-> | Hne].
    + split; [reflexivity|].
      destruct (Z.eq_dec J J') as [-> | Jne]; [reflexivity|].
      exfalso.
      assert (Hbd : b * (J - J') = delta) by lia.
      assert (Hge : Z.abs b <= Z.abs (b * (J - J'))).
      { rewrite Z.abs_mul; assert (1 <= Z.abs (J - J')) by lia; nia. }
      rewrite Hbd in Hge; lia.
    + exfalso.
      assert (Hge : Z.abs a <= Z.abs (a * (I - I'))).
      { rewrite Z.abs_mul; assert (1 <= Z.abs (I - I')) by lia; nia. }
      assert (Hle : Z.abs (a * (I - I')) <= Z.abs delta + Z.abs (b * (J - J'))).
      { replace (a * (I - I')) with (delta - b * (J - J')) by lia; lia. }
      lia.
  - apply andb_true_iff in C2 as [Hd Ha]; apply Z.ltb_lt in Hd, Ha.
    exfalso.
    destruct (Z.eq_dec I I') as [-> | Hne].
    + assert (Hbd : b * (J - J') = delta) by lia; rewrite <- Hbd in Dbounds; lia.
    + assert (Hge : Z.abs a <= Z.abs (a * (I - I'))).
      { rewrite Z.abs_mul; assert (1 <= Z.abs (I - I')) by lia; nia. }
      assert (Hle : Z.abs (a * (I - I')) <= Z.abs delta + Z.abs (b * (J - J'))).
      { replace (a * (I - I')) with (delta - b * (J - J')) by lia; lia. }
      lia.
Qed.

Definition na_pair_disjointb (RI JI : Z) (e_a e_s : nested_affine_index) : bool :=
  ((na_span e_s =? 0) && na_eqb e_a e_s && na_injectiveb RI JI e_s) ||
  (na_bases_eqb (na_bases e_a) (na_bases e_s) &&
   (na_row e_a =? na_row e_s) &&
   (na_col e_a =? na_col e_s) &&
   let d_lo := (na_const e_a - na_const e_s) - na_span e_s in
   let d_hi := (na_const e_a - na_const e_s) + na_span e_a in
   let d_max := Z.max (Z.abs d_lo) (Z.abs d_hi) in
   let d_min := if 0 <? d_lo then d_lo else if d_hi <? 0 then -d_hi else 0 in
   (((RI <=? 0) && (JI <=? 0)) ||
    ((JI <=? 0) && (d_max <? Z.abs (na_row e_s))) ||
    ((RI <=? 0) && (d_max <? Z.abs (na_col e_s))) ||
    na_dominant_disjointb (na_row e_s) (na_col e_s) d_min d_max JI ||
    na_dominant_disjointb (na_col e_s) (na_row e_s) d_min d_max RI)).

Theorem na_pair_disjoint_sound :
  forall base_env RI JI e_a e_s I I' J J' r_s r_a,
    na_pair_disjointb RI JI e_a e_s = true ->
    0 <= I <= RI -> 0 <= I' <= RI -> 0 <= J <= JI -> 0 <= J' <= JI ->
    0 <= r_s <= na_span e_s -> 0 <= r_a <= na_span e_a ->
    na_value base_env e_s I J + r_s = na_value base_env e_a I' J' + r_a ->
    I = I' /\ J = J'.
Proof.
  intros base_env RI JI e_a e_s I I' J J' r_s r_a Disj Rows Rows' Cols Cols' Rs Ra Same.
  unfold na_pair_disjointb in Disj; apply orb_true_iff in Disj as [Eq | Diff].
  - rewrite !andb_true_iff in Eq; destruct Eq as [[Hs Heq] Inj].
    apply Z.eqb_eq in Hs; apply na_eqb_sound in Heq; subst e_a.
    assert (r_s = 0 /\ r_a = 0) by lia; destruct H as [-> ->].
    exact (na_injective_sound base_env RI JI e_s I I' J J' Inj Rows Rows' Cols Cols' ltac:(lia)).
  - rewrite !andb_true_iff in Diff; destruct Diff as [[[Hb Hr] Hc] Dom].
    apply na_bases_eqb_sound in Hb; apply Z.eqb_eq in Hr, Hc.
    unfold na_value in Same; rewrite Hb, Hr, Hc in Same.
    set (delta := (na_const e_a - na_const e_s) + (r_a - r_s)).
    set (d_lo := (na_const e_a - na_const e_s) - na_span e_s).
    set (d_hi := (na_const e_a - na_const e_s) + na_span e_a).
    set (d_max := Z.max (Z.abs d_lo) (Z.abs d_hi)).
    set (d_min := if 0 <? d_lo then d_lo else if d_hi <? 0 then -d_hi else 0).
    assert (Lin : na_row e_s * (I - I') + na_col e_s * (J - J') = delta) by (unfold delta; lia).
    assert (Dbounds : d_min <= Z.abs delta <= d_max).
    { unfold d_min, d_max, d_lo, d_hi, delta.
      destruct (Z.ltb_spec 0 (na_const e_a - na_const e_s - na_span e_s));
      destruct (Z.ltb_spec (na_const e_a - na_const e_s + na_span e_a) 0); lia. }
    repeat rewrite orb_true_iff in Dom.
    destruct Dom as [[[[C1 | C2] | C3] | D1] | D2].
    + apply andb_true_iff in C1 as [Hri Hji]; apply Z.leb_le in Hri, Hji; lia.
    + apply andb_true_iff in C2 as [Hji Hlt]; apply Z.leb_le in Hji; apply Z.ltb_lt in Hlt.
      assert (J = J') by lia; subst J'; split; [|reflexivity].
      destruct (Z.eq_dec I I') as [-> | Hne]; [reflexivity|].
      exfalso; assert (Hge : Z.abs (na_row e_s) <= Z.abs (na_row e_s * (I - I'))).
      { rewrite Z.abs_mul; assert (1 <= Z.abs (I - I')) by lia; nia. }
      replace (na_row e_s * (I - I')) with delta in Hge by lia; lia.
    + apply andb_true_iff in C3 as [Hri Hlt]; apply Z.leb_le in Hri; apply Z.ltb_lt in Hlt.
      assert (I = I') by lia; subst I'; split; [reflexivity|].
      destruct (Z.eq_dec J J') as [-> | Hne]; [reflexivity|].
      exfalso; assert (Hge : Z.abs (na_col e_s) <= Z.abs (na_col e_s * (J - J'))).
      { rewrite Z.abs_mul; assert (1 <= Z.abs (J - J')) by lia; nia. }
      replace (na_col e_s * (J - J')) with delta in Hge by lia; lia.
    + exact (na_dominant_disjoint_sound _ _ delta d_min d_max I I' J J' JI Dbounds D1 Cols Cols' Lin).
    + destruct (na_dominant_disjoint_sound _ _ delta d_min d_max J J' I I' RI Dbounds D2 Rows Rows' ltac:(lia)); auto.
Qed.

(** ** Recursive region access collector and footprint checker. *)

Record nested_access := {
  na_position : nat;
  na_width : storage_width;
  na_write : bool;
  na_expr : option nested_affine_index
}.

Definition na_inner_loop_seed (facts : admission_facts) (RI JI half : Z)
    (afacts : na_facts) (lower upper : nat) : option nested_affine_index :=
  match na_lookup afacts lower, na_lookup afacts upper with
  | Some e_lo, Some e_hi =>
    if (na_span e_lo =? 0) && (na_span e_hi =? 0) &&
       na_bases_eqb (na_bases e_lo) (na_bases e_hi) &&
       (na_row e_lo =? na_row e_hi) && (na_col e_lo =? na_col e_hi) &&
       (na_const e_lo <? na_const e_hi) &&
       na_expr_box_check facts RI JI half e_lo &&
       na_expr_box_check facts RI JI half e_hi
    then
      Some {| na_bases := na_bases e_lo; na_row := na_row e_lo; na_col := na_col e_lo;
              na_const := na_const e_lo; na_span := na_const e_hi - na_const e_lo - 1 |}
    else None
  | _, _ => None
  end.

Definition na_enter_loop_facts (facts : admission_facts) (RI JI half : Z)
    (afacts : na_facts) (lower upper induction : nat) (args : list nat) : na_facts :=
  match na_inner_loop_seed facts RI JI half afacts lower upper with
  | Some e_iv => (induction, e_iv) :: na_remove_ids (induction :: args) afacts
  | None => na_remove_ids (induction :: args) afacts
  end.

Fixpoint nested_region_accesses (parameters : list (nat * runtime_type))
    (facts : admission_facts) (RI JI half : Z)
    (afacts : na_facts) (region : structured_region) {struct region} : option (list nested_access) :=
  match region with
  | RegionEnd YieldExit _ => Some []
  | RegionEnd ReturnExit _ => None
  | RegionDo instruction following =>
    match nested_instruction_accesses parameters facts RI JI half afacts instruction,
          nested_region_accesses parameters facts RI JI half (na_instruction_facts afacts instruction) following with
    | Some head, Some tail => Some (head ++ tail)
    | _, _ => None
    end
  end
with nested_instruction_accesses (parameters : list (nat * runtime_type))
    (facts : admission_facts) (RI JI half : Z)
    (afacts : na_facts) (instruction : structured_instruction) {struct instruction} : option (list nested_access) :=
  match instruction with
  | ScalarInstruction _ _ _
  | FloatingInstruction _ _ _
  | DimInstruction _ _ _
  | CastInstruction _ _ _ => Some []
  | LoadInstruction _ view [x] =>
    match find_iteration_view parameters view with
    | Some (position, width, _) =>
      Some [{| na_position := position; na_width := width; na_write := false; na_expr := na_lookup afacts x |}]
    | None => None
    end
  | StoreInstruction view _ [x] =>
    match find_iteration_view parameters view with
    | Some (position, width, _) =>
      Some [{| na_position := position; na_width := width; na_write := true; na_expr := na_lookup afacts x |}]
    | None => None
    end
  | IfInstruction _ _ _ yes no =>
    match nested_region_accesses parameters facts RI JI half afacts yes,
          nested_region_accesses parameters facts RI JI half afacts no with
    | Some ayes, Some ano => Some (ayes ++ ano)
    | _, _ => None
    end
  | ForInstruction lower upper _ induction args _ _ _ body =>
    nested_region_accesses parameters facts RI JI half
      (na_enter_loop_facts facts RI JI half afacts lower upper induction args) body
  | _ => None
  end.

Definition nested_pair_check (facts : admission_facts) (schema : input_contract_schema)
    (RI JI half : Z) (access store : nested_access) : bool :=
  if Nat.eqb (na_position access) (na_position store) then
    storage_eqb (na_width access) (na_width store) &&
    match na_expr access, na_expr store with
    | Some e_a, Some e_s =>
      na_expr_box_check facts RI JI half e_a &&
      na_pair_disjointb RI JI e_a e_s
    | _, _ => false
    end
  else
    iteration_separation_check schema (na_position access) (na_position store).

Definition nested_store_check (facts : admission_facts) (RI JI half : Z) (store : nested_access) : bool :=
  match na_expr store with
  | Some e => na_expr_box_check facts RI JI half e
  | None => false
  end.

Definition nested_footprint_check (facts : admission_facts) (schema : input_contract_schema)
    (RI JI half : Z) (accesses : list nested_access) : bool :=
  forallb (fun store =>
    negb (na_write store) ||
    (nested_store_check facts RI JI half store &&
     forallb (fun access => nested_pair_check facts schema RI JI half access store) accesses))
    accesses.

(** ** Footprints of iteration [(i, j)] under the caller's argument views. *)

Definition in_element_span (w : storage_width) (k span address : Z) : bool :=
  (Z.of_nat (storage_bytes w) * k <=? address) &&
  (address <? Z.of_nat (storage_bytes w) * (k + span + 1)).

Lemma in_element_span_overlap : forall w k1 s1 k2 s2 address,
  0 <= s1 -> 0 <= s2 ->
  in_element_span w k1 s1 address = true ->
  in_element_span w k2 s2 address = true ->
  exists r1 r2, 0 <= r1 <= s1 /\ 0 <= r2 <= s2 /\ k1 + r1 = k2 + r2.
Proof.
  intros w k1 s1 k2 s2 address Hs1 Hs2 H1 H2.
  unfold in_element_span in H1, H2; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H1, H2.
  pose proof (storage_bytes_positive w) as Bpos.
  set (b := Z.of_nat (storage_bytes w)) in *.
  set (q := address / b).
  pose proof (Z.div_mod address b ltac:(lia)) as Dm.
  pose proof (Z.mod_pos_bound address b ltac:(lia)) as Mb.
  assert (Hq1 : k1 <= q <= k1 + s1) by nia.
  assert (Hq2 : k2 <= q <= k2 + s2) by nia.
  exists (q - k1), (q - k2); lia.
Qed.

Definition nested_stored_position (accesses : list nested_access) (pos : nat) : bool :=
  existsb (fun store => na_write store && Nat.eqb (na_position store) pos) accesses.

Definition nested_writes (base_env : runtime_environment) (values : list runtime_binding)
    (accesses : list nested_access) (p : nat * nat) : footprint :=
  fun id address =>
    existsb (fun store =>
      na_write store &&
      match argument_view values (na_position store), na_expr store with
      | Some view, Some e =>
        Nat.eqb id (view_allocation view) &&
        in_element_span (na_width store) (na_value base_env e (Z.of_nat (fst p)) (Z.of_nat (snd p))) (na_span e) address
      | _, _ => false
      end) accesses.

Definition nested_reads (base_env : runtime_environment) (values : list runtime_binding)
    (accesses : list nested_access) (p : nat * nat) : footprint :=
  fun id address =>
    existsb (fun access =>
      negb (na_write access) &&
      if nested_stored_position accesses (na_position access) then
        match argument_view values (na_position access), na_expr access with
        | Some view, Some e =>
          Nat.eqb id (view_allocation view) &&
          in_element_span (na_width access) (na_value base_env e (Z.of_nat (fst p)) (Z.of_nat (snd p))) (na_span e) address
        | _, _ => false
        end
      else
        match argument_view values (na_position access) with
        | Some view => Nat.eqb id (view_allocation view)
        | None => false
        end) accesses.

Definition parameters_env_bound (parameters : list (nat * runtime_type)) (values : list runtime_binding)
    (env : runtime_environment) : Prop :=
  forall position id ty,
    nth_error parameters position = Some (id, ty) ->
    exists value, nth_error values position = Some value /\ env id = Some value.

Lemma parameters_env_bound_preserved : forall parameters values env local,
  existing_bindings_preserved env local ->
  parameters_env_bound parameters values env ->
  parameters_env_bound parameters values local.
Proof.
  intros parameters values env local Pres Bound position id ty Param.
  destruct (Bound _ _ _ Param) as [v [Hv He]]; exists v; split; [exact Hv | apply Pres; exact He].
Qed.

Lemma parameters_argument_layout :
  forall iw cfg parameters schema values entries id position width extent env,
    input_contract_valid iw cfg (map snd parameters) schema values entries ->
    find_iteration_view parameters id = Some (position, width, extent) ->
    parameters_env_bound parameters values env ->
    exists binding view,
      env id = Some binding /\ runtime_view_layout binding = Some view /\
      argument_view values position = Some view /\ view_element view = width /\
      view_offset view = 0 /\ view_extents view = [extent] /\ view_strides view = [1].
Proof.
  intros iw cfg parameters schema values entries id position width extent env Hi Hfind Henv.
  destruct (find_iteration_view_sound _ _ _ _ _ Hfind) as [ty [Hty Hshape]].
  destruct (Henv _ _ _ Hty) as [value [Hvalue Hbinding]].
  assert (Hsig : nth_error (map snd parameters) position = Some ty) by (rewrite nth_error_map, Hty; reflexivity).
  destruct (iteration_view_shape_sound _ _ _ Hshape) as [-> | [format ->]].
  - destruct (input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ Hi Hsig Hvalue)
      as [view [allocation [-> [Hv [Ha [Hl [Hd [Hadmit [Hw [Hs [Ho [He Hstr]]]]]]]]]]]].
    exists (MemrefBinding view), view; repeat split; assumption || reflexivity.
  - destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Hi Hsig Hvalue)
      as [view [allocation [-> [Hv [Ha [Hl [Hd [Hadmit [Hw [Hs [Ho [He [Hstr Htyped]]]]]]]]]]]]].
    exists (FloatingMemrefBinding format view), view; repeat split; assumption || reflexivity.
Qed.

Section NestedContract.
Context (iw : index_width) (cfg : byte_memory_config) (parameters : list (nat * runtime_type))
  (schema : input_contract_schema) (values : list runtime_binding) (entries : list allocation_entry).
Hypothesis contract : input_contract_valid iw cfg (map snd parameters) schema values entries.

Variables (facts : admission_facts) (base_env : runtime_environment) (RI JI : Z) (accesses : list nested_access).
Hypothesis base_ok : facts_index_bounds_ok facts base_env.
Hypothesis checked : nested_footprint_check facts schema RI JI (scalar_half iw Index) accesses = true.

Lemma nested_checked_store : forall store,
  In store accesses -> na_write store = true ->
  (exists e, na_expr store = Some e /\
    na_expr_box_check facts RI JI (scalar_half iw Index) e = true) /\
  forall access, In access accesses -> nested_pair_check facts schema RI JI (scalar_half iw Index) access store = true.
Proof.
  intros store Member Write; unfold nested_footprint_check in checked; rewrite forallb_forall in checked.
  specialize (checked store Member); rewrite Write in checked; cbn in checked.
  apply andb_true_iff in checked as [Store Pairs].
  split.
  - unfold nested_store_check in Store; destruct (na_expr store) as [e|]; [exists e; auto | discriminate].
  - rewrite forallb_forall in Pairs; exact Pairs.
Qed.

Theorem nested_iterations_independent : forall rows width,
  Z.of_nat rows <= RI + 1 -> Z.of_nat width <= JI + 1 ->
  iterations_independent (nested_reads base_env values accesses) (nested_writes base_env values accesses)
    (row_major_pairs rows width).
Proof.
  intros rows width Rows Width [i j] [i' j'] X Y Different id address Write.
  apply row_major_in in X, Y.
  unfold nested_writes in Write; apply existsb_exists in Write as [store [Member Write]].
  apply andb_true_iff in Write as [IsWrite Write].
  destruct (argument_view values (na_position store)) as [view|] eqn:View; [|discriminate].
  destruct (na_expr store) as [e_s|] eqn:Expr; [|discriminate].
  apply andb_true_iff in Write as [Id Element]; apply Nat.eqb_eq in Id; subst id.
  destruct (nested_checked_store store Member IsWrite) as [[e_s' [Expr' BoxS]] Pairs].
  rewrite Expr in Expr'; injection Expr' as <-.
  pose proof (na_expr_box_span_nonneg _ _ _ _ _ BoxS) as SpanS.
  unfold footprint_union; apply orb_false_iff; split.
  - unfold nested_reads; apply existsb_false_iff_forall; intros access Access.
    destruct (na_write access) eqn:AccWrite; [reflexivity | cbn].
    destruct (nested_stored_position accesses (na_position access)) eqn:Stored.
    + destruct (argument_view values (na_position access)) as [view'|] eqn:View'; [|reflexivity].
      destruct (na_expr access) as [e_a|] eqn:ExprA; [|reflexivity].
      destruct (Nat.eqb (view_allocation view) (view_allocation view')) eqn:Same; [cbn | reflexivity].
      apply Nat.eqb_eq in Same.
      pose proof (Pairs access Access) as Pair; unfold nested_pair_check in Pair.
      destruct (Nat.eqb_spec (na_position access) (na_position store)) as [Equal | Unequal].
      * apply andb_true_iff in Pair as [Widths Disj]; apply storage_eqb_spec in Widths.
        rewrite ExprA, Expr in Disj; apply andb_true_iff in Disj as [BoxA Disj].
        pose proof (na_expr_box_span_nonneg _ _ _ _ _ BoxA) as SpanA.
        rewrite Widths; destruct (in_element_span (na_width store) (na_value base_env e_a (Z.of_nat i') (Z.of_nat j')) (na_span e_a) address) eqn:Second; [|reflexivity].
        exfalso; apply Different.
        destruct (in_element_span_overlap _ _ _ _ _ _ SpanS SpanA Element Second) as [r_s [r_a [Hrs [Hra ValEq]]]].
        destruct X as [Xi Xj]; destruct Y as [Yi Yj].
        destruct (na_pair_disjoint_sound base_env RI JI e_a e_s (Z.of_nat i) (Z.of_nat i') (Z.of_nat j) (Z.of_nat j')
          r_s r_a Disj ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrs Hra ValEq) as [Ieq Jeq].
        f_equal; lia.
      * exfalso; exact (contract_separated_allocations _ _ _ _ _ _ contract _ _ _ _ Pair View' View (eq_sym Same)).
    + destruct (argument_view values (na_position access)) as [other|] eqn:Other; [|reflexivity].
      apply Nat.eqb_neq; intros Same.
      pose proof (Pairs access Access) as Pair; unfold nested_pair_check in Pair.
      destruct (Nat.eqb_spec (na_position access) (na_position store)) as [Equal | Unequal].
      * assert (nested_stored_position accesses (na_position access) = true) as Bad; [|congruence].
        apply existsb_exists; exists store; rewrite Equal, IsWrite, Nat.eqb_refl; auto.
      * exact (contract_separated_allocations _ _ _ _ _ _ contract _ _ _ _ Pair Other View (eq_sym Same)).
  - unfold nested_writes; apply existsb_false_iff_forall; intros other Other.
    destruct (na_write other) eqn:OtherWrite; [cbn | reflexivity].
    destruct (argument_view values (na_position other)) as [view'|] eqn:View'; [|reflexivity].
    destruct (na_expr other) as [e_o|] eqn:ExprO; [|reflexivity].
    destruct (Nat.eqb (view_allocation view) (view_allocation view')) eqn:Same; [cbn | reflexivity].
    apply Nat.eqb_eq in Same.
    pose proof (Pairs other Other) as Pair; unfold nested_pair_check in Pair.
    destruct (Nat.eqb_spec (na_position other) (na_position store)) as [Equal | Unequal].
    + apply andb_true_iff in Pair as [Widths Disj]; apply storage_eqb_spec in Widths.
      rewrite ExprO, Expr in Disj; apply andb_true_iff in Disj as [BoxO Disj].
      pose proof (na_expr_box_span_nonneg _ _ _ _ _ BoxO) as SpanO.
      rewrite Widths; destruct (in_element_span (na_width store) (na_value base_env e_o (Z.of_nat i') (Z.of_nat j')) (na_span e_o) address) eqn:Second; [|reflexivity].
      exfalso; apply Different.
      destruct (in_element_span_overlap _ _ _ _ _ _ SpanS SpanO Element Second) as [r_s [r_o [Hrs [Hro ValEq]]]].
      destruct X as [Xi Xj]; destruct Y as [Yi Yj].
      destruct (na_pair_disjoint_sound base_env RI JI e_o e_s (Z.of_nat i) (Z.of_nat i') (Z.of_nat j) (Z.of_nat j')
        r_s r_o Disj ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hrs Hro ValEq) as [Ieq Jeq].
      f_equal; lia.
    + exfalso; exact (contract_separated_allocations _ _ _ _ _ _ contract _ _ _ _ Pair View' View (eq_sym Same)).
Qed.

Lemma na_element_offset_eq : forall e x afacts env I J view args offset,
  na_lookup afacts x = Some e ->
  na_expr_box_check facts RI JI (scalar_half iw Index) e = true ->
  view_offset view = 0 -> view_strides view = [1] ->
  0 <= I <= RI -> 0 <= J <= JI ->
  na_env_models iw base_env I J afacts env ->
  lookup_scalars env [x] = Returned args ->
  resolve_memref_access iw view args = Returned offset ->
  exists off, 0 <= off <= na_span e /\
    offset = Z.of_nat (storage_bytes (view_element view)) * (na_value base_env e I J + off).
Proof.
  intros e x afacts env I J view args offset Lookup Box Offset Strides Rows Cols Mod Args Resolve.
  pose proof (index_half_modulus iw) as Half.
  destruct (na_fact_exact_index_off iw base_env I J afacts env x e Mod Lookup
    (fun off Hoff => let R := na_expr_box_sound facts base_env RI JI (scalar_half iw Index) e I J off base_ok Box Rows Cols Hoff in ltac:(lia)))
    as [off [Hoff Henv]].
  cbn [lookup_scalars] in Args; rewrite Henv in Args; cbn [bind_execution] in Args; injection Args as <-.
  exists off; split; [exact Hoff | exact (successful_direct_iteration_offset iw view _ offset Offset Strides Resolve)].
Qed.

Lemma na_written_access_bytes : forall store e x afacts env i j view args offset,
  In store accesses -> na_write store = true -> na_expr store = Some e ->
  na_lookup afacts x = Some e ->
  argument_view values (na_position store) = Some view ->
  view_offset view = 0 -> view_strides view = [1] -> view_element view = na_width store ->
  Z.of_nat i <= RI -> Z.of_nat j <= JI ->
  na_env_models iw base_env (Z.of_nat i) (Z.of_nat j) afacts env ->
  lookup_scalars env [x] = Returned args ->
  resolve_memref_access iw view args = Returned offset ->
  bytes_within (nested_writes base_env values accesses (i, j)) (view_allocation view) offset (view_element view).
Proof.
  intros store e x afacts env i j view args offset Member Write Expr Lookup View Offset Strides Width Rows Cols Mod Args Resolve.
  destruct (nested_checked_store store Member Write) as [[e' [Expr' Box]] _].
  rewrite Expr in Expr'; injection Expr' as <-.
  destruct (na_element_offset_eq e x afacts env (Z.of_nat i) (Z.of_nat j) view args offset
    Lookup Box Offset Strides ltac:(lia) ltac:(lia) Mod Args Resolve) as [off [Hoff ->]].
  intros k K; unfold nested_writes; apply existsb_exists; exists store; split; [exact Member|].
  rewrite Write, View, Expr, Nat.eqb_refl; cbn [andb fst snd].
  unfold in_element_span; rewrite <- Width; apply andb_true_iff;
  pose proof (storage_bytes_positive (view_element view)) as SbPos;
  split; [apply Z.leb_le | apply Z.ltb_lt]; clear - Hoff K SbPos; nia.
Qed.

Lemma na_read_access_bytes : forall access x afacts env i j view args offset,
  In access accesses -> na_write access = false ->
  na_expr access = na_lookup afacts x ->
  argument_view values (na_position access) = Some view ->
  view_offset view = 0 -> view_strides view = [1] -> view_element view = na_width access ->
  Z.of_nat i <= RI -> Z.of_nat j <= JI ->
  na_env_models iw base_env (Z.of_nat i) (Z.of_nat j) afacts env ->
  lookup_scalars env [x] = Returned args ->
  resolve_memref_access iw view args = Returned offset ->
  bytes_within (nested_reads base_env values accesses (i, j)) (view_allocation view) offset (view_element view).
Proof.
  intros access x afacts env i j view args offset Member NotWrite Expr View Offset Strides Width Rows Cols Mod Args Resolve.
  destruct (nested_stored_position accesses (na_position access)) eqn:Stored.
  - unfold nested_stored_position in Stored; apply existsb_exists in Stored as [store [Store StoreFlags]].
    apply andb_true_iff in StoreFlags as [IsWrite Pos]; apply Nat.eqb_eq in Pos.
    destruct (nested_checked_store store Store IsWrite) as [[e_s [ExprS _]] Pairs].
    pose proof (Pairs access Member) as Pair; unfold nested_pair_check in Pair.
    rewrite Pos, Nat.eqb_refl in Pair; apply andb_true_iff in Pair as [_ Pair].
    destruct (na_expr access) as [e_a|] eqn:ExprA; [|discriminate].
    rewrite ExprS in Pair; apply andb_true_iff in Pair as [Box _].
    assert (Lookup : na_lookup afacts x = Some e_a) by congruence.
    destruct (na_element_offset_eq e_a x afacts env (Z.of_nat i) (Z.of_nat j) view args offset
      Lookup Box Offset Strides ltac:(lia) ltac:(lia) Mod Args Resolve) as [off [Hoff ->]].
    intros k K; unfold nested_reads; apply existsb_exists; exists access; split; [exact Member|].
    rewrite NotWrite; cbn [negb andb].
    assert (Stored' : nested_stored_position accesses (na_position access) = true).
    { unfold nested_stored_position; apply existsb_exists; exists store; rewrite IsWrite, Pos, Nat.eqb_refl; auto. }
    rewrite Stored', View, ExprA, Nat.eqb_refl; cbn [andb fst snd].
    unfold in_element_span; rewrite <- Width; apply andb_true_iff;
  pose proof (storage_bytes_positive (view_element view)) as SbPos;
  split; [apply Z.leb_le | apply Z.ltb_lt]; clear - Hoff K SbPos; nia.
  - intros k K; unfold nested_reads; apply existsb_exists; exists access; split; [exact Member|].
    rewrite NotWrite; cbn [negb andb]; rewrite Stored, View, Nat.eqb_refl; reflexivity.
Qed.

Lemma na_enter_loop_facts_sound :
  forall I J afacts env lower upper induction args lo_bits hi_bits iv carried loc,
    0 <= I <= RI -> 0 <= J <= JI ->
    na_env_models iw base_env I J afacts env ->
    env lower = Some (ScalarBinding (Bits Index lo_bits)) ->
    env upper = Some (ScalarBinding (Bits Index hi_bits)) ->
    signed_bits iw Index lo_bits <= iv < signed_bits iw Index hi_bits ->
    bind_runtime_values env (induction :: args) (ScalarBinding (make_bits iw Index iv) :: carried) = Returned loc ->
    na_env_models iw base_env I J (na_enter_loop_facts facts RI JI (scalar_half iw Index) afacts lower upper induction args) loc.
Proof.
  intros I J afacts env lower upper induction args lo_bits hi_bits iv carried loc Rows Cols Mod Elo Ehi Range Bind.
  pose proof (bind_runtime_values_preserves_existing _ _ _ _ Bind) as Pres.
  unfold na_enter_loop_facts.
  destruct (na_inner_loop_seed facts RI JI (scalar_half iw Index) afacts lower upper) as [e_iv|] eqn:Seed;
    [|apply na_env_models_remove; eapply na_env_models_preserved; [exact Mod | exact Pres]].
  unfold na_inner_loop_seed in Seed.
  destruct (na_lookup afacts lower) as [e_lo|] eqn:Llo; [|discriminate].
  destruct (na_lookup afacts upper) as [e_hi|] eqn:Lhi; [|discriminate].
  destruct (_ && _) eqn:Cond; [|discriminate]; injection Seed as <-.
  repeat rewrite andb_true_iff in Cond.
  destruct Cond as [[[[[[[Hs1 Hs2] Hb] Hr] Hc] Hlt] BoxLo] BoxHi].
  apply Z.eqb_eq in Hs1, Hs2, Hr, Hc; apply Z.ltb_lt in Hlt; apply na_bases_eqb_sound in Hb.
  pose proof (index_half_modulus iw) as Half.
  pose proof (na_expr_box_sound facts base_env RI JI (scalar_half iw Index) e_lo I J 0 base_ok BoxLo Rows Cols ltac:(lia)) as Rlo.
  pose proof (na_expr_box_sound facts base_env RI JI (scalar_half iw Index) e_hi I J 0 base_ok BoxHi Rows Cols ltac:(lia)) as Rhi.
  destruct (Mod _ _ (na_lookup_member _ _ _ Llo)) as [off1 [Hoff1 HenvLo]].
  destruct (Mod _ _ (na_lookup_member _ _ _ Lhi)) as [off2 [Hoff2 HenvHi]].
  assert (off1 = 0 /\ off2 = 0) as [-> ->] by lia.
  unfold make_bits in HenvLo, HenvHi.
  rewrite normalize_bits_small in HenvLo by lia.
  rewrite normalize_bits_small in HenvHi by lia.
  rewrite Elo in HenvLo; injection HenvLo as EloVal.
  rewrite Ehi in HenvHi; injection HenvHi as EhiVal.
  rewrite EloVal, signed_nonnegative_index in Range by lia.
  rewrite EhiVal, signed_nonnegative_index in Range by lia.
  assert (HvalDiff : na_value base_env e_hi I J = na_value base_env e_lo I J + (na_const e_hi - na_const e_lo)).
  { unfold na_value; rewrite Hb, Hr, Hc; ring. }
  assert (HivBind : loc induction = Some (ScalarBinding (make_bits iw Index iv))).
  { cbn [bind_runtime_values] in Bind.
    destruct (bind_fresh env induction (ScalarBinding (make_bits iw Index iv))) as [mid|r| |r|r] eqn:Bf;
      cbn [bind_execution] in Bind; try discriminate.
    eapply bind_runtime_values_preserves_existing; [exact Bind | eapply bind_fresh_lookup; exact Bf]. }
  intros id e [Pair | Hin].
  - injection Pair as <- <-; exists (iv - na_value base_env e_lo I J); cbn [na_span].
    split; [lia|].
    replace (na_value base_env {| na_bases := na_bases e_lo; na_row := na_row e_lo; na_col := na_col e_lo; na_const := na_const e_lo; na_span := na_const e_hi - na_const e_lo - 1 |} I J + (iv - na_value base_env e_lo I J))
      with iv by (unfold na_value; cbn; ring).
    exact HivBind.
  - destruct (Mod id e (na_remove_ids_incl _ _ _ Hin)) as [off [Hoff Henv]].
    exists off; split; [exact Hoff | apply Pres; exact Henv].
Qed.

Section NestedWalk.
Context (context : thread_execution_context) (i j : nat).
Hypothesis RowBound : Z.of_nat i <= RI.
Hypothesis ColBound : Z.of_nat j <= JI.
Let F := footprint_union (nested_reads base_env values accesses (i, j)) (nested_writes base_env values accesses (i, j)).
Let W := nested_writes base_env values accesses (i, j).

Lemma run_typed_for_frame : forall A fuel (check : list A -> bool) (body : typed_loop_body A)
    lo_bound index upper step vals memory out final,
  0 < step -> lo_bound <= index ->
  (forall iv carried m next w, lo_bound <= iv < upper -> body iv carried m = Returned (next, w) -> agree_on (footprint_complement W) m w) ->
  run_typed_for fuel iw check body index upper step vals memory = Returned (out, final) ->
  agree_on (footprint_complement W) memory final.
Proof.
  intros A fuel; induction fuel as [|fuel IH]; intros check body lo_bound index upper step vals memory out final Pos Lo Step Run;
    cbn [run_typed_for] in Run; destruct (index <? upper) eqn:Act; try discriminate;
    try (inversion Run; subst; apply agree_on_refl).
  apply Z.ltb_lt in Act.
  destruct (signed_index_rangeb iw (index + step)); [|discriminate].
  unfold check_typed_region_result in Run.
  destruct (body index vals memory) as [[next mid]|r| |r|r] eqn:Hb; cbn [bind_execution] in Run; try discriminate.
  destruct (check next); cbn [bind_execution] in Run; [|discriminate].
  eapply agree_on_trans; [exact (Step index vals memory next mid ltac:(lia) Hb) | exact (IH check body lo_bound (index + step) upper step next mid out final Pos ltac:(lia) Step Run)].
Qed.

Lemma run_typed_for_local : forall A fuel (check : list A -> bool) (body : typed_loop_body A)
    lo_bound index upper step vals memory other out final,
  0 < step -> lo_bound <= index ->
  (forall iv carried m n next w,
    lo_bound <= iv < upper ->
    agree_on F m n -> body iv carried m = Returned (next, w) ->
    exists w', body iv carried n = Returned (next, w') /\ agree_on F w w') ->
  agree_on F memory other ->
  run_typed_for fuel iw check body index upper step vals memory = Returned (out, final) ->
  exists after,
    run_typed_for fuel iw check body index upper step vals other = Returned (out, after) /\
    agree_on F final after.
Proof.
  intros A fuel; induction fuel as [|fuel IH]; intros check body lo_bound index upper step vals memory other out final Pos Lo Step Agree Run;
    cbn [run_typed_for] in Run |- *; destruct (index <? upper) eqn:Act; try discriminate;
    try (inversion Run; subst; exists other; split; [reflexivity | exact Agree]).
  apply Z.ltb_lt in Act.
  destruct (signed_index_rangeb iw (index + step)); [|discriminate].
  unfold check_typed_region_result in Run |- *.
  destruct (body index vals memory) as [[next mid]|r| |r|r] eqn:Hb; cbn [bind_execution] in Run; try discriminate.
  destruct (Step index vals memory other next mid ltac:(lia) Agree Hb) as [mid' [Hb' Agree']].
  rewrite Hb'; cbn [bind_execution].
  destruct (check next); cbn [bind_execution] in Run |- *; [|discriminate].
  exact (IH check body lo_bound (index + step) upper step next mid mid' out final Pos ltac:(lia) Step Agree' Run).
Qed.

Definition nested_region_frame_prop (fuel : nat) : Prop :=
  forall expected types body afacts tail env memory out final,
    nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts body = Some tail ->
    incl tail accesses ->
    na_env_models iw base_env (Z.of_nat i) (Z.of_nat j) afacts env ->
    parameters_env_bound parameters values env ->
    eval_region_in_context fuel iw cfg context expected types body env memory = Returned (out, final) ->
    agree_on (footprint_complement W) memory final.

Lemma nested_instruction_frame : forall fuel,
  nested_region_frame_prop fuel ->
  forall instruction afacts head env memory local final,
    nested_instruction_accesses parameters facts RI JI (scalar_half iw Index) afacts instruction = Some head ->
    incl head accesses ->
    na_env_models iw base_env (Z.of_nat i) (Z.of_nat j) afacts env ->
    parameters_env_bound parameters values env ->
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory = Returned (local, final) ->
    agree_on (footprint_complement W) memory final.
Proof.
  intros fuel IH instruction afacts head env memory local final Acc Incl Mod Bound Run.
  destruct instruction as [id op operands | id view indices | view value indices | id view dim |
    id src ty | id src os ns ss ty | id op operands | op operands | cond ids types yes no |
    lower upper step induction args initial ids types body | id op operands | name];
    cbn [nested_instruction_accesses] in Acc; try discriminate;
    unfold eval_instruction_in_context in Run;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
  - destruct (lookup_scalars _ _); cbn in Run; try discriminate.
    destruct (eval_scalar _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply agree_on_refl.
  - destruct (lookup_runtime_view _ _); cbn in Run; try discriminate.
    destruct (lookup_scalars _ _); cbn in Run; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply agree_on_refl.
  - destruct indices as [|x [|]]; try discriminate.
    destruct (find_iteration_view parameters view) as [[[position width] extent]|] eqn:Find; [|discriminate].
    injection Acc as <-.
    set (acc := {| na_position := position; na_width := width; na_write := true; na_expr := na_lookup afacts x |}).
    assert (Member : In acc accesses) by (apply Incl; left; reflexivity).
    destruct (lookup_runtime_view env view) as [binding|r| |r|r] eqn:View; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_binding env value) as [v|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_scalars env [x]) as [args|r| |r|r] eqn:Args; cbn [bind_execution] in Run; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m'|r| |r|r] eqn:Store; cbn [bind_execution] in Run; try discriminate.
    injection Run as <- <-.
    destruct (runtime_store_layout _ _ _ _ _ _ _ _ Store) as [d [offset [Layout Resolve]]].
    destruct (parameters_argument_layout iw cfg parameters schema values entries view position width extent env contract Find Bound)
      as [binding' [view' [EnvView' [Layout' [Argument [Element [Offset [_ Strides]]]]]]]].
    pose proof (lookup_runtime_view_some _ _ _ View) as EnvView.
    rewrite EnvView in EnvView'; injection EnvView' as <-.
    rewrite Layout in Layout'; injection Layout' as <-.
    destruct (nested_checked_store acc Member eq_refl) as [[e [Expr _]] _].
    eapply memref_store_frame; [exact Layout | exact Resolve | | exact Store].
    exact (na_written_access_bytes acc e x afacts env i j d args offset Member eq_refl Expr Expr Argument Offset Strides Element RowBound ColBound Mod Args Resolve).
  - destruct (lookup_runtime_view _ _); cbn in Run; try discriminate.
    destruct (lookup_scalar _ _); cbn in Run; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply agree_on_refl.
  - pose proof (bind_binding_result_memory _ _ _ _ _ _ Run) as ->; apply agree_on_refl.
  - destruct (nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts yes) as [ayes|] eqn:Ayes; [|discriminate].
    destruct (nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts no) as [ano|] eqn:Ano; [|discriminate].
    injection Acc as <-.
    destruct (lookup_scalar env cond) as [v|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Run.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (bits =? 0); unfold check_typed_region_result in Run.
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types no env memory) as [[vs w]|r| |r|r] eqn:Br;
        cbn [bind_execution] in Run; try discriminate.
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in Run; [|discriminate].
      destruct (bind_runtime_values env ids vs); cbn [bind_execution] in Run; try discriminate.
      inversion Run; subst.
      eapply IH; [exact Ano | intros a Ha; apply Incl, in_or_app; right; exact Ha | exact Mod | exact Bound | exact Br].
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types yes env memory) as [[vs w]|r| |r|r] eqn:Br;
        cbn [bind_execution] in Run; try discriminate.
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in Run; [|discriminate].
      destruct (bind_runtime_values env ids vs); cbn [bind_execution] in Run; try discriminate.
      inversion Run; subst.
      eapply IH; [exact Ayes | intros a Ha; apply Incl, in_or_app; left; exact Ha | exact Mod | exact Bound | exact Br].
  - destruct (lookup_scalar env lower) as [lo_v|r| |r|r] eqn:Llo; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_scalar env upper) as [hi_v|r| |r|r] eqn:Lhi; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_scalar env step) as [st_v|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (lookup_bindings env initial) as [init_vs|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (Nat.eqb (Datatypes.length args) (Datatypes.length types) && Nat.eqb (Datatypes.length ids) (Datatypes.length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Run.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo_v; hi_v; st_v] && runtime_arguments_check iw types init_vs) eqn:Chk; [|discriminate].
    destruct lo_v as [tlo lo_bits|], hi_v as [thi hi_bits|], st_v as [tst st_bits|]; try discriminate.
    destruct (0 <? signed_bits iw Index st_bits) eqn:StPos; [|discriminate]; apply Z.ltb_lt in StPos.
    destruct tlo, thi; cbn [scalar_arguments_check value_type scalar_type_eqb andb] in Chk; rewrite ?andb_false_r in Chk; try discriminate.
    assert (Elo : env lower = Some (ScalarBinding (Bits Index lo_bits)))
      by (unfold lookup_scalar in Llo; destruct (env lower) as [[]|]; try discriminate; injection Llo as ->; reflexivity).
    assert (Ehi : env upper = Some (ScalarBinding (Bits Index hi_bits)))
      by (unfold lookup_scalar in Lhi; destruct (env upper) as [[]|]; try discriminate; injection Lhi as ->; reflexivity).
    match type of Run with
    | context [run_typed_for fuel iw ?ck ?cb ?lo ?hi ?st ?vs memory] =>
      destruct (run_typed_for fuel iw ck cb lo hi st vs memory) as [[out w]|r| |r|r] eqn:Hl;
      cbn [bind_execution] in Run; try discriminate;
      destruct (bind_runtime_values env ids out); cbn [bind_execution] in Run; try discriminate;
      inversion Run; subst;
      eapply (run_typed_for_frame _ fuel ck cb lo lo hi st vs memory out final StPos ltac:(lia)); [|exact Hl];
      intros iv carried m next w' Hiv Ebody; cbn beta in Ebody;
      destruct (bind_runtime_values env (induction :: args) (ScalarBinding (make_bits iw Index iv) :: carried))
        as [loc|r| |r|r] eqn:Hb; cbn [bind_execution] in Ebody; try discriminate;
      pose proof (bind_runtime_values_preserves_existing _ _ _ _ Hb) as Pres;
      eapply IH; [exact Acc | exact Incl |
                  eapply na_enter_loop_facts_sound; [lia | lia | exact Mod | exact Elo | exact Ehi | exact Hiv | exact Hb] |
                  eapply parameters_env_bound_preserved; eassumption | exact Ebody]
    end.
  - destruct (lookup_bindings _ _); cbn in Run; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn in Run; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run; try discriminate.
    inversion Run; subst; apply agree_on_refl.
Qed.

Theorem nested_region_frame : forall fuel, nested_region_frame_prop fuel.
Proof.
  induction fuel as [|fuel IH]; intros expected types body afacts tail env memory out final Acc Incl Mod Bound Run;
    cbn [eval_region_in_context] in Run;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
  destruct body as [kind ids | instruction following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in Run.
    destruct (lookup_bindings env ids) as [vals|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    destruct (runtime_arguments_check iw types vals); cbn [bind_execution] in Run; [|discriminate].
    inversion Run; subst; apply agree_on_refl.
  - cbn [nested_region_accesses] in Acc.
    destruct (nested_instruction_accesses parameters facts RI JI (scalar_half iw Index) afacts instruction) as [head|] eqn:Head; [|discriminate].
    destruct (nested_region_accesses parameters facts RI JI (scalar_half iw Index) (na_instruction_facts afacts instruction) following) as [rest|] eqn:Rest; [|discriminate].
    injection Acc as <-.
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local mid]|r| |r|r] eqn:Step; cbn [bind_execution] in Run; try discriminate.
    eapply agree_on_trans.
    + eapply nested_instruction_frame; [exact IH | exact Head | intros a Ha; apply Incl, in_or_app; left; exact Ha | exact Mod | exact Bound | exact Step].
    + eapply IH; [exact Rest | intros a Ha; apply Incl, in_or_app; right; exact Ha |
                  eapply na_instruction_facts_sound; eassumption |
                  eapply parameters_env_bound_preserved; [eapply structured_instruction_preserves_existing; exact Step | exact Bound] |
                  exact Run].
Qed.

Definition nested_region_local_prop (fuel : nat) : Prop :=
  forall expected types body afacts tail env memory other out final,
    nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts body = Some tail ->
    incl tail accesses ->
    na_env_models iw base_env (Z.of_nat i) (Z.of_nat j) afacts env ->
    parameters_env_bound parameters values env ->
    agree_on F memory other ->
    eval_region_in_context fuel iw cfg context expected types body env memory = Returned (out, final) ->
    exists after,
      eval_region_in_context fuel iw cfg context expected types body env other = Returned (out, after) /\
      agree_on F final after.

Lemma nested_instruction_local : forall fuel,
  nested_region_local_prop fuel ->
  forall instruction afacts head env memory other local final,
    nested_instruction_accesses parameters facts RI JI (scalar_half iw Index) afacts instruction = Some head ->
    incl head accesses ->
    na_env_models iw base_env (Z.of_nat i) (Z.of_nat j) afacts env ->
    parameters_env_bound parameters values env ->
    agree_on F memory other ->
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory = Returned (local, final) ->
    exists after,
      eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env other = Returned (local, after) /\
      agree_on F final after.
Proof.
  intros fuel IH instruction afacts head env memory other local final Acc Incl Mod Bound Agree Run.
  destruct instruction as [id op operands | id view indices | view value indices | id view dim |
    id src ty | id src os ns ss ty | id op operands | op operands | cond ids types yes no |
    lower upper step induction args initial ids types body | id op operands | name];
    cbn [nested_instruction_accesses] in Acc; try discriminate;
    unfold eval_instruction_in_context in Run |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
  - destruct (lookup_scalars _ _); cbn in Run |- *; try discriminate.
    destruct (eval_scalar _ _ _); cbn in Run |- *; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run |- *; try discriminate.
    inversion Run; subst; exists other; auto.
  - destruct indices as [|x [|]]; try discriminate.
    destruct (find_iteration_view parameters view) as [[[position width] extent]|] eqn:Find; [|discriminate].
    injection Acc as <-.
    set (acc := {| na_position := position; na_width := width; na_write := false; na_expr := na_lookup afacts x |}).
    assert (Member : In acc accesses) by (apply Incl; left; reflexivity).
    destruct (lookup_runtime_view env view) as [binding|r| |r|r] eqn:View; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (lookup_scalars env [x]) as [args|r| |r|r] eqn:Args; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ memory _ _) as [v|r| |r|r] eqn:Load; cbn [bind_execution] in Run; try discriminate.
    destruct (runtime_load_layout _ _ _ _ _ _ _ Load) as [d [offset [Layout Resolve]]].
    destruct (parameters_argument_layout iw cfg parameters schema values entries view position width extent env contract Find Bound)
      as [binding' [view' [EnvView' [Layout' [Argument [Element [Offset [_ Strides]]]]]]]].
    pose proof (lookup_runtime_view_some _ _ _ View) as EnvView.
    rewrite EnvView in EnvView'; injection EnvView' as <-.
    rewrite Layout in Layout'; injection Layout' as <-.
    assert (Within : bytes_within F (view_allocation d) offset (view_element d)).
    { intros k K; unfold F, footprint_union; apply orb_true_iff; left.
      exact (na_read_access_bytes acc x afacts env i j d args offset Member eq_refl eq_refl Argument Offset Strides Element RowBound ColBound Mod Args Resolve k K). }
    rewrite (memref_load_local _ _ _ memory other binding args d offset F v Layout Resolve Within Agree Load); cbn [bind_execution].
    destruct (bind_fresh _ _ _); cbn [bind_execution] in Run |- *; try discriminate.
    inversion Run; subst; exists other; auto.
  - destruct indices as [|x [|]]; try discriminate.
    destruct (find_iteration_view parameters view) as [[[position width] extent]|] eqn:Find; [|discriminate].
    injection Acc as <-.
    set (acc := {| na_position := position; na_width := width; na_write := true; na_expr := na_lookup afacts x |}).
    assert (Member : In acc accesses) by (apply Incl; left; reflexivity).
    destruct (lookup_runtime_view env view) as [binding|r| |r|r] eqn:View; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (lookup_binding env value) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (lookup_scalars env [x]) as [args|r| |r|r] eqn:Args; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ memory _ _ _) as [m'|r| |r|r] eqn:Store; cbn [bind_execution] in Run; try discriminate.
    injection Run as <- ->.
    destruct (runtime_store_layout _ _ _ _ _ _ _ _ Store) as [d [offset [Layout Resolve]]].
    destruct (parameters_argument_layout iw cfg parameters schema values entries view position width extent env contract Find Bound)
      as [binding' [view' [EnvView' [Layout' [Argument [Element [Offset [_ Strides]]]]]]]].
    pose proof (lookup_runtime_view_some _ _ _ View) as EnvView.
    rewrite EnvView in EnvView'; injection EnvView' as <-.
    rewrite Layout in Layout'; injection Layout' as <-.
    destruct (nested_checked_store acc Member eq_refl) as [[e [Expr _]] _].
    assert (Within : bytes_within F (view_allocation d) offset (view_element d)).
    { intros k K; unfold F, footprint_union; apply orb_true_iff; right.
      exact (na_written_access_bytes acc e x afacts env i j d args offset Member eq_refl Expr Expr Argument Offset Strides Element RowBound ColBound Mod Args Resolve k K). }
    destruct (memref_store_local _ _ _ memory other binding args v final d offset F Layout Resolve Within Agree Store)
      as [after [Other Same]].
    rewrite Other; cbn [bind_execution]; exists after; auto.
  - destruct (lookup_runtime_view _ _); cbn in Run |- *; try discriminate.
    destruct (lookup_scalar _ _); cbn in Run |- *; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn in Run |- *; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run |- *; try discriminate.
    inversion Run; subst; exists other; auto.
  - destruct (bind_binding_result_transport env id (eval_runtime_view_cast iw env src ty) memory other local final Run)
      as [-> Other].
    exists other; auto.
  - destruct (nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts yes) as [ayes|] eqn:Ayes; [|discriminate].
    destruct (nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts no) as [ano|] eqn:Ano; [|discriminate].
    injection Acc as <-.
    destruct (lookup_scalar env cond) as [v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Run |- *.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (bits =? 0); unfold check_typed_region_result in Run |- *.
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types no env memory) as [[vs w]|r| |r|r] eqn:Br;
        cbn [bind_execution] in Run; try discriminate.
      destruct (IH YieldExit types no afacts ano env memory other vs w Ano
        (fun a Ha => Incl a (in_or_app _ _ _ (or_intror Ha))) Mod Bound Agree Br) as [after [Br' Same]].
      rewrite Br'; cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in Run |- *; [|discriminate].
      destruct (bind_runtime_values env ids vs); cbn [bind_execution] in Run |- *; try discriminate.
      inversion Run; subst; exists after; auto.
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types yes env memory) as [[vs w]|r| |r|r] eqn:Br;
        cbn [bind_execution] in Run; try discriminate.
      destruct (IH YieldExit types yes afacts ayes env memory other vs w Ayes
        (fun a Ha => Incl a (in_or_app _ _ _ (or_introl Ha))) Mod Bound Agree Br) as [after [Br' Same]].
      rewrite Br'; cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in Run |- *; [|discriminate].
      destruct (bind_runtime_values env ids vs); cbn [bind_execution] in Run |- *; try discriminate.
      inversion Run; subst; exists after; auto.
  - destruct (lookup_scalar env lower) as [lo_v|r| |r|r] eqn:Llo; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (lookup_scalar env upper) as [hi_v|r| |r|r] eqn:Lhi; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (lookup_scalar env step) as [st_v|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (lookup_bindings env initial) as [init_vs|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (Nat.eqb (Datatypes.length args) (Datatypes.length types) && Nat.eqb (Datatypes.length ids) (Datatypes.length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Run |- *.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo_v; hi_v; st_v] && runtime_arguments_check iw types init_vs) eqn:Chk; [|discriminate].
    destruct lo_v as [tlo lo_bits|], hi_v as [thi hi_bits|], st_v as [tst st_bits|]; try discriminate.
    destruct (0 <? signed_bits iw Index st_bits) eqn:StPos; [|discriminate]; apply Z.ltb_lt in StPos.
    destruct tlo, thi; cbn [scalar_arguments_check value_type scalar_type_eqb andb] in Chk; rewrite ?andb_false_r in Chk; try discriminate.
    assert (Elo : env lower = Some (ScalarBinding (Bits Index lo_bits)))
      by (unfold lookup_scalar in Llo; destruct (env lower) as [[]|]; try discriminate; injection Llo as ->; reflexivity).
    assert (Ehi : env upper = Some (ScalarBinding (Bits Index hi_bits)))
      by (unfold lookup_scalar in Lhi; destruct (env upper) as [[]|]; try discriminate; injection Lhi as ->; reflexivity).
    match type of Run with
    | context [run_typed_for fuel iw ?ck ?cb ?lo ?hi ?st ?vs memory] =>
      destruct (run_typed_for fuel iw ck cb lo hi st vs memory) as [[out w]|r| |r|r] eqn:Hl;
      cbn [bind_execution] in Run; try discriminate;
      destruct (run_typed_for_local _ fuel ck cb lo lo hi st vs memory other out w StPos ltac:(lia)) as [after [Hl' Same]];
      [|exact Agree|exact Hl|];
      [intros iv carried m n next w' Hiv Ag Ebody; cbn beta in Ebody |- *;
       destruct (bind_runtime_values env (induction :: args) (ScalarBinding (make_bits iw Index iv) :: carried))
         as [loc|r| |r|r] eqn:Hb; cbn [bind_execution] in Ebody |- *; try discriminate;
       pose proof (bind_runtime_values_preserves_existing _ _ _ _ Hb) as Pres;
       eapply IH; [exact Acc | exact Incl |
                   eapply na_enter_loop_facts_sound; [lia | lia | exact Mod | exact Elo | exact Ehi | exact Hiv | exact Hb] |
                   eapply parameters_env_bound_preserved; eassumption | exact Ag | exact Ebody]|];
      rewrite Hl'; cbn [bind_execution];
      destruct (bind_runtime_values env ids out); cbn [bind_execution] in Run |- *; try discriminate;
      inversion Run; subst; exists after; auto
    end.
  - destruct (lookup_bindings _ _); cbn in Run |- *; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn in Run |- *; try discriminate.
    destruct (bind_fresh _ _ _); cbn in Run |- *; try discriminate.
    inversion Run; subst; exists other; auto.
Qed.

Theorem nested_region_local : forall fuel, nested_region_local_prop fuel.
Proof.
  induction fuel as [|fuel IH]; intros expected types body afacts tail env memory other out final Acc Incl Mod Bound Agree Run;
    cbn [eval_region_in_context] in Run |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
  destruct body as [kind ids | instruction following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in Run |- *.
    destruct (lookup_bindings env ids) as [vals|r| |r|r]; cbn [bind_execution] in Run |- *; try discriminate.
    destruct (runtime_arguments_check iw types vals); cbn [bind_execution] in Run |- *; [|discriminate].
    inversion Run; subst; exists other; auto.
  - cbn [nested_region_accesses] in Acc.
    destruct (nested_instruction_accesses parameters facts RI JI (scalar_half iw Index) afacts instruction) as [head|] eqn:Head; [|discriminate].
    destruct (nested_region_accesses parameters facts RI JI (scalar_half iw Index) (na_instruction_facts afacts instruction) following) as [rest|] eqn:Rest; [|discriminate].
    injection Acc as <-.
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local mid]|r| |r|r] eqn:Step; cbn [bind_execution] in Run; try discriminate.
    destruct (nested_instruction_local fuel IH instruction afacts head env memory other local mid
      Head (fun a Ha => Incl a (in_or_app _ _ _ (or_introl Ha))) Mod Bound Agree Step) as [after1 [Step' Agree']].
    rewrite Step'; cbn [bind_execution].
    eapply IH; [exact Rest | intros a Ha; apply Incl, in_or_app; right; exact Ha |
                eapply na_instruction_facts_sound; eassumption |
                eapply parameters_env_bound_preserved; [eapply structured_instruction_preserves_existing; exact Step | exact Bound] |
                exact Agree' | exact Run].
Qed.
End NestedWalk.

Variables (context : thread_execution_context) (body : structured_region)
  (outer inner : nat) (lo1 s1 lo2 s2 : Z) (rows width : nat) (afacts : na_facts).
Hypothesis parameters_bound : parameters_env_bound parameters values base_env.
Hypothesis seeds : forall p,
  interchange_guard base_env outer inner rows width p = true ->
  na_env_models iw base_env (Z.of_nat (fst p)) (Z.of_nat (snd p)) afacts
    (nested_interchange_env base_env outer inner lo1 s1 lo2 s2 p).
Hypothesis walked : nested_region_accesses parameters facts RI JI (scalar_half iw Index) afacts body = Some accesses.
Hypothesis rows_bound : Z.of_nat rows <= RI + 1.
Hypothesis width_bound : Z.of_nat width <= JI + 1.

Lemma nested_interchange_start : forall i j,
  interchange_guard base_env outer inner rows width (i, j) = true ->
  Z.of_nat i <= RI /\ Z.of_nat j <= JI /\
  parameters_env_bound parameters values (nested_interchange_env base_env outer inner lo1 s1 lo2 s2 (i, j)).
Proof.
  intros i j Guard; pose proof Guard as Spec; apply interchange_guard_spec in Spec.
  destruct Spec as [I [J [Distinct [OuterFresh InnerFresh]]]].
  split; [lia | split; [lia |]].
  intros position id ty Param; destruct (parameters_bound position id ty Param) as [v [Hv Bound]].
  exists v; split; [exact Hv | unfold nested_interchange_env].
  destruct (Nat.eqb_spec id inner) as [->|_]; [congruence|].
  destruct (Nat.eqb_spec id outer) as [->|_]; [congruence | exact Bound].
Qed.

Theorem nested_interchange_footprint_law :
  forall fuel,
    iteration_footprint_law
      (nested_interchange_step fuel iw cfg context body base_env outer inner lo1 s1 lo2 s2 rows width)
      (nested_reads base_env values accesses)
      (nested_writes base_env values accesses).
Proof.
  intros fuel; constructor.
  - intros [i j] memory final Step; unfold nested_interchange_step in Step.
    destruct (interchange_guard base_env outer inner rows width (i, j)) eqn:Guard; [|discriminate].
    destruct (eval_region_in_context fuel iw cfg context YieldExit [] body _ memory)
      as [[out after]|r| |r|r] eqn:Run; cbn [bind_execution] in Step; try discriminate.
    injection Step as <-.
    destruct (nested_interchange_start i j Guard) as [I [J Bound]].
    exact (nested_region_frame context i j I J fuel YieldExit [] body afacts accesses _ memory out after
      walked (fun x X => X) (seeds (i, j) Guard) Bound Run).
  - intros [i j] memory final other Step Agree; unfold nested_interchange_step in Step |- *.
    destruct (interchange_guard base_env outer inner rows width (i, j)) eqn:Guard; [|discriminate].
    destruct (eval_region_in_context fuel iw cfg context YieldExit [] body _ memory)
      as [[out written]|r| |r|r] eqn:Run; cbn [bind_execution] in Step; try discriminate.
    injection Step as ->.
    destruct (nested_interchange_start i j Guard) as [I [J Bound]].
    destruct (nested_region_local context i j I J fuel YieldExit [] body afacts accesses _ memory other out final
      walked (fun x X => X) (seeds (i, j) Guard) Bound Agree Run) as [after [Other Same]].
    rewrite Other; cbn [bind_execution]; exists after; split; [reflexivity|].
    eapply agree_on_subset; [|exact Same]; intros id address Member; unfold footprint_union; rewrite Member, orb_true_r; reflexivity.
Qed.
End NestedContract.
