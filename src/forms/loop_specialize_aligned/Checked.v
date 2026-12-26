(** * Checked decoded soundness and path certification for [loop.specialize_aligned].
    Certifies all 6 exact specialization modes ([drop_empty_loop], [fold_unit_loop],
    [specialize_if], [fold_compare], [fold_select], [fold_compare_select]) at
    arbitrary region-tail paths through sequential instructions, enclosing void
    [ForInstruction]s, and enclosing [IfInstruction]s. Proof terms are opaque
    [Qed.] lemmas placed strictly inside [Some] so [vm_compute] reduces cleanly. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics MixedOperands
  ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured Structured
  StructuredIR SequenceAdmission FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import
  base.Deciders
  memory.RankOneAccess
  admission.LoopAdmission
  admission.ProgramAdmission
  admission.MappedLoopAdmission
  admission.PreciseContextualAdmission
  contextual.ContextualAdmission
  contextual.ContextualValueAdmission
  execution.StructuredEquality
  execution.StructuredFuelMonotonicity
  execution.TerminalValueLoopExecution
  execution.OrdinaryLoopResults
  execution.RegionComparison
  rewrite.AdmittedReplacement
  rewrite.AdmittedLoopContext.
From Kcert.Forms.loop_specialize_aligned Require Import Rewrite.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Decoded SSA identifiers, substitution, splicing, and environment lemmas *)

Definition index_operand_ids (o : index_operand) : list nat :=
  match o with
  | StaticIndex _ => []
  | DynamicIndex id => [id]
  end.

Definition index_operands_ids (os : list index_operand) : list nat :=
  List.concat (map index_operand_ids os).

Definition subst_id (old new x : nat) : nat :=
  if Nat.eqb x old then new else x.

Definition subst_index_operand (old new : nat) (o : index_operand) : index_operand :=
  match o with
  | StaticIndex z => StaticIndex z
  | DynamicIndex id => DynamicIndex (subst_id old new id)
  end.

Definition instr_top_defs (i : structured_instruction) : list nat :=
  match i with
  | ScalarInstruction r _ _
  | LoadInstruction r _ _
  | DimInstruction r _ _
  | CastInstruction r _ _
  | SubViewInstruction r _ _ _ _ _
  | GpuIdentityInstruction r _ _
  | FloatingInstruction r _ _ => [r]
  | IfInstruction _ rs _ _ _
  | ForInstruction _ _ _ _ _ _ rs _ _ => rs
  | StoreInstruction _ _ _
  | BarrierInstruction _ _
  | UnsupportedInstruction _ => []
  end.

Fixpoint region_top_defs (r : structured_region) : list nat :=
  match r with
  | RegionEnd _ _ => []
  | RegionDo i rest => instr_top_defs i ++ region_top_defs rest
  end.

Fixpoint region_all_ids (r : structured_region) {struct r} : list nat :=
  match r with
  | RegionEnd _ vals => vals
  | RegionDo i rest => instruction_all_ids i ++ region_all_ids rest
  end
with instruction_all_ids (i : structured_instruction) {struct i} : list nat :=
  match i with
  | ScalarInstruction r _ ops => r :: ops
  | LoadInstruction r v idx => r :: v :: idx
  | StoreInstruction v val idx => v :: val :: idx
  | DimInstruction r v d => [r; v; d]
  | CastInstruction r s _ => [r; s]
  | SubViewInstruction r s os ns ss _ =>
      r :: s :: index_operands_ids os ++ index_operands_ids ns ++ index_operands_ids ss
  | GpuIdentityInstruction r _ ops => r :: ops
  | BarrierInstruction _ ops => ops
  | IfInstruction cond rs _ yes no =>
      cond :: rs ++ region_all_ids yes ++ region_all_ids no
  | ForInstruction lo hi st iv args init rs _ body =>
      lo :: hi :: st :: iv :: args ++ init ++ rs ++ region_all_ids body
  | FloatingInstruction r _ ops => r :: ops
  | UnsupportedInstruction _ => []
  end.

Fixpoint region_binds_id (id : nat) (r : structured_region) {struct r} : bool :=
  match r with
  | RegionEnd _ _ => false
  | RegionDo i rest => instruction_binds_id id i || region_binds_id id rest
  end
with instruction_binds_id (id : nat) (i : structured_instruction) {struct i} : bool :=
  match i with
  | ScalarInstruction r _ _
  | LoadInstruction r _ _
  | DimInstruction r _ _
  | CastInstruction r _ _
  | SubViewInstruction r _ _ _ _ _
  | GpuIdentityInstruction r _ _
  | FloatingInstruction r _ _ => Nat.eqb id r
  | StoreInstruction _ _ _
  | BarrierInstruction _ _
  | UnsupportedInstruction _ => false
  | IfInstruction _ rs _ yes no =>
      in_nat_listb id rs || region_binds_id id yes || region_binds_id id no
  | ForInstruction _ _ _ iv args _ rs _ body =>
      Nat.eqb id iv || in_nat_listb id args || in_nat_listb id rs || region_binds_id id body
  end.

Fixpoint subst_region (old new : nat) (r : structured_region) {struct r} : structured_region :=
  match r with
  | RegionEnd kind vals => RegionEnd kind (map (subst_id old new) vals)
  | RegionDo i rest => RegionDo (subst_instruction old new i) (subst_region old new rest)
  end
with subst_instruction (old new : nat) (i : structured_instruction) {struct i} : structured_instruction :=
  match i with
  | ScalarInstruction r op ops => ScalarInstruction r op (map (subst_id old new) ops)
  | LoadInstruction r v idx => LoadInstruction r (subst_id old new v) (map (subst_id old new) idx)
  | StoreInstruction v val idx =>
      StoreInstruction (subst_id old new v) (subst_id old new val) (map (subst_id old new) idx)
  | DimInstruction r v d => DimInstruction r (subst_id old new v) (subst_id old new d)
  | CastInstruction r s ty => CastInstruction r (subst_id old new s) ty
  | SubViewInstruction r s os ns ss ty =>
      SubViewInstruction r (subst_id old new s)
        (map (subst_index_operand old new) os)
        (map (subst_index_operand old new) ns)
        (map (subst_index_operand old new) ss) ty
  | GpuIdentityInstruction r op ops => GpuIdentityInstruction r op (map (subst_id old new) ops)
  | BarrierInstruction op ops => BarrierInstruction op (map (subst_id old new) ops)
  | IfInstruction cond rs ts yes no =>
      IfInstruction (subst_id old new cond) rs ts
        (subst_region old new yes) (subst_region old new no)
  | ForInstruction lo hi st iv args init rs ts body =>
      ForInstruction (subst_id old new lo) (subst_id old new hi) (subst_id old new st)
        iv args (map (subst_id old new) init) rs ts (subst_region old new body)
  | FloatingInstruction r op ops => FloatingInstruction r op (map (subst_id old new) ops)
  | UnsupportedInstruction name => UnsupportedInstruction name
  end.

Fixpoint splice_region (prefix following : structured_region) : option structured_region :=
  match prefix with
  | RegionEnd YieldExit [] => Some following
  | RegionEnd _ _ => None
  | RegionDo i rest =>
      match splice_region rest following with
      | Some next => Some (RegionDo i next)
      | None => None
      end
  end.

Lemma in_nat_listb_spec : forall x xs,
  in_nat_listb x xs = true <-> In x xs.
Proof.
  intros x xs; unfold in_nat_listb; rewrite existsb_exists; split.
  - intros [y [Hin Heq]]; apply Nat.eqb_eq in Heq; subst; exact Hin.
  - intros Hin; exists x; split; [exact Hin | apply Nat.eqb_refl].
Qed.

Lemma in_nat_listb_false : forall x xs,
  in_nat_listb x xs = false <-> ~ In x xs.
Proof.
  intros x xs; rewrite <- not_true_iff_false, in_nat_listb_spec; reflexivity.
Qed.

Lemma disjoint_nat_listsb_spec : forall xs ys,
  disjoint_nat_listsb xs ys = true <-> (forall x, In x xs -> ~ In x ys).
Proof.
  intros xs ys; unfold disjoint_nat_listsb; rewrite forallb_forall; split.
  - intros H x Hin Hiny; specialize (H x Hin); rewrite negb_true_iff in H;
      apply in_nat_listb_false in H; contradiction.
  - intros H x Hin; rewrite negb_true_iff, in_nat_listb_false; apply H; exact Hin.
Qed.

Lemma disjoint_nat_listsb_app : forall xs1 xs2 ys,
  disjoint_nat_listsb (xs1 ++ xs2) ys = true ->
  disjoint_nat_listsb xs1 ys = true /\ disjoint_nat_listsb xs2 ys = true.
Proof.
  intros xs1 xs2 ys H; rewrite !disjoint_nat_listsb_spec in *; split; intros x Hin;
    apply H; apply in_or_app; auto.
Qed.

Lemma subst_region_top_defs : forall old new r,
  region_top_defs (subst_region old new r) = region_top_defs r.
Proof.
  intros old new; induction r as [kind vals|i rest IH]; [reflexivity|].
  cbn [subst_region region_top_defs]; rewrite IH; destruct i; reflexivity.
Qed.

Lemma eval_instruction_env_frame : forall iw cfg context fuel run i env mem local final x,
  eval_instruction_in_context iw cfg context fuel run i env mem = Returned (local, final) ->
  ~ In x (instr_top_defs i) ->
  local x = env x.
Proof.
  intros iw cfg context fuel run i env mem local final x H Hout.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct i; cbn [instr_top_defs] in Hout.
  - destruct (lookup_scalars env operands); cbn [bind_execution] in H; try discriminate.
    destruct (eval_scalar iw operation _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hout; left; symmetry; exact Heq].
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hout; left; symmetry; exact Heq].
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_binding env value); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; reflexivity.
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env dimension); cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hout; left; symmetry; exact Heq].
  - eapply bind_binding_result_frame; [exact H | intro Heq; apply Hout; left; symmetry; exact Heq].
  - eapply bind_binding_result_frame; [exact H | intro Heq; apply Hout; left; symmetry; exact Heq].
  - destruct context; try discriminate.
    destruct (lookup_scalars env operands); cbn [bind_execution] in H; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hout; left; symmetry; exact Heq].
  - discriminate.
  - destruct (lookup_scalar env condition); cbn [bind_execution] in H; try discriminate.
    unfold bind_instruction_results in H.
    destruct (eval_runtime_if _ _ _ _ _ _) as [[vals m]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (bind_runtime_values env results vals) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply bind_runtime_values_frame; [exact Eb | exact Hout].
  - destruct (lookup_scalar env lower); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env upper); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env step); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_bindings env initial); cbn [bind_execution] in H; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); try discriminate.
    unfold bind_instruction_results in H.
    destruct (eval_runtime_for _ _ _ _ _ _ _ _ _) as [[vals m]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (bind_runtime_values env results vals) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply bind_runtime_values_frame; [exact Eb | exact Hout].
  - destruct (lookup_bindings env operands); cbn [bind_execution] in H; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _) as [next|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; eapply bind_fresh_frame; [exact Eb | intro Heq; apply Hout; left; symmetry; exact Heq].
  - discriminate.
Qed.

(** ** 2. Memory initialization monotonicity for any completed region *)

Lemma eval_instruction_memory_initialized_extension :
  forall iw cfg context fuel run i env mem local final,
    (forall expected types r e m out mf,
       run expected types r e m = Returned (out, mf) ->
       memory_initialized_extension m mf) ->
    eval_instruction_in_context iw cfg context fuel run i env mem = Returned (local, final) ->
    memory_initialized_extension mem final.
Proof.
  intros iw cfg context fuel run i env mem local final Hrun H.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in H; try discriminate.
  destruct i.
  - destruct (lookup_scalars env operands); cbn [bind_execution] in H; try discriminate.
    destruct (eval_scalar iw operation _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view env view) as [d|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_binding env value) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) mem d args v)
      as [m'|r| |r|r] eqn:Est; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; clear H.
    rewrite runtime_store_erasure_equation in Est.
    destruct (runtime_view_check d); [|discriminate].
    destruct (runtime_view_layout d) as [desc|]; [|discriminate].
    destruct (runtime_store_value d v) as [sc|r| |r|r]; cbn [bind_execution] in Est; try discriminate.
    eapply memref_store_initialized_extension; exact Est.
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env dimension); cbn [bind_execution] in H; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - rewrite (bind_binding_result_memory _ _ _ _ _ _ H); apply memory_initialized_extension_refl.
  - rewrite (bind_binding_result_memory _ _ _ _ _ _ H); apply memory_initialized_extension_refl.
  - destruct context; try discriminate.
    destruct (lookup_scalars env operands); cbn [bind_execution] in H; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - discriminate.
  - destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in H.
    destruct (scalar_arguments_check iw [Integer W1] [v]); cbn [bind_execution] in H; try discriminate.
    destruct v as [ty z|ty]; cbn [bind_execution] in H; try discriminate.
    unfold check_typed_region_result in H.
    destruct (z =? 0)%Z;
      match type of H with
      | context [run YieldExit ?ts ?br env mem] =>
          destruct (run YieldExit ts br env mem) as [[vals m']|r| |r|r] eqn:Ebr;
            cbn [bind_execution] in H; try discriminate;
          destruct (runtime_arguments_check iw ts vals); cbn [bind_execution] in H; try discriminate;
          destruct (bind_runtime_values env results vals); cbn [bind_execution] in H; try discriminate;
          inversion H; subst; eapply Hrun; exact Ebr
      end.
  - destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_scalar env step) as [st|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (lookup_bindings env initial) as [vals|r| |r|r]; cbn [bind_execution] in H; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); try discriminate.
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in H.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; st] && runtime_arguments_check iw types vals);
      cbn [bind_execution] in H; try discriminate.
    destruct lo, hi, st; cbn [bind_execution] in H; try discriminate.
    destruct (0 <? signed_bits iw Index bits1)%Z; cbn [bind_execution] in H; try discriminate.
    destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ vals mem)
      as [[out m']|r| |r|r] eqn:Eloop; cbn [bind_execution] in H; try discriminate.
    destruct (bind_runtime_values env results out); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; clear H.
    eapply run_typed_for_preserves_memory_predicate with (P := memory_initialized_extension mem).
    3: exact Eloop.
    2: apply memory_initialized_extension_refl.
    intros iv vs m ys n Hm Hiter; cbn beta in Hiter.
    destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: vs))
      as [local_iv|r| |r|r]; cbn [bind_execution] in Hiter; try discriminate.
    eapply memory_initialized_extension_trans; [exact Hm | eapply Hrun; exact Hiter].
  - destruct (lookup_bindings env operands); cbn [bind_execution] in H; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn [bind_execution] in H; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - discriminate.
Qed.

Lemma eval_region_memory_initialized_extension :
  forall fuel iw cfg context expected types r env mem out final,
    eval_region_in_context fuel iw cfg context expected types r env mem = Returned (out, final) ->
    memory_initialized_extension mem final.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types r env mem out final H;
    cbn [eval_region_in_context] in H;
    destruct (check_execution_context iw context) as [[]|res| |res|res]; cbn [bind_execution] in H; try discriminate.
  destruct r as [kind ids|i rest].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in H.
    destruct (lookup_bindings env ids); cbn [bind_execution] in H; try discriminate.
    destruct (runtime_arguments_check iw types _); cbn [bind_execution] in H; try discriminate.
    inversion H; subst; apply memory_initialized_extension_refl.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env mem)
      as [[local state]|res| |res|res] eqn:Einst; cbn [bind_execution] in H; try discriminate.
    eapply memory_initialized_extension_trans.
    + eapply eval_instruction_memory_initialized_extension; [intros; eapply IH; eassumption | exact Einst].
    + eapply IH; exact H.
Qed.

(** ** 3. Environment coincidence and substitution semantics *)

Lemma lookup_scalars_agree : forall xs env1 env2,
  (forall x, In x xs -> env1 x = env2 x) ->
  lookup_scalars env1 xs = lookup_scalars env2 xs.
Proof.
  induction xs as [|x xs IH]; intros env1 env2 H; [reflexivity|].
  cbn [lookup_scalars]; rewrite (H x (or_introl eq_refl)).
  destruct (env2 x) as [[v| | |]|]; try reflexivity.
  rewrite (IH env1 env2 (fun y Hy => H y (or_intror Hy))); reflexivity.
Qed.

Lemma lookup_bindings_agree : forall xs env1 env2,
  (forall x, In x xs -> env1 x = env2 x) ->
  lookup_bindings env1 xs = lookup_bindings env2 xs.
Proof.
  induction xs as [|x xs IH]; intros env1 env2 H; [reflexivity|].
  cbn [lookup_bindings]; rewrite (H x (or_introl eq_refl)).
  destruct (env2 x); [|reflexivity].
  rewrite (IH env1 env2 (fun y Hy => H y (or_intror Hy))); reflexivity.
Qed.

Lemma resolve_index_operands_agree : forall os iw env1 env2,
  (forall x, In x (index_operands_ids os) -> env1 x = env2 x) ->
  resolve_index_operands iw env1 os = resolve_index_operands iw env2 os.
Proof.
  induction os as [|o os IH]; intros iw env1 env2 H; [reflexivity|].
  cbn [resolve_index_operands].
  assert (Ho : resolve_index_operand iw env1 o = resolve_index_operand iw env2 o).
  { destruct o as [z|id]; [reflexivity|].
    cbn [resolve_index_operand]; rewrite (H id); [reflexivity|].
    unfold index_operands_ids; cbn; left; reflexivity. }
  rewrite Ho; destruct (resolve_index_operand iw env2 o); cbn [bind_execution]; try reflexivity.
  rewrite (IH iw env1 env2); [reflexivity|].
  intros x Hx; apply H; unfold index_operands_ids in *; cbn; apply in_or_app; right; exact Hx.
Qed.

Lemma bind_fresh_agree : forall env1 env2 id v e1,
  env1 id = env2 id ->
  bind_fresh env1 id v = Returned e1 ->
  exists e2, bind_fresh env2 id v = Returned e2 /\
    (forall x, x = id \/ env1 x = env2 x -> e1 x = e2 x).
Proof.
  intros env1 env2 id v e1 Hid Hb.
  unfold bind_fresh in *; rewrite <- Hid.
  destruct (env1 id); [discriminate|].
  inversion Hb; subst; eexists; split; [reflexivity|].
  intros x [-> | Hx].
  - rewrite Nat.eqb_refl; reflexivity.
  - destruct (Nat.eqb x id); [reflexivity | exact Hx].
Qed.

Lemma bind_runtime_values_agree : forall ids vs env1 env2 e1,
  (forall x, In x ids -> env1 x = env2 x) ->
  bind_runtime_values env1 ids vs = Returned e1 ->
  exists e2, bind_runtime_values env2 ids vs = Returned e2 /\
    (forall x, In x ids \/ env1 x = env2 x -> e1 x = e2 x).
Proof.
  induction ids as [|id ids IH]; intros [|v vs] env1 env2 e1 Hids Hb; cbn [bind_runtime_values] in Hb; try discriminate.
  - inversion Hb; subst; exists env2; split; [reflexivity | intros x [Hin | Hx]; [contradiction | exact Hx]].
  - destruct (bind_fresh env1 id v) as [m1|r| |r|r] eqn:Eb; cbn [bind_execution] in Hb; try discriminate.
    destruct (bind_fresh_agree env1 env2 id v m1 (Hids id (or_introl eq_refl)) Eb) as [m2 [Eb2 Hm]].
    destruct (IH vs m1 m2 e1 (fun x Hx => Hm x (or_intror (Hids x (or_intror Hx)))) Hb) as [e2 [Ee2 He]].
    exists e2; split; [cbn [bind_runtime_values]; rewrite Eb2; cbn [bind_execution]; exact Ee2|].
    intros x [[<- | Hin] | Hx].
    + apply He; right; apply Hm; left; reflexivity.
    + apply He; left; exact Hin.
    + apply He; right; apply Hm; right; exact Hx.
Qed.

Lemma eval_instruction_env_agree :
  forall iw cfg context fuel (run1 run2 : region_runner) i env1 env2 mem local1 final,
    (forall expected types r e1 e2 m,
       (forall x, In x (region_all_ids r) -> e1 x = e2 x) ->
       forall out mf, run1 expected types r e1 m = Returned (out, mf) ->
       run2 expected types r e2 m = Returned (out, mf)) ->
    (forall x, In x (instruction_all_ids i) -> env1 x = env2 x) ->
    eval_instruction_in_context iw cfg context fuel run1 i env1 mem = Returned (local1, final) ->
    exists local2,
      eval_instruction_in_context iw cfg context fuel run2 i env2 mem = Returned (local2, final) /\
      (forall x, In x (instr_top_defs i) \/ env1 x = env2 x -> local1 x = local2 x).
Proof.
  intros iw cfg context fuel run1 run2 i env1 env2 mem local1 final Hrun Hids H.
  unfold eval_instruction_in_context in H |- *.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in H |- *; try discriminate.
  destruct i; cbn [instruction_all_ids instr_top_defs] in *.
  - rewrite (lookup_scalars_agree operands env1 env2 (fun x Hx => Hids x (or_intror Hx))) in H.
    destruct (lookup_scalars env2 operands); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_scalar iw operation _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (bind_fresh_agree env1 env2 result _ _ (Hids result (or_introl eq_refl)) Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; split; [reflexivity|].
    intros x [[<-|[]] | Hx]; apply He; auto.
  - unfold lookup_runtime_view in *; rewrite (Hids view (or_intror (or_introl eq_refl))) in H.
    rewrite (lookup_scalars_agree indices env1 env2 (fun x Hx => Hids x (or_intror (or_intror Hx)))) in H.
    destruct (match env2 view with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (lookup_scalars env2 indices); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (bind_fresh_agree env1 env2 result _ _ (Hids result (or_introl eq_refl)) Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; split; [reflexivity|].
    intros x [[<-|[]] | Hx]; apply He; auto.
  - unfold lookup_runtime_view, lookup_binding in *.
    rewrite (Hids view (or_introl eq_refl)) in H.
    rewrite (Hids value (or_intror (or_introl eq_refl))) in H.
    rewrite (lookup_scalars_agree indices env1 env2 (fun x Hx => Hids x (or_intror (or_intror Hx)))) in H.
    destruct (match env2 view with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 value with Some (ScalarBinding _) | Some (FloatingBinding _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (lookup_scalars env2 indices); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    inversion H; subst; exists env2; split; [reflexivity | intros x [[] | Hx]; exact Hx].
  - unfold lookup_runtime_view, lookup_scalar in *.
    rewrite (Hids view (or_intror (or_introl eq_refl))) in H.
    rewrite (Hids dimension (or_intror (or_intror (or_introl eq_refl)))) in H.
    destruct (match env2 view with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 dimension with Some (ScalarBinding _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (bind_fresh_agree env1 env2 result _ _ (Hids result (or_introl eq_refl)) Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; split; [reflexivity|].
    intros x [[<-|[]] | Hx]; apply He; auto.
  - unfold bind_binding_result, eval_runtime_view_cast, lookup_runtime_view in *.
    rewrite (Hids source (or_intror (or_introl eq_refl))) in H.
    destruct (match env2 source with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_cast _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (bind_fresh_agree env1 env2 result _ _ (Hids result (or_introl eq_refl)) Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; split; [reflexivity|].
    intros x [[<-|[]] | Hx]; apply He; auto.
  - unfold bind_binding_result, eval_runtime_view_subview, lookup_runtime_view in *.
    rewrite (Hids source (or_intror (or_introl eq_refl))) in H.
    rewrite (resolve_index_operands_agree offsets iw env1 env2
      (fun x Hx => Hids x (or_intror (or_intror (in_or_app _ _ _ (or_introl Hx)))))) in H.
    rewrite (resolve_index_operands_agree sizes iw env1 env2
      (fun x Hx => Hids x (or_intror (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hx)))))))) in H.
    rewrite (resolve_index_operands_agree steps iw env1 env2
      (fun x Hx => Hids x (or_intror (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hx)))))))) in H.
    destruct (match env2 source with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (resolve_index_operands iw env2 offsets); cbn [bind_execution] in H |- *; try discriminate.
    destruct (resolve_index_operands iw env2 sizes); cbn [bind_execution] in H |- *; try discriminate.
    destruct (resolve_index_operands iw env2 steps); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_subview _ _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (bind_fresh_agree env1 env2 result _ _ (Hids result (or_introl eq_refl)) Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; split; [reflexivity|].
    intros x [[<-|[]] | Hx]; apply He; auto.
  - destruct context; [discriminate|].
    rewrite (lookup_scalars_agree operands env1 env2 (fun x Hx => Hids x (or_intror Hx))) in H.
    destruct (lookup_scalars env2 operands); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (bind_fresh_agree env1 env2 result _ _ (Hids result (or_introl eq_refl)) Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; split; [reflexivity|].
    intros x [[<-|[]] | Hx]; apply He; auto.
  - discriminate.
  - unfold lookup_scalar in *; rewrite (Hids condition (or_introl eq_refl)) in H.
    destruct (match env2 condition with Some (ScalarBinding _) => _ | _ => _ end) as [v|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in H |- *.
    destruct (scalar_arguments_check iw [Integer W1] [v]); cbn [bind_execution] in H |- *; try discriminate.
    destruct v as [ty z|ty]; cbn [bind_execution] in H |- *; try discriminate.
    unfold check_typed_region_result in H |- *.
    destruct (z =? 0)%Z.
    + destruct (run1 YieldExit types no env1 mem) as [[vals m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in H; try discriminate.
      rewrite (Hrun YieldExit types no env1 env2 mem
        (fun x Hx => Hids x (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hx)))))) vals m' Ebr).
      cbn [bind_execution].
      destruct (runtime_arguments_check iw types vals); cbn [bind_execution] in H |- *; try discriminate.
      destruct (bind_runtime_values env1 results vals) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
      inversion H; subst.
      destruct (bind_runtime_values_agree results vals env1 env2 _
        (fun x Hx => Hids x (or_intror (in_or_app _ _ _ (or_introl Hx)))) Eb) as [e2 [Eb2 He]].
      exists e2; rewrite Eb2; cbn [bind_execution]; auto.
    + destruct (run1 YieldExit types yes env1 mem) as [[vals m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in H; try discriminate.
      rewrite (Hrun YieldExit types yes env1 env2 mem
        (fun x Hx => Hids x (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hx)))))) vals m' Ebr).
      cbn [bind_execution].
      destruct (runtime_arguments_check iw types vals); cbn [bind_execution] in H |- *; try discriminate.
      destruct (bind_runtime_values env1 results vals) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
      inversion H; subst.
      destruct (bind_runtime_values_agree results vals env1 env2 _
        (fun x Hx => Hids x (or_intror (in_or_app _ _ _ (or_introl Hx)))) Eb) as [e2 [Eb2 He]].
      exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - unfold lookup_scalar in *.
    rewrite (Hids lower (or_introl eq_refl)) in H.
    rewrite (Hids upper (or_intror (or_introl eq_refl))) in H.
    rewrite (Hids step (or_intror (or_intror (or_introl eq_refl)))) in H.
    rewrite (lookup_bindings_agree initial env1 env2
      (fun x Hx => Hids x (or_intror (or_intror (or_intror (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hx)))))))))) in H.
    destruct (match env2 lower with Some (ScalarBinding _) => _ | _ => _ end) as [lo|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 upper with Some (ScalarBinding _) => _ | _ => _ end) as [hi|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 step with Some (ScalarBinding _) => _ | _ => _ end) as [st|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (lookup_bindings env2 initial) as [vals|r| |r|r]; cbn [bind_execution] in H |- *; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); try discriminate.
    unfold bind_instruction_results in H |- *.
    destruct (eval_runtime_for fuel iw types
      (fun iv carried m => bind_execution (bind_runtime_values env1 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run1 YieldExit types body local m)) lo hi st vals mem)
      as [[out m']|r| |r|r] eqn:Eloop; cbn [bind_execution] in H; try discriminate.
    assert (Eloop2 : eval_runtime_for fuel iw types
      (fun iv carried m => bind_execution (bind_runtime_values env2 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run2 YieldExit types body local m)) lo hi st vals mem = Returned (out, m')).
    { eapply typed_for_evaluation_complete_more_fuel.
      3: exact Eloop.
      1: apply Nat.le_refl.
      intros iv carried m ys n Hiter; cbn beta in Hiter.
      destruct (bind_runtime_values env1 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        as [e1|r| |r|r] eqn:Eb1; cbn [bind_execution] in Hiter; try discriminate.
      destruct (bind_runtime_values_agree (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried) env1 env2 e1
        (fun x Hx => match Hx with
                     | or_introl Heq => Hids x (or_intror (or_intror (or_intror (or_introl Heq))))
                     | or_intror Ha => Hids x (or_intror (or_intror (or_intror (or_intror (in_or_app _ _ _ (or_introl Ha))))))
                     end) Eb1) as [e2 [Eb2 He]].
      rewrite Eb2; cbn [bind_execution].
      eapply Hrun; [|exact Hiter].
      intros x Hx; apply He; right; apply Hids.
      do 4 right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Hx. }
    rewrite Eloop2; cbn [bind_execution].
    destruct (bind_runtime_values env1 results out) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst.
    destruct (bind_runtime_values_agree results out env1 env2 _
      (fun x Hx => Hids x (or_intror (or_intror (or_intror (or_intror
        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hx))))))))))) Eb)
      as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - rewrite (lookup_bindings_agree operands env1 env2 (fun x Hx => Hids x (or_intror Hx))) in H.
    destruct (lookup_bindings env2 operands); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (bind_fresh_agree env1 env2 result _ _ (Hids result (or_introl eq_refl)) Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; split; [reflexivity|].
    intros x [[<-|[]] | Hx]; apply He; auto.
  - discriminate.
Qed.

Theorem eval_region_env_agree :
  forall fuel iw cfg context expected types r env1 env2 mem out final,
    (forall x, In x (region_all_ids r) -> env1 x = env2 x) ->
    eval_region_in_context fuel iw cfg context expected types r env1 mem = Returned (out, final) ->
    eval_region_in_context fuel iw cfg context expected types r env2 mem = Returned (out, final).
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types r env1 env2 mem out final Hids H;
    cbn [eval_region_in_context] in H |- *;
    destruct (check_execution_context iw context) as [[]|res| |res|res]; cbn [bind_execution] in H |- *; try discriminate.
  destruct r as [kind ids|i rest]; cbn [region_all_ids] in Hids.
  - rewrite <- (lookup_bindings_agree ids env1 env2 Hids); exact H.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env1 mem)
      as [[local1 state]|res| |res|res] eqn:Einst; cbn [bind_execution] in H; try discriminate.
    destruct (eval_instruction_env_agree iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      i env1 env2 mem local1 state
      (fun e t b e1 e2 m Ha o mf Hr => IH iw cfg context e t b e1 e2 m o mf Ha Hr)
      (fun x Hx => Hids x (in_or_app _ _ _ (or_introl Hx))) Einst)
      as [local2 [Einst2 Hlocal]].
    rewrite Einst2; cbn [bind_execution].
    eapply IH; [|exact H].
    intros x Hx; apply Hlocal; right; apply Hids; apply in_or_app; right; exact Hx.
Qed.

(** ** 4. SSA substitution soundness *)

Definition subst_env_rel (old new : nat) (env1 env2 : runtime_environment) : Prop :=
  env1 old = env2 new /\ (forall x, x <> old -> env1 x = env2 x).

Lemma subst_env_rel_lookup : forall old new env1 env2 x,
  subst_env_rel old new env1 env2 ->
  env1 x = env2 (subst_id old new x).
Proof.
  intros old new env1 env2 x [Hold Hother]; unfold subst_id.
  destruct (Nat.eqb x old) eqn:Ex.
  - apply Nat.eqb_eq in Ex; subst; exact Hold.
  - apply Nat.eqb_neq in Ex; apply Hother; exact Ex.
Qed.

Lemma lookup_scalars_subst : forall xs old new env1 env2,
  subst_env_rel old new env1 env2 ->
  lookup_scalars env1 xs = lookup_scalars env2 (map (subst_id old new) xs).
Proof.
  induction xs as [|x xs IH]; intros old new env1 env2 Hrel; [reflexivity|].
  cbn [map lookup_scalars]; rewrite (subst_env_rel_lookup old new env1 env2 x Hrel).
  destruct (env2 (subst_id old new x)) as [[v| | |]|]; try reflexivity.
  rewrite (IH old new env1 env2 Hrel); reflexivity.
Qed.

Lemma lookup_bindings_subst : forall xs old new env1 env2,
  subst_env_rel old new env1 env2 ->
  lookup_bindings env1 xs = lookup_bindings env2 (map (subst_id old new) xs).
Proof.
  induction xs as [|x xs IH]; intros old new env1 env2 Hrel; [reflexivity|].
  cbn [map lookup_bindings]; rewrite (subst_env_rel_lookup old new env1 env2 x Hrel).
  destruct (env2 (subst_id old new x)); [|reflexivity].
  rewrite (IH old new env1 env2 Hrel); reflexivity.
Qed.

Lemma resolve_index_operands_subst : forall os iw old new env1 env2,
  subst_env_rel old new env1 env2 ->
  resolve_index_operands iw env1 os = resolve_index_operands iw env2 (map (subst_index_operand old new) os).
Proof.
  induction os as [|o os IH]; intros iw old new env1 env2 Hrel; [reflexivity|].
  cbn [map resolve_index_operands].
  assert (Ho : resolve_index_operand iw env1 o = resolve_index_operand iw env2 (subst_index_operand old new o)).
  { destruct o as [z|id]; [reflexivity|].
    cbn [resolve_index_operand subst_index_operand]; rewrite (subst_env_rel_lookup old new env1 env2 id Hrel); reflexivity. }
  rewrite Ho; destruct (resolve_index_operand iw env2 _); cbn [bind_execution]; try reflexivity.
  rewrite (IH iw old new env1 env2 Hrel); reflexivity.
Qed.

Lemma subst_env_rel_bind_fresh : forall old new env1 env2 id v e1,
  subst_env_rel old new env1 env2 ->
  Nat.eqb old id = false ->
  Nat.eqb new id = false ->
  bind_fresh env1 id v = Returned e1 ->
  exists e2, bind_fresh env2 id v = Returned e2 /\ subst_env_rel old new e1 e2.
Proof.
  intros old new env1 env2 id v e1 [Hold Hother] Hne_old Hne_new Hb.
  apply Nat.eqb_neq in Hne_old, Hne_new.
  unfold bind_fresh in *.
  rewrite (Hother id ltac:(congruence)) in Hb.
  destruct (env2 id); [discriminate|].
  inversion Hb; subst; eexists; split; [reflexivity|].
  split.
  - rewrite (proj2 (Nat.eqb_neq old id) Hne_old), (proj2 (Nat.eqb_neq new id) Hne_new); exact Hold.
  - intros x Hx; destruct (Nat.eqb x id); [reflexivity | apply Hother; exact Hx].
Qed.

Lemma subst_env_rel_bind_runtime_values : forall ids vs old new env1 env2 e1,
  subst_env_rel old new env1 env2 ->
  in_nat_listb old ids = false ->
  in_nat_listb new ids = false ->
  bind_runtime_values env1 ids vs = Returned e1 ->
  exists e2, bind_runtime_values env2 ids vs = Returned e2 /\ subst_env_rel old new e1 e2.
Proof.
  induction ids as [|id ids IH]; intros [|v vs] old new env1 env2 e1 Hrel Hold Hnew Hb;
    cbn [bind_runtime_values] in Hb; try discriminate.
  - inversion Hb; subst; exists env2; split; [reflexivity | exact Hrel].
  - unfold in_nat_listb in Hold, Hnew; cbn [existsb] in Hold, Hnew.
    apply orb_false_iff in Hold as [Ho1 Ho2].
    apply orb_false_iff in Hnew as [Hn1 Hn2].
    destruct (bind_fresh env1 id v) as [m1|r| |r|r] eqn:Eb; cbn [bind_execution] in Hb; try discriminate.
    destruct (subst_env_rel_bind_fresh old new env1 env2 id v m1 Hrel Ho1 Hn1 Eb) as [m2 [Eb2 Hm]].
    destruct (IH vs old new m1 m2 e1 Hm Ho2 Hn2 Hb) as [e2 [Ee2 He]].
    exists e2; split; [cbn [bind_runtime_values]; rewrite Eb2; cbn [bind_execution]; exact Ee2 | exact He].
Qed.

Lemma eval_instruction_subst :
  forall iw cfg context fuel (run1 run2 : region_runner) old new i env1 env2 mem local1 final,
    (forall expected types r e1 e2 m,
       region_binds_id old r = false ->
       region_binds_id new r = false ->
       subst_env_rel old new e1 e2 ->
       forall out mf, run1 expected types r e1 m = Returned (out, mf) ->
       run2 expected types (subst_region old new r) e2 m = Returned (out, mf)) ->
    instruction_binds_id old i = false ->
    instruction_binds_id new i = false ->
    subst_env_rel old new env1 env2 ->
    eval_instruction_in_context iw cfg context fuel run1 i env1 mem = Returned (local1, final) ->
    exists local2,
      eval_instruction_in_context iw cfg context fuel run2 (subst_instruction old new i) env2 mem = Returned (local2, final) /\
      subst_env_rel old new local1 local2.
Proof.
  intros iw cfg context fuel run1 run2 old new i env1 env2 mem local1 final Hrun Hbo Hbn Hrel H.
  unfold eval_instruction_in_context in H |- *.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in H |- *; try discriminate.
  destruct i; cbn [subst_instruction instruction_binds_id] in *.
  - rewrite (lookup_scalars_subst operands old new env1 env2 Hrel) in H.
    destruct (lookup_scalars env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_scalar iw operation _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (subst_env_rel_bind_fresh old new env1 env2 result _ _ Hrel Hbo Hbn Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - unfold lookup_runtime_view in *; rewrite (subst_env_rel_lookup old new env1 env2 view Hrel) in H.
    rewrite (lookup_scalars_subst indices old new env1 env2 Hrel) in H.
    destruct (match env2 (subst_id old new view) with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (lookup_scalars env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (subst_env_rel_bind_fresh old new env1 env2 result _ _ Hrel Hbo Hbn Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - unfold lookup_runtime_view, lookup_binding in *.
    rewrite (subst_env_rel_lookup old new env1 env2 view Hrel) in H.
    rewrite (subst_env_rel_lookup old new env1 env2 value Hrel) in H.
    rewrite (lookup_scalars_subst indices old new env1 env2 Hrel) in H.
    destruct (match env2 (subst_id old new view) with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 (subst_id old new value) with Some (ScalarBinding _) | Some (FloatingBinding _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (lookup_scalars env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    inversion H; subst; exists env2; auto.
  - unfold lookup_runtime_view, lookup_scalar in *.
    rewrite (subst_env_rel_lookup old new env1 env2 view Hrel) in H.
    rewrite (subst_env_rel_lookup old new env1 env2 dimension Hrel) in H.
    destruct (match env2 (subst_id old new view) with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 (subst_id old new dimension) with Some (ScalarBinding _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (subst_env_rel_bind_fresh old new env1 env2 result _ _ Hrel Hbo Hbn Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - unfold bind_binding_result, eval_runtime_view_cast, lookup_runtime_view in *.
    rewrite (subst_env_rel_lookup old new env1 env2 source Hrel) in H.
    destruct (match env2 (subst_id old new source) with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_cast _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (subst_env_rel_bind_fresh old new env1 env2 result _ _ Hrel Hbo Hbn Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - unfold bind_binding_result, eval_runtime_view_subview, lookup_runtime_view in *.
    rewrite (subst_env_rel_lookup old new env1 env2 source Hrel) in H.
    rewrite (resolve_index_operands_subst offsets iw old new env1 env2 Hrel) in H.
    rewrite (resolve_index_operands_subst sizes iw old new env1 env2 Hrel) in H.
    rewrite (resolve_index_operands_subst steps iw old new env1 env2 Hrel) in H.
    destruct (match env2 (subst_id old new source) with Some (MemrefBinding _) | Some (FloatingMemrefBinding _ _) => _ | _ => _ end);
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (resolve_index_operands iw env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (resolve_index_operands iw env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (resolve_index_operands iw env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_runtime_memref_subview _ _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (subst_env_rel_bind_fresh old new env1 env2 result _ _ Hrel Hbo Hbn Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - destruct context; [discriminate|].
    rewrite (lookup_scalars_subst operands old new env1 env2 Hrel) in H.
    destruct (lookup_scalars env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (subst_env_rel_bind_fresh old new env1 env2 result _ _ Hrel Hbo Hbn Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - discriminate.
  - repeat rewrite orb_false_iff in Hbo, Hbn.
    destruct Hbo as [[Hbo_rs Hbo_yes] Hbo_no], Hbn as [[Hbn_rs Hbn_yes] Hbn_no].
    unfold lookup_scalar in *; rewrite (subst_env_rel_lookup old new env1 env2 condition Hrel) in H.
    destruct (match env2 (subst_id old new condition) with Some (ScalarBinding _) => _ | _ => _ end) as [v|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in H |- *.
    destruct (scalar_arguments_check iw [Integer W1] [v]); cbn [bind_execution] in H |- *; try discriminate.
    destruct v as [ty z|ty]; cbn [bind_execution] in H |- *; try discriminate.
    unfold check_typed_region_result in H |- *.
    destruct (z =? 0)%Z.
    + destruct (run1 YieldExit types no env1 mem) as [[vals m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in H; try discriminate.
      rewrite (Hrun YieldExit types no env1 env2 mem Hbo_no Hbn_no Hrel vals m' Ebr); cbn [bind_execution].
      destruct (runtime_arguments_check iw types vals); cbn [bind_execution] in H |- *; try discriminate.
      destruct (bind_runtime_values env1 results vals) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
      inversion H; subst.
      destruct (subst_env_rel_bind_runtime_values results vals old new env1 env2 _ Hrel Hbo_rs Hbn_rs Eb) as [e2 [Eb2 He]].
      exists e2; rewrite Eb2; cbn [bind_execution]; auto.
    + destruct (run1 YieldExit types yes env1 mem) as [[vals m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in H; try discriminate.
      rewrite (Hrun YieldExit types yes env1 env2 mem Hbo_yes Hbn_yes Hrel vals m' Ebr); cbn [bind_execution].
      destruct (runtime_arguments_check iw types vals); cbn [bind_execution] in H |- *; try discriminate.
      destruct (bind_runtime_values env1 results vals) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
      inversion H; subst.
      destruct (subst_env_rel_bind_runtime_values results vals old new env1 env2 _ Hrel Hbo_rs Hbn_rs Eb) as [e2 [Eb2 He]].
      exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - repeat rewrite orb_false_iff in Hbo, Hbn.
    destruct Hbo as [[[Hbo_iv Hbo_args] Hbo_rs] Hbo_body], Hbn as [[[Hbn_iv Hbn_args] Hbn_rs] Hbn_body].
    unfold lookup_scalar in *.
    rewrite (subst_env_rel_lookup old new env1 env2 lower Hrel) in H.
    rewrite (subst_env_rel_lookup old new env1 env2 upper Hrel) in H.
    rewrite (subst_env_rel_lookup old new env1 env2 step Hrel) in H.
    rewrite (lookup_bindings_subst initial old new env1 env2 Hrel) in H.
    destruct (match env2 (subst_id old new lower) with Some (ScalarBinding _) => _ | _ => _ end) as [lo|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 (subst_id old new upper) with Some (ScalarBinding _) => _ | _ => _ end) as [hi|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (match env2 (subst_id old new step) with Some (ScalarBinding _) => _ | _ => _ end) as [st|r| |r|r];
      cbn [bind_execution] in H |- *; try discriminate.
    destruct (lookup_bindings env2 _) as [vals|r| |r|r]; cbn [bind_execution] in H |- *; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); try discriminate.
    unfold bind_instruction_results in H |- *.
    destruct (eval_runtime_for fuel iw types
      (fun iv carried m => bind_execution (bind_runtime_values env1 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run1 YieldExit types body local m)) lo hi st vals mem)
      as [[out m']|r| |r|r] eqn:Eloop; cbn [bind_execution] in H; try discriminate.
    assert (Eloop2 : eval_runtime_for fuel iw types
      (fun iv carried m => bind_execution (bind_runtime_values env2 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run2 YieldExit types (subst_region old new body) local m)) lo hi st vals mem = Returned (out, m')).
    { eapply typed_for_evaluation_complete_more_fuel.
      3: exact Eloop.
      1: apply Nat.le_refl.
      intros iv carried m ys n Hiter; cbn beta in Hiter.
      destruct (bind_runtime_values env1 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        as [e1|r| |r|r] eqn:Eb1; cbn [bind_execution] in Hiter; try discriminate.
      assert (Ho_ia : in_nat_listb old (induction :: arguments) = false)
        by (unfold in_nat_listb in *; cbn [existsb]; rewrite Hbo_iv, Hbo_args; reflexivity).
      assert (Hn_ia : in_nat_listb new (induction :: arguments) = false)
        by (unfold in_nat_listb in *; cbn [existsb]; rewrite Hbn_iv, Hbn_args; reflexivity).
      destruct (subst_env_rel_bind_runtime_values (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried)
        old new env1 env2 e1 Hrel Ho_ia Hn_ia Eb1) as [e2 [Eb2 He]].
      rewrite Eb2; cbn [bind_execution].
      eapply Hrun; [exact Hbo_body | exact Hbn_body | exact He | exact Hiter]. }
    rewrite Eloop2; cbn [bind_execution].
    destruct (bind_runtime_values env1 results out) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst.
    destruct (subst_env_rel_bind_runtime_values results out old new env1 env2 _ Hrel Hbo_rs Hbn_rs Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - rewrite (lookup_bindings_subst operands old new env1 env2 Hrel) in H.
    destruct (lookup_bindings env2 _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn [bind_execution] in H |- *; try discriminate.
    destruct (bind_fresh env1 result _) as [e1|r| |r|r] eqn:Eb; cbn [bind_execution] in H; try discriminate.
    inversion H; subst; destruct (subst_env_rel_bind_fresh old new env1 env2 result _ _ Hrel Hbo Hbn Eb) as [e2 [Eb2 He]].
    exists e2; rewrite Eb2; cbn [bind_execution]; auto.
  - discriminate.
Qed.

Theorem eval_region_subst :
  forall fuel iw cfg context expected types old new r env1 env2 mem out final,
    region_binds_id old r = false ->
    region_binds_id new r = false ->
    subst_env_rel old new env1 env2 ->
    eval_region_in_context fuel iw cfg context expected types r env1 mem = Returned (out, final) ->
    eval_region_in_context fuel iw cfg context expected types (subst_region old new r) env2 mem = Returned (out, final).
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types old new r env1 env2 mem out final Hbo Hbn Hrel H;
    cbn [eval_region_in_context] in H |- *;
    destruct (check_execution_context iw context) as [[]|res| |res|res]; cbn [bind_execution] in H |- *; try discriminate.
  destruct r as [kind ids|i rest]; cbn [subst_region region_binds_id] in *.
  - rewrite <- (lookup_bindings_subst ids old new env1 env2 Hrel); exact H.
  - apply orb_false_iff in Hbo as [Hbo_i Hbo_rest].
    apply orb_false_iff in Hbn as [Hbn_i Hbn_rest].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env1 mem)
      as [[local1 state]|res| |res|res] eqn:Einst; cbn [bind_execution] in H; try discriminate.
    destruct (eval_instruction_subst iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      old new i env1 env2 mem local1 state
      (fun e t b e1 e2 m H1 H2 Hr o mf Ev => IH iw cfg context e t old new b e1 e2 m o mf H1 H2 Hr Ev)
      Hbo_i Hbn_i Hrel Einst) as [local2 [Einst2 Hlocal]].
    rewrite Einst2; cbn [bind_execution].
    eapply IH; [exact Hbo_rest | exact Hbn_rest | exact Hlocal | exact H].
Qed.

(** ** 5. Region splicing soundness *)

Theorem eval_region_splice :
  forall prefix following spliced fuel1 fuel2 iw cfg context expected types env mem mid_mem out final,
    splice_region prefix following = Some spliced ->
    disjoint_nat_listsb (region_top_defs prefix) (region_all_ids following) = true ->
    eval_region_in_context fuel1 iw cfg context YieldExit [] prefix env mem = Returned ([], mid_mem) ->
    eval_region_in_context fuel2 iw cfg context expected types following env mid_mem = Returned (out, final) ->
    exists fuel_spliced,
      eval_region_in_context fuel_spliced iw cfg context expected types spliced env mem = Returned (out, final).
Proof.
  induction prefix as [kind ids|i rest IH];
    intros following spliced fuel1 fuel2 iw cfg context expected types env mem mid_mem out final Hsplice Hdisj Hpre Hfol.
  - destruct kind, ids; cbn [splice_region] in Hsplice; try discriminate.
    inversion Hsplice; subst spliced.
    destruct fuel1; cbn [eval_region_in_context] in Hpre;
      destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in Hpre; try discriminate.
    cbn [exit_eqb lookup_bindings check_runtime_region_result check_typed_region_result runtime_arguments_check] in Hpre.
    inversion Hpre; subst mid_mem.
    exists fuel2; exact Hfol.
  - cbn [splice_region] in Hsplice.
    destruct (splice_region rest following) as [rest_spliced|] eqn:Hrest; [|discriminate].
    inversion Hsplice; subst spliced.
    cbn [region_top_defs] in Hdisj.
    destruct (disjoint_nat_listsb_app _ _ _ Hdisj) as [Hdisj_i Hdisj_rest].
    destruct fuel1 as [|f1]; cbn [eval_region_in_context] in Hpre;
      destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Hctx; cbn [bind_execution] in Hpre; try discriminate.
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) i env mem)
      as [[local m1]|r| |r|r] eqn:Einst; cbn [bind_execution] in Hpre; try discriminate.
    assert (Hfol_local : eval_region_in_context fuel2 iw cfg context expected types following local mid_mem = Returned (out, final)).
    { eapply eval_region_env_agree; [|exact Hfol].
      intros x Hx; symmetry; eapply eval_instruction_env_frame; [exact Einst|].
      intro Hdef; exact (proj1 (disjoint_nat_listsb_spec _ _) Hdisj_i x Hdef Hx). }
    destruct (IH following rest_spliced f1 fuel2 iw cfg context expected types local m1 mid_mem out final
      Hrest Hdisj_rest Hpre Hfol_local) as [f_rest Ef_rest].
    exists (S (Nat.max f1 f_rest)).
    cbn [eval_region_in_context]; rewrite Hctx; cbn [bind_execution].
    rewrite (instruction_complete_more_fuel iw cfg context f1 (Nat.max f1 f_rest)
      (eval_region_in_context f1 iw cfg context) (eval_region_in_context (Nat.max f1 f_rest) iw cfg context)
      i env mem local m1 (Nat.le_max_l _ _)
      (fun e t b en m vs n Ev => region_complete_more_fuel f1 (Nat.max f1 f_rest) iw cfg context e t b en m vs n (Nat.le_max_l _ _) Ev)
      Einst).
    cbn [bind_execution].
    eapply region_complete_more_fuel; [apply Nat.le_max_r | exact Ef_rest].
Qed.

(** ** 6. Static admission fact checkers and soundness lemmas *)

Definition check_static_bool (facts : admission_facts) (cond : nat) (expected : bool) : bool :=
  match admission_lookup facts cond with
  | Some (AdmissionIntegerConstant W1 b) =>
      if expected then negb (Z.eqb (b mod 2) 0) else Z.eqb (b mod 2) 0
  | Some (AdmissionIntegerRange W1 lo hi) =>
      if expected then (1 <=? lo) else (hi <=? 1)
  | _ => false
  end.

Lemma check_static_bool_sound :
  forall iw cfg ctx base facts env cond expected,
    check_static_bool facts cond expected = true ->
    admission_environment_models iw cfg ctx base facts env ->
    env cond = Some (ScalarBinding (Bits (Integer W1) (if expected then 1 else 0))).
Proof.
  intros iw cfg ctx base facts env cond expected Hcheck Henv.
  unfold check_static_bool in Hcheck.
  pose proof (Henv cond) as Hc.
  destruct (admission_lookup facts cond) as [fact|] eqn:El; [|discriminate].
  destruct fact; try discriminate; destruct width; try discriminate.
  - destruct Hc as [binding [Ebinding Hmodel]]; cbn [admission_binding_models] in Hmodel; subst binding.
    unfold make_bits, normalize_bits in Ebinding.
    assert (Hmod : scalar_modulus iw (Integer W1) = 2) by (destruct iw; reflexivity).
    rewrite Hmod in Ebinding.
    pose proof (Z.mod_pos_bound literal 2 ltac:(lia)) as Hrng.
    destruct expected.
    + rewrite negb_true_iff in Hcheck; apply Z.eqb_neq in Hcheck.
      replace (literal mod 2) with 1 in Ebinding by lia; exact Ebinding.
    + apply Z.eqb_eq in Hcheck; rewrite Hcheck in Ebinding; exact Ebinding.
  - destruct Hc as [binding [Ebinding [bits [-> [Hwf Hrng]]]]].
    unfold value_well_formed in Hwf.
    assert (Hmod : scalar_modulus iw (Integer W1) = 2) by (destruct iw; reflexivity).
    rewrite Hmod in Hwf.
    destruct expected.
    + apply Z.leb_le in Hcheck; replace bits with 1 in Ebinding by lia; exact Ebinding.
    + apply Z.leb_le in Hcheck; replace bits with 0 in Ebinding by lia; exact Ebinding.
Qed.

Definition check_empty_loop_bounds (iw : index_width) (facts : admission_facts)
    (lower upper step : nat) : bool :=
  match admission_lookup facts lower, admission_lookup facts upper, admission_lookup facts step with
  | Some (AdmissionIndex lo_min lo_end),
    Some (AdmissionIndex hi_min hi_end),
    Some (AdmissionIndex st_min st_end) =>
      (0 <=? lo_min) && (lo_end <=? scalar_half iw Index) &&
      (0 <=? hi_min) && (hi_end <=? scalar_half iw Index) &&
      (0 <? st_min) && (st_end <=? scalar_half iw Index) &&
      (hi_end - 1 <=? lo_min)
  | _, _, _ => false
  end.

Lemma check_empty_loop_bounds_sound :
  forall iw cfg ctx base facts env lower upper step,
    check_empty_loop_bounds iw facts lower upper step = true ->
    admission_environment_models iw cfg ctx base facts env ->
    exists lo hi st,
      env lower = Some (ScalarBinding (Bits Index lo)) /\
      env upper = Some (ScalarBinding (Bits Index hi)) /\
      env step = Some (ScalarBinding (Bits Index st)) /\
      value_well_formed iw (Bits Index lo) /\
      value_well_formed iw (Bits Index hi) /\
      value_well_formed iw (Bits Index st) /\
      0 <= lo < scalar_half iw Index /\
      0 <= hi < scalar_half iw Index /\
      0 < st < scalar_half iw Index /\
      hi <= lo.
Proof.
  intros iw cfg ctx base facts env lower upper step Hcheck Henv.
  unfold check_empty_loop_bounds in Hcheck.
  pose proof (Henv lower) as Hlo; pose proof (Henv upper) as Hhi; pose proof (Henv step) as Hst.
  destruct (admission_lookup facts lower) as [[|lo_min lo_end| | | | |]|]; try discriminate.
  destruct (admission_lookup facts upper) as [[|hi_min hi_end| | | | |]|]; try discriminate.
  destruct (admission_lookup facts step) as [[|st_min st_end| | | | |]|]; try discriminate.
  repeat rewrite andb_true_iff in Hcheck.
  destruct Hcheck as [[[[[[H1 H2] H3] H4] H5] H6] H7].
  apply Z.leb_le in H1, H2, H3, H4, H6, H7; apply Z.ltb_lt in H5.
  destruct Hlo as [? [Elo [lo [-> [Hwf_lo Hrng_lo]]]]].
  destruct Hhi as [? [Ehi [hi [-> [Hwf_hi Hrng_hi]]]]].
  destruct Hst as [? [Est [st [-> [Hwf_st Hrng_st]]]]].
  exists lo, hi, st.
  split; [exact Elo|]; split; [exact Ehi|]; split; [exact Est|].
  split; [exact Hwf_lo|]; split; [exact Hwf_hi|]; split; [exact Hwf_st|].
  repeat split; lia.
Qed.

Definition check_unit_loop_bounds (iw : index_width) (facts : admission_facts)
    (lower upper step : nat) : bool :=
  match admission_lookup facts lower, admission_lookup facts upper, admission_lookup facts step with
  | Some (AdmissionIndex lo_min lo_end),
    Some (AdmissionIndex hi_min hi_end),
    Some (AdmissionIndex st_min st_end) =>
      (0 <=? lo_min) &&
      (lo_end - 1 <? hi_min) &&
      (0 <? st_min) &&
      (hi_end - 1 <=? lo_min + st_min) &&
      (lo_end - 1 + (st_end - 1) <? scalar_half iw Index)
  | _, _, _ => false
  end.

Lemma check_unit_loop_bounds_sound :
  forall iw cfg ctx base facts env lower upper step,
    check_unit_loop_bounds iw facts lower upper step = true ->
    admission_environment_models iw cfg ctx base facts env ->
    exists lo hi st,
      env lower = Some (ScalarBinding (Bits Index lo)) /\
      env upper = Some (ScalarBinding (Bits Index hi)) /\
      env step = Some (ScalarBinding (Bits Index st)) /\
      value_well_formed iw (Bits Index lo) /\
      value_well_formed iw (Bits Index hi) /\
      value_well_formed iw (Bits Index st) /\
      0 <= lo < scalar_half iw Index /\
      0 <= hi < scalar_half iw Index /\
      0 < st < scalar_half iw Index /\
      lo < hi /\
      hi <= lo + st /\
      0 <= lo + st < scalar_half iw Index.
Proof.
  intros iw cfg ctx base facts env lower upper step Hcheck Henv.
  unfold check_unit_loop_bounds in Hcheck.
  pose proof (Henv lower) as Hlo; pose proof (Henv upper) as Hhi; pose proof (Henv step) as Hst.
  destruct (admission_lookup facts lower) as [[|lo_min lo_end| | | | |]|]; try discriminate.
  destruct (admission_lookup facts upper) as [[|hi_min hi_end| | | | |]|]; try discriminate.
  destruct (admission_lookup facts step) as [[|st_min st_end| | | | |]|]; try discriminate.
  repeat rewrite andb_true_iff in Hcheck.
  destruct Hcheck as [[[[H1 H2] H3] H4] H5].
  apply Z.leb_le in H1, H4; apply Z.ltb_lt in H2, H3, H5.
  destruct Hlo as [? [Elo [lo [-> [Hwf_lo Hrng_lo]]]]].
  destruct Hhi as [? [Ehi [hi [-> [Hwf_hi Hrng_hi]]]]].
  destruct Hst as [? [Est [st [-> [Hwf_st Hrng_st]]]]].
  exists lo, hi, st.
  split; [exact Elo|]; split; [exact Ehi|]; split; [exact Est|].
  split; [exact Hwf_lo|]; split; [exact Hwf_hi|]; split; [exact Hwf_st|].
  repeat split; lia.
Qed.

Definition check_index_compare_bounds (pred : integer_predicate) (value : bool)
    (a_lo a_hi b_lo b_hi : Z) : bool :=
  match pred, value with
  | Eq, true | Ne, false => (a_hi - 1 <=? b_lo) && (b_hi - 1 <=? a_lo)
  | Eq, false | Ne, true => (a_hi <=? b_lo) || (b_hi <=? a_lo)
  | SLt, true | ULt, true | SGe, false | UGe, false => (a_hi <=? b_lo)
  | SLt, false | ULt, false | SGe, true | UGe, true => (b_hi - 1 <=? a_lo)
  | SLe, true | ULe, true | SGt, false | UGt, false => (a_hi - 1 <=? b_lo)
  | SLe, false | ULe, false | SGt, true | UGt, true => (b_hi <=? a_lo)
  end.

Definition check_static_index_compare (iw : index_width) (facts : admission_facts)
    (pred : integer_predicate) (a b : nat) (value : bool) : bool :=
  match admission_lookup facts a, admission_lookup facts b with
  | Some (AdmissionIndex a_lo a_hi), Some (AdmissionIndex b_lo b_hi) =>
      (0 <=? a_lo) && (a_hi <=? scalar_half iw Index) &&
      (0 <=? b_lo) && (b_hi <=? scalar_half iw Index) &&
      check_index_compare_bounds pred value a_lo a_hi b_lo b_hi
  | _, _ => false
  end.

Lemma check_static_index_compare_sound :
  forall iw cfg ctx base facts env pred a b value,
    check_static_index_compare iw facts pred a b value = true ->
    admission_environment_models iw cfg ctx base facts env ->
    exists x y,
      env a = Some (ScalarBinding (Bits Index x)) /\
      env b = Some (ScalarBinding (Bits Index y)) /\
      value_well_formed iw (Bits Index x) /\
      value_well_formed iw (Bits Index y) /\
      compare_bits iw Index pred x y = value.
Proof.
  intros iw cfg ctx base facts env pred a b value Hcheck Henv.
  unfold check_static_index_compare in Hcheck.
  pose proof (Henv a) as Ha; pose proof (Henv b) as Hb.
  destruct (admission_lookup facts a) as [[|a_lo a_hi| | | | |]|]; try discriminate.
  destruct (admission_lookup facts b) as [[|b_lo b_hi| | | | |]|]; try discriminate.
  repeat rewrite andb_true_iff in Hcheck.
  destruct Hcheck as [[[[Ha0 Ha1] Hb0] Hb1] Hcmp].
  apply Z.leb_le in Ha0, Ha1, Hb0, Hb1.
  destruct Ha as [? [Ea [x [-> [Hwf_x Hrng_x]]]]].
  destruct Hb as [? [Eb [y [-> [Hwf_y Hrng_y]]]]].
  exists x, y.
  split; [exact Ea|]; split; [exact Eb|]; split; [exact Hwf_x|]; split; [exact Hwf_y|].
  unfold compare_bits; rewrite (signed_nonnegative_index iw x ltac:(lia)),
    (signed_nonnegative_index iw y ltac:(lia)).
  destruct pred, value; cbn [check_index_compare_bounds] in Hcmp.
  - apply andb_true_iff in Hcmp as [H1 H2]; apply Z.leb_le in H1, H2; apply Z.eqb_eq; lia.
  - apply orb_true_iff in Hcmp as [H1 | H1]; apply Z.leb_le in H1; apply Z.eqb_neq; lia.
  - apply orb_true_iff in Hcmp as [H1 | H1]; apply Z.leb_le in H1; rewrite negb_true_iff; apply Z.eqb_neq; lia.
  - apply andb_true_iff in Hcmp as [H1 H2]; apply Z.leb_le in H1, H2; rewrite negb_false_iff; apply Z.eqb_eq; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_lt; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_ge; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_le; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_gt; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_lt; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_ge; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_le; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_gt; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_lt; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_ge; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_le; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_gt; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_lt; lia.
  - apply Z.leb_le in Hcmp; apply Z.ltb_ge; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_le; lia.
  - apply Z.leb_le in Hcmp; apply Z.leb_gt; lia.
Qed.

(** ** 7. Exact semantic soundness theorems for all 5 specialization modes *)

Theorem drop_empty_loop_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    lower upper step induction body following,
    check_empty_loop_bounds iw facts lower upper step = true ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types following env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types lower upper step induction body following Hbounds
    cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  destruct (check_empty_loop_bounds_sound _ _ _ _ _ _ _ _ _ Hbounds Hmodels)
    as [lo [hi [st [Elo [Ehi [Est [Hwf_lo [Hwf_hi [Hwf_st [Hlo [Hhi [Hst Hempty]]]]]]]]]]]].
  assert (Efor : eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (ForInstruction lower upper step induction [] [] [] [] body) env memory = Returned (env, memory)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution].
    unfold lookup_scalar; rewrite Elo; cbn [bind_execution]; rewrite Ehi; cbn [bind_execution]; rewrite Est.
    cbn [bind_execution lookup_bindings length Nat.eqb andb].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
    cbn [scalar_arguments_check value_type runtime_arguments_check].
    rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hwf_lo), (proj2 (value_wfb_spec _ _) Hwf_hi), (proj2 (value_wfb_spec _ _) Hwf_st).
    cbn [andb].
    rewrite (signed_nonnegative_index iw lo Hlo), (signed_nonnegative_index iw hi Hhi),
      (signed_nonnegative_index iw st ltac:(lia)), (proj2 (Z.ltb_lt 0 st) ltac:(lia)).
    rewrite (run_typed_for_zero_iterations _ _ f1 iw _ lo hi st [] memory Hempty).
    reflexivity. }
  rewrite Efor in Hsrc; cbn [bind_execution] in Hsrc.
  eapply completed_region_unique; [exact Hsrc | exact Hcand].
Qed.

Theorem fold_unit_loop_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    lower upper step induction body following candidate,
    check_unit_loop_bounds iw facts lower upper step = true ->
    region_binds_id induction body = false ->
    region_binds_id lower body = false ->
    disjoint_nat_listsb (region_top_defs body) (region_all_ids following) = true ->
    splice_region (subst_region induction lower body) following = Some candidate ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types lower upper step induction body following candidate
    Hbounds Hb_iv Hb_lo Hdisj Hsplice
    cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (ForInstruction lower upper step induction [] [] [] [] body) env memory)
    as [[local mid_mem]|r| |r|r] eqn:Einst; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (check_unit_loop_bounds_sound _ _ _ _ _ _ _ _ _ Hbounds Hmodels)
    as [lo [hi [st [Elo [Ehi [Est [Hwf_lo [Hwf_hi [Hwf_st [Hlo [Hhi [Hst [Hactive [Honce Hnext]]]]]]]]]]]]]].
  destruct (actual_loop_runtime_result f1 iw cfg context lower upper step induction [] [] [] [] body
    env memory local mid_mem lo hi st [] Hctx Elo Ehi Est eq_refl Einst) as [returned [Erun Ebind]].
  destruct returned as [|? ?]; cbn [bind_runtime_values] in Ebind; [|discriminate].
  inversion Ebind; subst local; clear Ebind.
  rewrite (signed_nonnegative_index iw lo Hlo), (signed_nonnegative_index iw hi Hhi),
    (signed_nonnegative_index iw st ltac:(lia)) in Erun.
  destruct f1 as [|f_rem].
  { unfold run_runtime_for in Erun; cbn [run_typed_for] in Erun;
      rewrite (proj2 (Z.ltb_lt lo hi) Hactive) in Erun; discriminate. }
  unfold run_runtime_for in Erun; cbn [run_typed_for] in Erun.
  rewrite (proj2 (Z.ltb_lt lo hi) Hactive) in Erun.
  assert (Hrange : signed_index_rangeb iw (lo + st) = true).
  { apply signed_index_rangeb_spec; unfold signed_index_range; pose proof (index_half_modulus iw); lia. }
  rewrite Hrange in Erun.
  unfold check_typed_region_result, ordinary_terminal_loop_body in Erun.
  destruct (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index lo)])
    as [local_iv|r| |r|r] eqn:Eb_iv; cbn [bind_execution] in Erun; try discriminate.
  destruct (eval_region_in_context (S f_rem) iw cfg context YieldExit [] body local_iv memory)
    as [[iter_vals iter_mem]|r| |r|r] eqn:Ebody; cbn [bind_execution] in Erun; try discriminate.
  destruct iter_vals as [|? ?]; cbn [runtime_arguments_check bind_execution] in Erun; [|discriminate].
  rewrite (run_typed_for_zero_iterations _ _ f_rem iw _ (lo + st) hi st [] iter_mem Honce) in Erun.
  inversion Erun; subst iter_mem; clear Erun.
  cbn [bind_runtime_values] in Eb_iv.
  destruct (bind_fresh env induction (ScalarBinding (make_bits iw Index lo)))
    as [e_iv|r| |r|r] eqn:Ebf; cbn [bind_execution] in Eb_iv; try discriminate.
  inversion Eb_iv; subst e_iv; clear Eb_iv.
  assert (Hrel : subst_env_rel induction lower local_iv env).
  { split.
    - rewrite (bind_fresh_lookup _ _ _ _ Ebf), Elo.
      unfold make_bits; rewrite (normalize_bits_small _ _ _ Hwf_lo); reflexivity.
    - intros x Hx; eapply bind_fresh_frame; [exact Ebf | exact Hx]. }
  pose proof (eval_region_subst (S f_rem) iw cfg context YieldExit [] induction lower body
    local_iv env memory [] mid_mem Hb_iv Hb_lo Hrel Ebody) as Esubst.
  rewrite <- (subst_region_top_defs induction lower body) in Hdisj.
  destruct (eval_region_splice (subst_region induction lower body) following candidate
    (S f_rem) (S f_rem) iw cfg context expected types env memory mid_mem out final
    Hsplice Hdisj Esubst Hsrc) as [f_sp Ef_sp].
  eapply completed_region_unique; [exact Ef_sp | exact Hcand].
Qed.

Theorem specialize_if_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    cond yes no following candidate branch,
    check_static_bool facts cond branch = true ->
    disjoint_nat_listsb (region_top_defs (if branch then yes else no)) (region_all_ids following) = true ->
    splice_region (if branch then yes else no) following = Some candidate ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (IfInstruction cond [] [] yes no) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types cond yes no following candidate branch
    Hcond Hdisj Hsplice
    cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (IfInstruction cond [] [] yes no) env memory)
    as [[local mid_mem]|r| |r|r] eqn:Einst; cbn [bind_execution] in Hsrc; try discriminate.
  pose proof (check_static_bool_sound _ _ _ _ _ _ _ _ Hcond Hmodels) as Econd.
  unfold eval_instruction_in_context in Einst; rewrite Hctx in Einst; cbn [bind_execution] in Einst.
  unfold lookup_scalar in Einst; rewrite Econd in Einst; cbn [bind_execution] in Einst.
  unfold bind_instruction_results, eval_runtime_if in Einst.
  assert (Ebranch : eval_region_in_context f1 iw cfg context YieldExit [] (if branch then yes else no) env memory = Returned ([], mid_mem) /\ local = env).
  { destruct branch.
    - rewrite eval_typed_if_true in Einst; unfold check_typed_region_result in Einst.
      destruct (eval_region_in_context f1 iw cfg context YieldExit [] yes env memory)
        as [[vals m']|r| |r|r] eqn:Ey; cbn [bind_execution] in Einst; try discriminate.
      destruct vals; cbn [runtime_arguments_check bind_execution bind_runtime_values] in Einst; [|discriminate].
      inversion Einst; subst; auto.
    - rewrite eval_typed_if_false in Einst; unfold check_typed_region_result in Einst.
      destruct (eval_region_in_context f1 iw cfg context YieldExit [] no env memory)
        as [[vals m']|r| |r|r] eqn:En; cbn [bind_execution] in Einst; try discriminate.
      destruct vals; cbn [runtime_arguments_check bind_execution bind_runtime_values] in Einst; [|discriminate].
      inversion Einst; subst; auto. }
  destruct Ebranch as [Ebr ->].
  destruct (eval_region_splice (if branch then yes else no) following candidate
    f1 f1 iw cfg context expected types env memory mid_mem out final
    Hsplice Hdisj Ebr Hsrc) as [f_sp Ef_sp].
  eapply completed_region_unique; [exact Ef_sp | exact Hcand].
Qed.

Definition fold_compare_const_op (value : bool) : scalar_operation :=
  {| scalar_instruction := Constant (if value then 1 else 0);
     scalar_operands := [];
     scalar_result := Integer W1;
     scalar_properties := [] |}.

Theorem fold_compare_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    dst pred a b value following,
    check_static_index_compare iw facts pred a b value = true ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (ScalarInstruction dst
          {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
             scalar_result := Integer W1; scalar_properties := [] |} [a; b]) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (RegionDo (ScalarInstruction dst (fold_compare_const_op value) []) following) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types dst pred a b value following Hcmp
    cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  destruct second_fuel as [|f2]; cbn [eval_region_in_context] in Hcand; rewrite Hctx in Hcand;
    cbn [bind_execution] in Hcand; [discriminate|].
  destruct (check_static_index_compare_sound _ _ _ _ _ _ _ _ _ _ Hcmp Hmodels)
    as [x [y [Ea [Eb [Hwf_x [Hwf_y Hcb]]]]]].
  unfold eval_instruction_in_context in Hsrc, Hcand; rewrite Hctx in Hsrc, Hcand; cbn [bind_execution] in Hsrc, Hcand.
  cbn [lookup_scalars] in Hsrc, Hcand; rewrite Ea, Eb in Hsrc; cbn [bind_execution] in Hsrc, Hcand.
  assert (Eeval_cmp : eval_scalar iw
    {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |} [Bits Index x; Bits Index y] =
    Returned (make_bits iw (Integer W1) (if value then 1 else 0))).
  { unfold eval_scalar; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
      scalar_instruction scalar_operands scalar_result scalar_properties scalar_type_eqb integer_width_eqb
      scalar_arguments_check value_type].
    rewrite (proj2 (value_wfb_spec _ _) Hwf_x), (proj2 (value_wfb_spec _ _) Hwf_y); cbn [andb].
    cbn [eval_scalar_payload eval_compare_payload payload_of value_type scalar_instruction scalar_result bind_execution];
    rewrite Hcb; reflexivity. }
  assert (Eeval_const : eval_scalar iw (fold_compare_const_op value) [] =
    Returned (make_bits iw (Integer W1) (if value then 1 else 0))).
  { unfold eval_scalar, fold_compare_const_op; destruct value, iw; reflexivity. }
  rewrite Eeval_cmp in Hsrc; rewrite Eeval_const in Hcand; cbn [bind_execution] in Hsrc, Hcand; clear Hcb.
  destruct (bind_fresh env dst (ScalarBinding (make_bits iw (Integer W1) (if value then 1 else 0))))
    as [local|r| |r|r]; cbn [bind_execution] in Hsrc, Hcand; try discriminate.
  eapply completed_region_unique; [exact Hsrc | exact Hcand].
Qed.

Lemma pack_scalar_payload_of : forall iw ty v,
  value_type v = ty ->
  value_well_formed iw v ->
  pack_scalar iw ty (payload_of v) = v.
Proof.
  intros iw ty [t z|t] Ht Hwf; cbn in Ht, Hwf; subst t; [|reflexivity].
  cbn [payload_of pack_scalar]; unfold make_bits; rewrite normalize_bits_small by exact Hwf; reflexivity.
Qed.

Theorem fold_scalar_select_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    dst ops res props cond lhs rhs branch following,
    check_static_bool facts cond branch = true ->
    region_binds_id dst following = false ->
    region_binds_id (if branch then lhs else rhs) following = false ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (ScalarInstruction dst
          {| scalar_instruction := Select; scalar_operands := ops;
             scalar_result := res; scalar_properties := props |} [cond; lhs; rhs]) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (subst_region dst (if branch then lhs else rhs) following) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types dst ops res props cond lhs rhs branch following
    Hcond Hb_dst Hb_ch
    cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  unfold eval_instruction_in_context in Hsrc; rewrite Hctx in Hsrc; cbn [bind_execution] in Hsrc.
  pose proof (check_static_bool_sound _ _ _ _ _ _ _ _ Hcond Hmodels) as Econd.
  cbn [lookup_scalars] in Hsrc; rewrite Econd in Hsrc.
  destruct (env lhs) as [[v_lhs| | |]|] eqn:Elhs; try discriminate.
  destruct (env rhs) as [[v_rhs| | |]|] eqn:Erhs; try discriminate.
  cbn [bind_execution] in Hsrc.
  destruct (eval_scalar iw {| scalar_instruction := Select; scalar_operands := ops;
    scalar_result := res; scalar_properties := props |}
    [Bits (Integer W1) (if branch then 1 else 0); v_lhs; v_rhs])
    as [v_sel|r| |r|r] eqn:Esel; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (eval_scalar_requires_checked_inputs _ _ _ _ Esel) as [[Hshape _] Hargs].
  cbn [scalar_shape scalar_instruction scalar_operands scalar_result] in Hshape, Hargs; subst ops.
  inversion Hargs as [|? ? ? ? _ Hr1]; subst.
  inversion Hr1 as [|? ? ? ? [Ht_l Hwf_l] Hr2]; subst.
  inversion Hr2 as [|? ? ? ? [Ht_r Hwf_r] _]; subst.
  unfold eval_scalar in Esel.
  destruct (validate_scalar_operation iw _); [|discriminate].
  destruct (scalar_arguments_check iw _ _); [|discriminate].
  cbn [eval_scalar_payload scalar_instruction scalar_result eval_select_payload payload_of] in Esel.
  assert (Ev_sel : v_sel = if branch then v_lhs else v_rhs).
  { destruct branch; cbn [Z.eqb bind_execution] in Esel; inversion Esel; subst;
      apply pack_scalar_payload_of; try reflexivity; assumption. }
  subst v_sel.
  destruct (bind_fresh env dst (ScalarBinding (if branch then v_lhs else v_rhs)))
    as [local|r| |r|r] eqn:Ebf; cbn [bind_execution] in Hsrc; try discriminate.
  assert (Hrel : subst_env_rel dst (if branch then lhs else rhs) local env).
  { split.
    - rewrite (bind_fresh_lookup _ _ _ _ Ebf); destruct branch; congruence.
    - intros x Hx; eapply bind_fresh_frame; [exact Ebf | exact Hx]. }
  pose proof (eval_region_subst f1 iw cfg context expected types dst (if branch then lhs else rhs) following
    local env memory out final Hb_dst Hb_ch Hrel Hsrc) as Esubst.
  eapply completed_region_unique; [exact Esubst | exact Hcand].
Qed.

Theorem fold_float_select_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    dst format cond lhs rhs branch following,
    check_static_bool facts cond branch = true ->
    region_binds_id dst following = false ->
    region_binds_id (if branch then lhs else rhs) following = false ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (FloatingInstruction dst (FloatSelect format) [cond; lhs; rhs]) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (subst_region dst (if branch then lhs else rhs) following) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types dst format cond lhs rhs branch following
    Hcond Hb_dst Hb_ch
    cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  unfold eval_instruction_in_context in Hsrc; rewrite Hctx in Hsrc; cbn [bind_execution] in Hsrc.
  pose proof (check_static_bool_sound _ _ _ _ _ _ _ _ Hcond Hmodels) as Econd.
  cbn [lookup_bindings] in Hsrc; rewrite Econd in Hsrc.
  destruct (env lhs) as [b_lhs|] eqn:Elhs; try discriminate.
  destruct (env rhs) as [b_rhs|] eqn:Erhs; try discriminate.
  cbn [bind_execution] in Hsrc.
  destruct (eval_floating_in (config_hardware cfg) iw (FloatSelect format)
    [ScalarBinding (Bits (Integer W1) (if branch then 1 else 0)); b_lhs; b_rhs])
    as [v_sel|r| |r|r] eqn:Esel; cbn [bind_execution] in Hsrc; try discriminate.
  unfold eval_floating_in, eval_floating in Esel.
  destruct (floating_operation_check (FloatSelect format) && _); [|discriminate].
  cbn [eval_floating_payload] in Esel.
  assert (Ev_sel : v_sel = if branch then b_lhs else b_rhs).
  { destruct branch; cbn [Z.eqb bind_execution] in Esel;
      destruct (runtime_binding_check iw _ _); try discriminate; inversion Esel; reflexivity. }
  subst v_sel.
  destruct (bind_fresh env dst (if branch then b_lhs else b_rhs))
    as [local|r| |r|r] eqn:Ebf; cbn [bind_execution] in Hsrc; try discriminate.
  assert (Hrel : subst_env_rel dst (if branch then lhs else rhs) local env).
  { split.
    - rewrite (bind_fresh_lookup _ _ _ _ Ebf); destruct branch; congruence.
    - intros x Hx; eapply bind_fresh_frame; [exact Ebf | exact Hx]. }
  pose proof (eval_region_subst f1 iw cfg context expected types dst (if branch then lhs else rhs) following
    local env memory out final Hb_dst Hb_ch Hrel Hsrc) as Esubst.
  eapply completed_region_unique; [exact Esubst | exact Hcand].
Qed.

Theorem fold_compare_scalar_select_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    cmp_dst pred a b value sel_dst ops res props lhs rhs following,
    check_static_index_compare iw facts pred a b value = true ->
    region_binds_id sel_dst following = false ->
    region_binds_id (if value then lhs else rhs) following = false ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (ScalarInstruction cmp_dst
          {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
             scalar_result := Integer W1; scalar_properties := [] |} [a; b])
          (RegionDo (ScalarInstruction sel_dst
            {| scalar_instruction := Select; scalar_operands := ops;
               scalar_result := res; scalar_properties := props |} [cmp_dst; lhs; rhs])
            following)) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (RegionDo (ScalarInstruction cmp_dst (fold_compare_const_op value) [])
          (subst_region sel_dst (if value then lhs else rhs) following)) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types cmp_dst pred a b value sel_dst ops res props lhs rhs following
    Hcmp Hb_dst Hb_ch cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  destruct second_fuel as [|f2]; cbn [eval_region_in_context] in Hcand; rewrite Hctx in Hcand;
    cbn [bind_execution] in Hcand; [discriminate|].
  destruct (check_static_index_compare_sound _ _ _ _ _ _ _ _ _ _ Hcmp Hmodels)
    as [x [y [Ea [Eb [Hwf_x [Hwf_y Hcb]]]]]].
  unfold eval_instruction_in_context in Hsrc, Hcand; rewrite Hctx in Hsrc, Hcand; cbn [bind_execution] in Hsrc, Hcand.
  cbn [lookup_scalars] in Hsrc, Hcand; rewrite Ea, Eb in Hsrc; cbn [bind_execution] in Hsrc, Hcand.
  assert (Eeval_cmp : eval_scalar iw
    {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |} [Bits Index x; Bits Index y] =
    Returned (Bits (Integer W1) (if value then 1 else 0))).
  { unfold eval_scalar; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
      scalar_instruction scalar_operands scalar_result scalar_properties scalar_type_eqb integer_width_eqb
      scalar_arguments_check value_type].
    rewrite (proj2 (value_wfb_spec _ _) Hwf_x), (proj2 (value_wfb_spec _ _) Hwf_y); cbn [andb].
    cbn [eval_scalar_payload eval_compare_payload payload_of value_type scalar_instruction scalar_result bind_execution].
    rewrite Hcb; destruct value, iw; reflexivity. }
  assert (Eeval_const : eval_scalar iw (fold_compare_const_op value) [] =
    Returned (Bits (Integer W1) (if value then 1 else 0))).
  { unfold eval_scalar, fold_compare_const_op; destruct value, iw; reflexivity. }
  rewrite Eeval_cmp in Hsrc; rewrite Eeval_const in Hcand; cbn [bind_execution] in Hsrc, Hcand; clear Hcb.
  destruct (bind_fresh env cmp_dst (ScalarBinding (Bits (Integer W1) (if value then 1 else 0))))
    as [env1|r| |r|r] eqn:Ebf1; cbn [bind_execution] in Hsrc, Hcand; try discriminate.
  pose proof (bind_fresh_lookup _ _ _ _ Ebf1) as Econd.
  destruct f1 as [|f1']; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  unfold eval_instruction_in_context in Hsrc; rewrite Hctx in Hsrc; cbn [bind_execution] in Hsrc.
  cbn [lookup_scalars] in Hsrc; rewrite Econd in Hsrc.
  destruct (env1 lhs) as [[v_lhs| | |]|] eqn:Elhs; try discriminate.
  destruct (env1 rhs) as [[v_rhs| | |]|] eqn:Erhs; try discriminate.
  cbn [bind_execution] in Hsrc.
  destruct (eval_scalar iw {| scalar_instruction := Select; scalar_operands := ops;
    scalar_result := res; scalar_properties := props |}
    [Bits (Integer W1) (if value then 1 else 0); v_lhs; v_rhs])
    as [v_sel|r| |r|r] eqn:Esel; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (eval_scalar_requires_checked_inputs _ _ _ _ Esel) as [[Hshape _] Hargs].
  cbn [scalar_shape scalar_instruction scalar_operands scalar_result] in Hshape, Hargs; subst ops.
  inversion Hargs as [|? ? ? ? _ Hr1]; subst.
  inversion Hr1 as [|? ? ? ? [Ht_l Hwf_l] Hr2]; subst.
  inversion Hr2 as [|? ? ? ? [Ht_r Hwf_r] _]; subst.
  unfold eval_scalar in Esel.
  destruct (validate_scalar_operation iw _); [|discriminate].
  destruct (scalar_arguments_check iw _ _); [|discriminate].
  cbn [eval_scalar_payload scalar_instruction scalar_result eval_select_payload payload_of] in Esel.
  assert (Ev_sel : v_sel = if value then v_lhs else v_rhs).
  { destruct value; cbn [Z.eqb bind_execution] in Esel; inversion Esel; subst;
      apply pack_scalar_payload_of; try reflexivity; assumption. }
  subst v_sel.
  destruct (bind_fresh env1 sel_dst (ScalarBinding (if value then v_lhs else v_rhs)))
    as [env2|r| |r|r] eqn:Ebf2; cbn [bind_execution] in Hsrc; try discriminate.
  assert (Hrel : subst_env_rel sel_dst (if value then lhs else rhs) env2 env1).
  { split.
    - rewrite (bind_fresh_lookup _ _ _ _ Ebf2); destruct value; congruence.
    - intros z Hz; eapply bind_fresh_frame; [exact Ebf2 | exact Hz]. }
  pose proof (eval_region_subst f1' iw cfg context expected types sel_dst (if value then lhs else rhs) following
    env2 env1 memory out final Hb_dst Hb_ch Hrel Hsrc) as Esubst.
  eapply completed_region_unique; [exact Esubst | exact Hcand].
Qed.

Theorem fold_compare_float_select_sound :
  forall iw (scope : thread_execution_context -> Prop) expected facts types
    cmp_dst pred a b value sel_dst format lhs rhs following,
    check_static_index_compare iw facts pred a b value = true ->
    region_binds_id sel_dst following = false ->
    region_binds_id (if value then lhs else rhs) following = false ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (ScalarInstruction cmp_dst
          {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
             scalar_result := Integer W1; scalar_properties := [] |} [a; b])
          (RegionDo (FloatingInstruction sel_dst (FloatSelect format) [cmp_dst; lhs; rhs])
            following)) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (RegionDo (ScalarInstruction cmp_dst (fold_compare_const_op value) [])
          (subst_region sel_dst (if value then lhs else rhs) following)) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types cmp_dst pred a b value sel_dst format lhs rhs following
    Hcmp Hb_dst Hb_ch cfg context base env memory first_fuel second_fuel out final other last
    _ Hctx Hmodels _ Hsrc Hcand.
  destruct first_fuel as [|f1]; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  destruct second_fuel as [|f2]; cbn [eval_region_in_context] in Hcand; rewrite Hctx in Hcand;
    cbn [bind_execution] in Hcand; [discriminate|].
  destruct (check_static_index_compare_sound _ _ _ _ _ _ _ _ _ _ Hcmp Hmodels)
    as [x [y [Ea [Eb [Hwf_x [Hwf_y Hcb]]]]]].
  unfold eval_instruction_in_context in Hsrc, Hcand; rewrite Hctx in Hsrc, Hcand; cbn [bind_execution] in Hsrc, Hcand.
  cbn [lookup_scalars] in Hsrc, Hcand; rewrite Ea, Eb in Hsrc; cbn [bind_execution] in Hsrc, Hcand.
  assert (Eeval_cmp : eval_scalar iw
    {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |} [Bits Index x; Bits Index y] =
    Returned (Bits (Integer W1) (if value then 1 else 0))).
  { unfold eval_scalar; cbn [validate_scalar_operation scalar_shape_check properties_check literal_check
      scalar_instruction scalar_operands scalar_result scalar_properties scalar_type_eqb integer_width_eqb
      scalar_arguments_check value_type].
    rewrite (proj2 (value_wfb_spec _ _) Hwf_x), (proj2 (value_wfb_spec _ _) Hwf_y); cbn [andb].
    cbn [eval_scalar_payload eval_compare_payload payload_of value_type scalar_instruction scalar_result bind_execution].
    rewrite Hcb; destruct value, iw; reflexivity. }
  assert (Eeval_const : eval_scalar iw (fold_compare_const_op value) [] =
    Returned (Bits (Integer W1) (if value then 1 else 0))).
  { unfold eval_scalar, fold_compare_const_op; destruct value, iw; reflexivity. }
  rewrite Eeval_cmp in Hsrc; rewrite Eeval_const in Hcand; cbn [bind_execution] in Hsrc, Hcand; clear Hcb.
  destruct (bind_fresh env cmp_dst (ScalarBinding (Bits (Integer W1) (if value then 1 else 0))))
    as [env1|r| |r|r] eqn:Ebf1; cbn [bind_execution] in Hsrc, Hcand; try discriminate.
  pose proof (bind_fresh_lookup _ _ _ _ Ebf1) as Econd.
  destruct f1 as [|f1']; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc;
    cbn [bind_execution] in Hsrc; [discriminate|].
  unfold eval_instruction_in_context in Hsrc; rewrite Hctx in Hsrc; cbn [bind_execution] in Hsrc.
  cbn [lookup_bindings] in Hsrc; rewrite Econd in Hsrc.
  destruct (env1 lhs) as [b_lhs|] eqn:Elhs; try discriminate.
  destruct (env1 rhs) as [b_rhs|] eqn:Erhs; try discriminate.
  cbn [bind_execution] in Hsrc.
  destruct (eval_floating_in (config_hardware cfg) iw (FloatSelect format)
    [ScalarBinding (Bits (Integer W1) (if value then 1 else 0)); b_lhs; b_rhs])
    as [v_sel|r| |r|r] eqn:Esel; cbn [bind_execution] in Hsrc; try discriminate.
  unfold eval_floating_in, eval_floating in Esel.
  destruct (floating_operation_check (FloatSelect format) && _); [|discriminate].
  cbn [eval_floating_payload] in Esel.
  assert (Ev_sel : v_sel = if value then b_lhs else b_rhs).
  { destruct value; cbn [Z.eqb bind_execution] in Esel;
      destruct (runtime_binding_check iw _ _); try discriminate; inversion Esel; reflexivity. }
  subst v_sel.
  destruct (bind_fresh env1 sel_dst (if value then b_lhs else b_rhs))
    as [env2|r| |r|r] eqn:Ebf2; cbn [bind_execution] in Hsrc; try discriminate.
  assert (Hrel : subst_env_rel sel_dst (if value then lhs else rhs) env2 env1).
  { split.
    - rewrite (bind_fresh_lookup _ _ _ _ Ebf2); destruct value; congruence.
    - intros z Hz; eapply bind_fresh_frame; [exact Ebf2 | exact Hz]. }
  pose proof (eval_region_subst f1' iw cfg context expected types sel_dst (if value then lhs else rhs) following
    env2 env1 memory out final Hb_dst Hb_ch Hrel Hsrc) as Esubst.
  eapply completed_region_unique; [exact Esubst | exact Hcand].
Qed.

(** ** 8. Region-tail path certification *)

Record specialize_region_rewrite (iw : index_width) (scope : thread_execution_context -> Prop)
    (expected : region_exit) (facts : admission_facts) (types : list runtime_type)
    (source candidate : structured_region) := {
  specialize_region_joint :
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types source env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (other, last) ->
      out = other /\ final = last
}.

Lemma specialize_sequence_step :
  forall iw scope expected facts types inst following next
    (checked : contextual_instruction_admission iw scope facts inst),
    (forall cfg context base env memory first_fuel second_fuel out final other last,
       scope context ->
       check_execution_context iw context = Returned tt ->
       admission_environment_models iw cfg (execution_access_context context) base
         (contextual_instruction_next _ _ _ _ checked) env ->
       memory_initialized_extension base memory ->
       eval_region_in_context first_fuel iw cfg context expected types following env memory = Returned (out, final) ->
       eval_region_in_context second_fuel iw cfg context expected types next env memory = Returned (other, last) ->
       out = other /\ final = last) ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types (RegionDo inst following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types (RegionDo inst next) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types inst following next checked Htail
    cfg context base env memory [|f1] [|f2] out final other last Hscope Hctx Hmodels Hinit Hsrc Hcand;
    cbn [eval_region_in_context] in Hsrc, Hcand; rewrite Hctx in Hsrc, Hcand; cbn [bind_execution] in Hsrc, Hcand; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) inst env memory)
    as [[local1 state1]|r| |r|r] eqn:E1; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) inst env memory)
    as [[local2 state2]|r| |r|r] eqn:E2; cbn [bind_execution] in Hcand; try discriminate.
  destruct (completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ E1 E2) as [<- <-].
  destruct (completed_instruction_models _ _ _ _ checked _ _ _ _ _ _ _ _ Hscope Hctx Hmodels Hinit E1) as [Hlocal Hstate].
  eapply Htail; eassumption.
Qed.

Lemma specialize_void_for_context :
  forall iw scope expected facts types lower upper step induction body next_body following geometry localfacts,
    check_mapped_loop_geometry iw facts lower upper step geometry = true ->
    admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) = Some localfacts ->
    (forall cfg context base env memory first_fuel second_fuel out final other last,
       scope context ->
       check_execution_context iw context = Returned tt ->
       admission_environment_models iw cfg (execution_access_context context) base localfacts env ->
       memory_initialized_extension base memory ->
       eval_region_in_context first_fuel iw cfg context YieldExit [] body env memory = Returned (out, final) ->
       eval_region_in_context second_fuel iw cfg context YieldExit [] next_body env memory = Returned (other, last) ->
       out = other /\ final = last) ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (RegionDo (ForInstruction lower upper step induction [] [] [] [] next_body) following) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types lower upper step induction body next_body following geometry localfacts
    Hgeom Hbind Hnested cfg context base env memory [|f1] [|f2] out final other last Hscope Hctx Hmodels Hinit Hsrc Hcand;
    cbn [eval_region_in_context] in Hsrc, Hcand; rewrite Hctx in Hsrc, Hcand; cbn [bind_execution] in Hsrc, Hcand; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (ForInstruction lower upper step induction [] [] [] [] body) env memory)
    as [[local1 state1]|r| |r|r] eqn:E1; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
    (ForInstruction lower upper step induction [] [] [] [] next_body) env memory)
    as [[local2 state2]|r| |r|r] eqn:E2; cbn [bind_execution] in Hcand; try discriminate.
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeom Hmodels)
    as [lo [hi [Lo [Hi [Step [LoBits [HiBits [StepBits [Lower [LoBound [Upper [Positive Last]]]]]]]]]]]].
  destruct (actual_loop_runtime_result f1 iw cfg context lower upper step induction [] [] [] [] body
    env memory local1 state1 lo hi (geometry_step geometry) [] Hctx Lo Hi Step eq_refl E1) as [left [Left BindLeft]].
  destruct (actual_loop_runtime_result f2 iw cfg context lower upper step induction [] [] [] [] next_body
    env memory local2 state2 lo hi (geometry_step geometry) [] Hctx Lo Hi Step eq_refl E2) as [right [Right BindRight]].
  rewrite (signed_nonnegative_index iw lo ltac:(lia)), (signed_nonnegative_index iw hi ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)) in Left, Right.
  assert (Entry : forall i current,
    geometry_lower geometry <= i < hi ->
    memory_initialized_extension base current ->
    exists bound,
      bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index i)] = Returned bound /\
      admission_environment_models iw cfg (execution_access_context context) base localfacts bound).
  { intros i current Range Initialized.
    assert (Valid : value_well_formed iw (Bits Index i)).
    { unfold value_well_formed; pose proof (index_half_modulus iw); lia. }
    assert (Value : admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
      (ScalarBinding (make_bits iw Index i))).
    { exists i; unfold make_bits; rewrite (normalize_bits_small _ _ _ Valid); split; [reflexivity | split; [exact Valid | lia]]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hbind Hmodels Value) as [bound [Bind Bound]].
    exists bound; split; [cbn [bind_runtime_values]; rewrite Bind; reflexivity | exact Bound]. }
  assert (Preserve : forall i current next written,
    i >= geometry_lower geometry -> i < hi ->
    memory_initialized_extension base current ->
    ordinary_terminal_loop_body f1 iw cfg context env induction [] [] body i [] current = Returned (next, written) ->
    next = [] /\ memory_initialized_extension base written).
  { intros i current next written Low High Initialized Run.
    unfold ordinary_terminal_loop_body in Run.
    destruct (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index i)])
      as [bound|r| |r|r]; cbn [bind_execution] in Run; try discriminate.
    split.
    - pose proof (eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Run) as Hty.
      destruct next; [reflexivity | discriminate].
    - eapply memory_initialized_extension_trans; [exact Initialized | eapply eval_region_memory_initialized_extension; exact Run]. }
  assert (Bodies : forall i current first_out first_memory second_out second_memory,
    i >= geometry_lower geometry -> i < hi ->
    memory_initialized_extension base current ->
    ordinary_terminal_loop_body f1 iw cfg context env induction [] [] body i [] current = Returned (first_out, first_memory) ->
    ordinary_terminal_loop_body f2 iw cfg context env induction [] [] next_body i [] current = Returned (second_out, second_memory) ->
    first_out = second_out /\ first_memory = second_memory).
  { intros i current first_out first_memory second_out second_memory Low High Initialized Run Candidate.
    destruct (Entry i current ltac:(lia) Initialized) as [bound [Bind Bound]].
    unfold ordinary_terminal_loop_body in Run, Candidate; rewrite Bind in Run, Candidate; cbn [bind_execution] in Run, Candidate.
    eapply Hnested; eassumption. }
  destruct (void_for_initialized_joint_completion f1 f2 iw _ _
    (geometry_lower geometry) hi (geometry_step geometry) lo memory left state1 right state2
    (memory_initialized_extension base) ltac:(lia) ltac:(lia) Hinit Preserve Bodies Left Right) as [<- <-].
  rewrite BindLeft in BindRight; injection BindRight as <-.
  eapply completed_region_unique; [exact Hsrc | exact Hcand].
Qed.

Lemma specialize_if_yes_context :
  forall iw scope expected facts types cond rs ts yes yes' no following,
    (forall cfg context base env memory first_fuel second_fuel out final other last,
       scope context ->
       check_execution_context iw context = Returned tt ->
       admission_environment_models iw cfg (execution_access_context context) base facts env ->
       memory_initialized_extension base memory ->
       eval_region_in_context first_fuel iw cfg context YieldExit ts yes env memory = Returned (out, final) ->
       eval_region_in_context second_fuel iw cfg context YieldExit ts yes' env memory = Returned (other, last) ->
       out = other /\ final = last) ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (IfInstruction cond rs ts yes no) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (RegionDo (IfInstruction cond rs ts yes' no) following) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types cond rs ts yes yes' no following Hnested
    cfg context base env memory [|f1] [|f2] out final other last Hscope Hctx Hmodels Hinit Hsrc Hcand;
    cbn [eval_region_in_context] in Hsrc, Hcand; rewrite Hctx in Hsrc, Hcand; cbn [bind_execution] in Hsrc, Hcand; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (IfInstruction cond rs ts yes no) env memory) as [[local1 state1]|r| |r|r] eqn:E1; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
    (IfInstruction cond rs ts yes' no) env memory) as [[local2 state2]|r| |r|r] eqn:E2; cbn [bind_execution] in Hcand; try discriminate.
  unfold eval_instruction_in_context in E1, E2; rewrite Hctx in E1, E2; cbn [bind_execution] in E1, E2.
  destruct (lookup_scalar env cond) as [v|r| |r|r]; cbn [bind_execution] in E1, E2; try discriminate.
  unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E1, E2.
  destruct (scalar_arguments_check iw [Integer W1] [v]); cbn [bind_execution] in E1, E2; try discriminate.
  destruct v as [ty z|ty]; cbn [bind_execution] in E1, E2; try discriminate.
  unfold check_typed_region_result in E1, E2.
  destruct (z =? 0)%Z.
  - destruct (eval_region_in_context f1 iw cfg context YieldExit ts no env memory)
      as [[v1 m1]|r| |r|r] eqn:En1; cbn [bind_execution] in E1; try discriminate.
    destruct (eval_region_in_context f2 iw cfg context YieldExit ts no env memory)
      as [[v2 m2]|r| |r|r] eqn:En2; cbn [bind_execution] in E2; try discriminate.
    destruct (completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ En1 En2) as [<- <-].
    destruct (runtime_arguments_check iw ts v1); cbn [bind_execution] in E1, E2; try discriminate.
    destruct (bind_runtime_values env rs v1); cbn [bind_execution] in E1, E2; try discriminate.
    inversion E1; inversion E2; subst.
    eapply completed_region_unique; [exact Hsrc | exact Hcand].
  - destruct (eval_region_in_context f1 iw cfg context YieldExit ts yes env memory)
      as [[v1 m1]|r| |r|r] eqn:Ey1; cbn [bind_execution] in E1; try discriminate.
    destruct (eval_region_in_context f2 iw cfg context YieldExit ts yes' env memory)
      as [[v2 m2]|r| |r|r] eqn:Ey2; cbn [bind_execution] in E2; try discriminate.
    destruct (Hnested cfg context base env memory f1 f2 v1 m1 v2 m2 Hscope Hctx Hmodels Hinit Ey1 Ey2) as [<- <-].
    destruct (runtime_arguments_check iw ts v1); cbn [bind_execution] in E1, E2; try discriminate.
    destruct (bind_runtime_values env rs v1); cbn [bind_execution] in E1, E2; try discriminate.
    inversion E1; inversion E2; subst.
    eapply completed_region_unique; [exact Hsrc | exact Hcand].
Qed.

Lemma specialize_if_no_context :
  forall iw scope expected facts types cond rs ts yes no no' following,
    (forall cfg context base env memory first_fuel second_fuel out final other last,
       scope context ->
       check_execution_context iw context = Returned tt ->
       admission_environment_models iw cfg (execution_access_context context) base facts env ->
       memory_initialized_extension base memory ->
       eval_region_in_context first_fuel iw cfg context YieldExit ts no env memory = Returned (out, final) ->
       eval_region_in_context second_fuel iw cfg context YieldExit ts no' env memory = Returned (other, last) ->
       out = other /\ final = last) ->
    forall cfg context base env memory first_fuel second_fuel out final other last,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      memory_initialized_extension base memory ->
      eval_region_in_context first_fuel iw cfg context expected types
        (RegionDo (IfInstruction cond rs ts yes no) following) env memory = Returned (out, final) ->
      eval_region_in_context second_fuel iw cfg context expected types
        (RegionDo (IfInstruction cond rs ts yes no') following) env memory = Returned (other, last) ->
      out = other /\ final = last.
Proof.
  intros iw scope expected facts types cond rs ts yes no no' following Hnested
    cfg context base env memory [|f1] [|f2] out final other last Hscope Hctx Hmodels Hinit Hsrc Hcand;
    cbn [eval_region_in_context] in Hsrc, Hcand; rewrite Hctx in Hsrc, Hcand; cbn [bind_execution] in Hsrc, Hcand; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (IfInstruction cond rs ts yes no) env memory) as [[local1 state1]|r| |r|r] eqn:E1; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
    (IfInstruction cond rs ts yes no') env memory) as [[local2 state2]|r| |r|r] eqn:E2; cbn [bind_execution] in Hcand; try discriminate.
  unfold eval_instruction_in_context in E1, E2; rewrite Hctx in E1, E2; cbn [bind_execution] in E1, E2.
  destruct (lookup_scalar env cond) as [v|r| |r|r]; cbn [bind_execution] in E1, E2; try discriminate.
  unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E1, E2.
  destruct (scalar_arguments_check iw [Integer W1] [v]); cbn [bind_execution] in E1, E2; try discriminate.
  destruct v as [ty z|ty]; cbn [bind_execution] in E1, E2; try discriminate.
  unfold check_typed_region_result in E1, E2.
  destruct (z =? 0)%Z.
  - destruct (eval_region_in_context f1 iw cfg context YieldExit ts no env memory)
      as [[v1 m1]|r| |r|r] eqn:En1; cbn [bind_execution] in E1; try discriminate.
    destruct (eval_region_in_context f2 iw cfg context YieldExit ts no' env memory)
      as [[v2 m2]|r| |r|r] eqn:En2; cbn [bind_execution] in E2; try discriminate.
    destruct (Hnested cfg context base env memory f1 f2 v1 m1 v2 m2 Hscope Hctx Hmodels Hinit En1 En2) as [<- <-].
    destruct (runtime_arguments_check iw ts v1); cbn [bind_execution] in E1, E2; try discriminate.
    destruct (bind_runtime_values env rs v1); cbn [bind_execution] in E1, E2; try discriminate.
    inversion E1; inversion E2; subst.
    eapply completed_region_unique; [exact Hsrc | exact Hcand].
  - destruct (eval_region_in_context f1 iw cfg context YieldExit ts yes env memory)
      as [[v1 m1]|r| |r|r] eqn:Ey1; cbn [bind_execution] in E1; try discriminate.
    destruct (eval_region_in_context f2 iw cfg context YieldExit ts yes env memory)
      as [[v2 m2]|r| |r|r] eqn:Ey2; cbn [bind_execution] in E2; try discriminate.
    destruct (completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ey1 Ey2) as [<- <-].
    destruct (runtime_arguments_check iw ts v1); cbn [bind_execution] in E1, E2; try discriminate.
    destruct (bind_runtime_values env rs v1); cbn [bind_execution] in E1, E2; try discriminate.
    inversion E1; inversion E2; subst.
    eapply completed_region_unique; [exact Hsrc | exact Hcand].
Qed.

Section Certification.
Context (iw : index_width) (scope : thread_execution_context -> Prop).
Context (checker : forall facts instruction, option (contextual_instruction_admission iw scope facts instruction)).

Definition certify_specialize_local (mode : specialize_mode) (expected : region_exit)
    (facts : admission_facts) (types : list runtime_type) (source candidate : structured_region)
    : option (specialize_region_rewrite iw scope expected facts types source candidate).
Proof.
  destruct mode as [| |branch|value|branch|value].
  - (* Mode 0: drop_empty_loop *)
    destruct source as [|inst following]; [exact None|].
    destruct inst;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _) _) => idtac
           | _ => exact None
           end).
    destruct arguments; [|exact None]; destruct initial; [|exact None];
      destruct results; [|exact None]; destruct types0; [|exact None].
    destruct (structured_region_eq_dec following candidate) as [<-|]; [|exact None].
    destruct (check_empty_loop_bounds iw facts lower upper step) eqn:Hbounds; [|exact None].
    exact (Some {| specialize_region_joint :=
      drop_empty_loop_sound iw scope expected facts types lower upper step induction body following Hbounds |}).
  - (* Mode 1: fold_unit_loop *)
    destruct source as [|inst following]; [exact None|].
    destruct inst;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _) _) => idtac
           | _ => exact None
           end).
    destruct arguments; [|exact None]; destruct initial; [|exact None];
      destruct results; [|exact None]; destruct types0; [|exact None].
    destruct (check_unit_loop_bounds iw facts lower upper step) eqn:Hbounds; [|exact None].
    destruct (Nat.eqb induction lower); [exact None|].
    destruct (region_binds_id induction body) eqn:Hb_iv; [exact None|].
    destruct (region_binds_id lower body) eqn:Hb_lo; [exact None|].
    destruct (disjoint_nat_listsb (region_top_defs body) (region_all_ids following)) eqn:Hdisj; [|exact None].
    destruct (splice_region (subst_region induction lower body) following) as [expected_cand|] eqn:Hsplice; [|exact None].
    destruct (structured_region_eq_dec expected_cand candidate) as [<-|]; [|exact None].
    exact (Some {| specialize_region_joint :=
      fold_unit_loop_sound iw scope expected facts types lower upper step induction body following expected_cand
        Hbounds Hb_iv Hb_lo Hdisj Hsplice |}).
  - (* Mode 2: specialize_if *)
    destruct source as [|inst following]; [exact None|].
    destruct inst;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (IfInstruction _ _ _ _ _) _) _) => idtac
           | _ => exact None
           end).
    destruct results; [|exact None]; destruct types0; [|exact None].
    destruct (check_static_bool facts condition branch) eqn:Hcond; [|exact None].
    destruct (disjoint_nat_listsb (region_top_defs (if branch then yes else no)) (region_all_ids following)) eqn:Hdisj; [|exact None].
    destruct (splice_region (if branch then yes else no) following) as [expected_cand|] eqn:Hsplice; [|exact None].
    destruct (structured_region_eq_dec expected_cand candidate) as [<-|]; [|exact None].
    exact (Some {| specialize_region_joint :=
      specialize_if_sound iw scope expected facts types condition yes no following expected_cand branch
        Hcond Hdisj Hsplice |}).
  - (* Mode 3: fold_compare *)
    destruct source as [|inst following]; [exact None|].
    destruct candidate as [|replaced next]; [exact None|].
    destruct inst;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (ScalarInstruction _ _ _) _) _) => idtac
           | _ => exact None
           end).
    destruct replaced;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ _ (RegionDo (ScalarInstruction _ _ _) _)) => idtac
           | _ => exact None
           end).
    destruct operation as [opcode ops res props].
    destruct opcode; [exact None | exact None | | exact None | exact None | exact None].
    destruct ops as [|t1 [|t2 [|? ?]]]; [exact None | exact None | | exact None].
    destruct t1; [exact None|]; destruct t2; [exact None|].
    destruct res as [w|]; [|exact None]; destruct w; [| exact None | exact None | exact None | exact None].
    destruct props; [|exact None].
    destruct operands as [|a [|b [|? ?]]]; [exact None | exact None | | exact None].
    destruct operands0; [|exact None].
    destruct (Nat.eq_dec result result0) as [<-|]; [|exact None].
    destruct (scalar_operation_eq_dec operation0 (fold_compare_const_op value)) as [->|]; [|exact None].
    destruct (structured_region_eq_dec following next) as [<-|]; [|exact None].
    destruct (check_static_index_compare iw facts predicate a b value) eqn:Hcmp; [|exact None].
    exact (Some {| specialize_region_joint :=
      fold_compare_sound iw scope expected facts types result predicate a b value following Hcmp |}).
  - (* Mode 4: fold_select *)
    destruct source as [|inst following]; [exact None|].
    destruct inst;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (ScalarInstruction _ _ _) _) _) => idtac
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (FloatingInstruction _ _ _) _) _) => idtac
           | _ => exact None
           end).
    + (* ScalarInstruction Select *)
      destruct operation as [opcode ops res props].
      destruct opcode; [exact None | exact None | exact None | exact None | | exact None].
      destruct operands as [|cond [|lhs [|rhs [|? ?]]]]; [exact None | exact None | exact None | | exact None].
      destruct (check_static_bool facts cond branch) eqn:Hcond; [|exact None].
      destruct (Nat.eqb result (if branch then lhs else rhs)); [exact None|].
      destruct (region_binds_id result following) eqn:Hb_dst; [exact None|].
      destruct (region_binds_id (if branch then lhs else rhs) following) eqn:Hb_ch; [exact None|].
      destruct (structured_region_eq_dec (subst_region result (if branch then lhs else rhs) following) candidate) as [<-|]; [|exact None].
      exact (Some {| specialize_region_joint :=
        fold_scalar_select_sound iw scope expected facts types result ops res props cond lhs rhs branch following
          Hcond Hb_dst Hb_ch |}).
    + (* FloatingInstruction FloatSelect *)
      destruct operation;
        try (lazymatch goal with
             | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (FloatingInstruction _ (FloatSelect _) _) _) _) => idtac
             | _ => exact None
             end).
      destruct operands as [|cond [|lhs [|rhs [|? ?]]]]; [exact None | exact None | exact None | | exact None].
      destruct (check_static_bool facts cond branch) eqn:Hcond; [|exact None].
      destruct (Nat.eqb result (if branch then lhs else rhs)); [exact None|].
      destruct (region_binds_id result following) eqn:Hb_dst; [exact None|].
      destruct (region_binds_id (if branch then lhs else rhs) following) eqn:Hb_ch; [exact None|].
      destruct (structured_region_eq_dec (subst_region result (if branch then lhs else rhs) following) candidate) as [<-|]; [|exact None].
      exact (Some {| specialize_region_joint :=
        fold_float_select_sound iw scope expected facts types result format cond lhs rhs branch following
          Hcond Hb_dst Hb_ch |}).
  - (* Mode 5: fold_compare_select *)
    destruct source as [|cmp_inst rest_src]; [exact None|].
    destruct rest_src as [|sel_inst following]; [exact None|].
    destruct candidate as [|cand_cmp cand_rest]; [exact None|].
    destruct cmp_inst;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (ScalarInstruction _ _ _) _) _) => idtac
           | _ => exact None
           end).
    destruct cand_cmp;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ _ (RegionDo (ScalarInstruction _ _ _) _)) => idtac
           | _ => exact None
           end).
    destruct operation as [opcode ops res props].
    destruct opcode; [exact None | exact None | | exact None | exact None | exact None].
    destruct ops as [|t1 [|t2 [|? ?]]]; [exact None | exact None | | exact None].
    destruct t1; [exact None|]; destruct t2; [exact None|].
    destruct res as [w|]; [|exact None]; destruct w; [| exact None | exact None | exact None | exact None].
    destruct props; [|exact None].
    destruct operands as [|a [|b [|? ?]]]; [exact None | exact None | | exact None].
    destruct operands0; [|exact None].
    destruct (Nat.eq_dec result result0) as [<-|]; [|exact None].
    destruct (scalar_operation_eq_dec operation0 (fold_compare_const_op value)) as [->|]; [|exact None].
    destruct (check_static_index_compare iw facts predicate a b value) eqn:Hcmp; [|exact None].
    destruct sel_inst;
      try (lazymatch goal with
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo _ (RegionDo (ScalarInstruction _ _ _) _)) _) => idtac
           | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo _ (RegionDo (FloatingInstruction _ _ _) _)) _) => idtac
           | _ => exact None
           end).
    + (* ScalarInstruction Select *)
      destruct operation as [sel_opcode sel_ops sel_res sel_props].
      destruct sel_opcode; [exact None | exact None | exact None | exact None | | exact None].
      destruct operands as [|cond [|lhs [|rhs [|? ?]]]]; [exact None | exact None | exact None | | exact None].
      destruct (Nat.eq_dec cond result) as [->|]; [|exact None].
      destruct (Nat.eqb result0 (if value then lhs else rhs)); [exact None|].
      destruct (region_binds_id result0 following) eqn:Hb_dst; [exact None|].
      destruct (region_binds_id (if value then lhs else rhs) following) eqn:Hb_ch; [exact None|].
      destruct (structured_region_eq_dec (subst_region result0 (if value then lhs else rhs) following) cand_rest) as [<-|]; [|exact None].
      exact (Some {| specialize_region_joint :=
        fold_compare_scalar_select_sound iw scope expected facts types result predicate a b value
          result0 sel_ops sel_res sel_props lhs rhs following Hcmp Hb_dst Hb_ch |}).
    + (* FloatingInstruction FloatSelect *)
      destruct operation;
        try (lazymatch goal with
             | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo _ (RegionDo (FloatingInstruction _ (FloatSelect _) _) _)) _) => idtac
             | _ => exact None
             end).
      destruct operands as [|cond [|lhs [|rhs [|? ?]]]]; [exact None | exact None | exact None | | exact None].
      destruct (Nat.eq_dec cond result) as [->|]; [|exact None].
      destruct (Nat.eqb result0 (if value then lhs else rhs)); [exact None|].
      destruct (region_binds_id result0 following) eqn:Hb_dst; [exact None|].
      destruct (region_binds_id (if value then lhs else rhs) following) eqn:Hb_ch; [exact None|].
      destruct (structured_region_eq_dec (subst_region result0 (if value then lhs else rhs) following) cand_rest) as [<-|]; [|exact None].
      exact (Some {| specialize_region_joint :=
        fold_compare_float_select_sound iw scope expected facts types result predicate a b value
          result0 format lhs rhs following Hcmp Hb_dst Hb_ch |}).
Defined.

Fixpoint certify_specialize_path (mode : specialize_mode) (expected : region_exit)
    (facts : admission_facts) (types : list runtime_type) (path : list nat)
    (source candidate : structured_region) {struct source}
    : option (specialize_region_rewrite iw scope expected facts types source candidate).
Proof.
  destruct path as [|position rest]; [exact None|].
  destruct position as [|position].
  - destruct rest as [|sub_pos sub_rest].
    + exact (certify_specialize_local mode expected facts types source candidate).
    + destruct source as [|inst following]; [exact None|].
      destruct candidate as [|replaced next]; [exact None|].
      destruct (structured_region_eq_dec following next) as [<-|]; [|exact None].
      destruct inst;
        try (lazymatch goal with
             | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (IfInstruction _ _ _ _ _) _) _) => idtac
             | |- option (specialize_region_rewrite _ _ _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _) _) => idtac
             | _ => exact None
             end).
      * (* Enclosing IfInstruction *)
        destruct replaced;
          try (lazymatch goal with
               | |- option (specialize_region_rewrite _ _ _ _ _ _ (RegionDo (IfInstruction _ _ _ _ _) _)) => idtac
               | _ => exact None
               end).
        destruct (Nat.eq_dec condition condition0) as [<-|]; [|exact None].
        destruct (list_eq_dec Nat.eq_dec results results0) as [<-|]; [|exact None].
        destruct (list_eq_dec runtime_type_eq_dec types0 types1) as [<-|]; [|exact None].
        destruct sub_pos as [|[|?]].
        -- destruct (structured_region_eq_dec no no0) as [<-|]; [|exact None].
           destruct (certify_specialize_path mode YieldExit facts types0 sub_rest yes yes0) as [nested|]; [|exact None].
           exact (Some {| specialize_region_joint :=
             specialize_if_yes_context iw scope expected facts types condition results types0 yes yes0 no following
               (specialize_region_joint _ _ _ _ _ _ _ nested) |}).
        -- destruct (structured_region_eq_dec yes yes0) as [<-|]; [|exact None].
           destruct (certify_specialize_path mode YieldExit facts types0 sub_rest no no0) as [nested|]; [|exact None].
           exact (Some {| specialize_region_joint :=
             specialize_if_no_context iw scope expected facts types condition results types0 yes no no0 following
               (specialize_region_joint _ _ _ _ _ _ _ nested) |}).
        -- exact None.
      * (* Enclosing void ForInstruction *)
        destruct arguments; [|exact None]; destruct initial; [|exact None];
          destruct results; [|exact None]; destruct types0; [|exact None].
        destruct replaced;
          try (lazymatch goal with
               | |- option (specialize_region_rewrite _ _ _ _ _ _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ _) _)) => idtac
               | _ => exact None
               end).
        destruct arguments; [|exact None]; destruct initial; [|exact None];
          destruct results; [|exact None]; destruct types0; [|exact None].
        destruct (Nat.eq_dec lower lower0) as [<-|]; [|exact None].
        destruct (Nat.eq_dec upper upper0) as [<-|]; [|exact None].
        destruct (Nat.eq_dec step step0) as [<-|]; [|exact None].
        destruct (Nat.eq_dec induction induction0) as [<-|]; [|exact None].
        destruct (derive_loop_geometry facts lower upper step) as [geometry|]; [|exact None].
        destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Hgeom; [|exact None].
        destruct (admission_bind facts induction
          (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))) as [localfacts|] eqn:Hbind; [|exact None].
        destruct (certify_specialize_path mode YieldExit localfacts [] (sub_pos :: sub_rest) body body0) as [nested|]; [|exact None].
        exact (Some {| specialize_region_joint :=
          specialize_void_for_context iw scope expected facts types lower upper step induction body body0 following
            geometry localfacts Hgeom Hbind (specialize_region_joint _ _ _ _ _ _ _ nested) |}).
  - destruct source as [|inst following]; [exact None|].
    destruct candidate as [|replaced next]; [exact None|].
    destruct (structured_instruction_eq_dec inst replaced) as [<-|]; [|exact None].
    destruct (certify_precise_contextual_instruction iw scope checker facts inst) as [checked|]; [|exact None].
    destruct (certify_specialize_path mode expected (contextual_instruction_next _ _ _ _ checked) types
      (position :: rest) following next) as [tail|]; [|exact None].
    exact (Some {| specialize_region_joint :=
      specialize_sequence_step iw scope expected facts types inst following next checked
        (specialize_region_joint _ _ _ _ _ _ _ tail) |}).
Defined.

End Certification.
