(** * Decidable certifier and exact soundness proof for [loop.hoist_invariant].
    Hoists a loop-invariant primitive instruction (pure computation or readonly
    rank-one [LoadInstruction]) from 0-based index [k] inside a [ForInstruction]
    body (both void and carried loops) to immediately before the loop, at any
    void-loop or conditional nesting depth.
    Soundness proves exact forward execution ([S fuel]) and exact joint
    completion ([out = other /\ final = last], identical byte memory), using no
    axioms and no [Reals]. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes MixedOperands Structured RuntimeStructured StructuredIR RuntimeMemory SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory Memref KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import
  base.EnvironmentAgreement
  base.ContractArguments
  execution.StructuredEquality
  execution.BoundedStructured
  execution.StructuredBindingFrame
  execution.StructuredFuelMonotonicity
  execution.IterationFootprints
  execution.IterationIndependence
  scheduling.ScopedIdentityAgreement
  scheduling.ScopedIdentityExecution
  memory.StoreScheduling
  memory.MemoryInstructionScheduling
  memory.RankOneAccess
  admission.LoopAdmission
  admission.ProgramAdmission
  admission.MappedLoopAdmission
  admission.PreciseContextualAdmission
  contextual.ContextualAdmission
  rewrite.AdmittedReplacement
  reindex.EquivReplacement
  reindex.InterchangeFootprint
  reindex.StraightLineFootprint.
Import ListNotations.
Open Scope Z_scope.

(** ** Basic environment, identifier, and loop helpers. *)

Lemma existing_bindings_preserved_refl : forall env, existing_bindings_preserved env env.
Proof. intros env id v H; exact H. Qed.

Lemma existing_bindings_preserved_trans : forall e1 e2 e3,
  existing_bindings_preserved e1 e2 ->
  existing_bindings_preserved e2 e3 ->
  existing_bindings_preserved e1 e3.
Proof. intros e1 e2 e3 H1 H2 id v Hv; apply H2, H1; exact Hv. Qed.

Lemma existing_bindings_lookup : forall ids first second values,
  existing_bindings_preserved first second ->
  lookup_bindings first ids = Returned values ->
  lookup_bindings second ids = Returned values.
Proof.
  induction ids as [|id rest IH]; intros first second values Hpres E;
    cbn [lookup_bindings] in E |- *.
  - exact E.
  - destruct (first id) as [v|] eqn:Ev; [|discriminate].
    destruct (lookup_bindings first rest) as [vs|r| |r|r] eqn:Erest;
      cbn [bind_execution] in E; try discriminate.
    rewrite (Hpres id v Ev), (IH first second vs Hpres Erest).
    exact E.
Qed.

Lemma existing_index_operand_lookup : forall iw first second op z,
  existing_bindings_preserved first second ->
  resolve_index_operand iw first op = Returned z ->
  resolve_index_operand iw second op = Returned z.
Proof.
  intros iw first second [v|id] z Hpres E; cbn [resolve_index_operand] in E |- *.
  - exact E.
  - destruct (first id) as [[[ty bits|ty]|d|f|fmt d]|] eqn:Ev; try discriminate.
    destruct ty; try discriminate.
    rewrite (Hpres id _ Ev); exact E.
Qed.

Lemma existing_index_operands_lookup : forall iw operands first second zs,
  existing_bindings_preserved first second ->
  resolve_index_operands iw first operands = Returned zs ->
  resolve_index_operands iw second operands = Returned zs.
Proof.
  induction operands as [|op rest IH]; intros first second zs Hpres E;
    cbn [resolve_index_operands] in E |- *.
  - exact E.
  - destruct (resolve_index_operand iw first op) as [z|r| |r|r] eqn:Eop;
      cbn [bind_execution] in E; try discriminate.
    destruct (resolve_index_operands iw first rest) as [tail|r| |r|r] eqn:Erest;
      cbn [bind_execution] in E; try discriminate.
    rewrite (existing_index_operand_lookup iw first second op z Hpres Eop),
            (IH first second tail Hpres Erest).
    exact E.
Qed.

Lemma existing_runtime_view_cast : forall iw first second src ty v,
  existing_bindings_preserved first second ->
  eval_runtime_view_cast iw first src ty = Returned v ->
  eval_runtime_view_cast iw second src ty = Returned v.
Proof.
  intros iw first second src ty v Hpres E; unfold eval_runtime_view_cast in E |- *.
  destruct (lookup_runtime_view first src) as [b|r| |r|r] eqn:Eb;
    cbn [bind_execution] in E; try discriminate.
  rewrite (existing_view_lookup first second src b Hpres Eb); exact E.
Qed.

Lemma existing_runtime_view_subview : forall iw first second src offsets sizes steps ty v,
  existing_bindings_preserved first second ->
  eval_runtime_view_subview iw first src offsets sizes steps ty = Returned v ->
  eval_runtime_view_subview iw second src offsets sizes steps ty = Returned v.
Proof.
  intros iw first second src offsets sizes steps ty v Hpres E;
    unfold eval_runtime_view_subview in E |- *.
  destruct (lookup_runtime_view first src) as [b|r| |r|r] eqn:Eb;
    cbn [bind_execution] in E; try discriminate.
  destruct (resolve_index_operands iw first offsets) as [os|r| |r|r] eqn:Eo;
    cbn [bind_execution] in E; try discriminate.
  destruct (resolve_index_operands iw first sizes) as [ns|r| |r|r] eqn:En;
    cbn [bind_execution] in E; try discriminate.
  destruct (resolve_index_operands iw first steps) as [ss|r| |r|r] eqn:Es;
    cbn [bind_execution] in E; try discriminate.
  rewrite (existing_view_lookup first second src b Hpres Eb),
          (existing_index_operands_lookup iw offsets first second os Hpres Eo),
          (existing_index_operands_lookup iw sizes first second ns Hpres En),
          (existing_index_operands_lookup iw steps first second ss Hpres Es).
  exact E.
Qed.

Fixpoint hoist_nat_nodupb (ids : list nat) : bool :=
  match ids with
  | [] => true
  | x :: rest => negb (existsb (Nat.eqb x) rest) && hoist_nat_nodupb rest
  end.

Lemma hoist_nat_nodupb_sound : forall ids, hoist_nat_nodupb ids = true -> NoDup ids.
Proof.
  induction ids as [|x rest IH]; intros Check; cbn in Check; [constructor|].
  apply andb_true_iff in Check as [Fresh Rest]; constructor; [|exact (IH Rest)].
  intros Member; apply negb_true_iff in Fresh; rewrite <- not_true_iff_false in Fresh.
  apply Fresh, existsb_exists; exists x; split; [exact Member|apply Nat.eqb_refl].
Qed.

Definition id_absent_listb (target : nat) (ids : list nat) : bool :=
  negb (existsb (Nat.eqb target) ids).

Lemma id_absent_listb_sound : forall target ids,
  id_absent_listb target ids = true -> identities_in_scope (fun id => id <> target) ids.
Proof.
  intros target ids Check; unfold id_absent_listb in Check.
  apply negb_true_iff in Check; rewrite <- not_true_iff_false in Check.
  apply Forall_forall; intros id Hin Heq; subst id.
  apply Check, existsb_exists; exists target; split; [exact Hin|apply Nat.eqb_refl].
Qed.

Definition id_absent_instructionb (target : nat) (inst : structured_instruction) : bool :=
  id_absent_listb target (structured_instruction_identities inst).

Definition id_absent_regionb (target : nat) (region : structured_region) : bool :=
  id_absent_listb target (structured_region_identities region).

Lemma id_absent_instructionb_sound : forall target inst,
  id_absent_instructionb target inst = true ->
  scoped_structured_instruction (fun id => id <> target) inst.
Proof. intros target inst Check; apply id_absent_listb_sound; exact Check. Qed.

Lemma id_absent_regionb_sound : forall target region,
  id_absent_regionb target region = true ->
  scoped_structured_region (fun id => id <> target) region.
Proof. intros target region Check; apply id_absent_listb_sound; exact Check. Qed.

Fixpoint structured_region_bound_ids (region : structured_region) : list nat :=
  match region with
  | RegionEnd _ _ => []
  | RegionDo inst following =>
      structured_instruction_bound_ids inst ++ structured_region_bound_ids following
  end
with structured_instruction_bound_ids (inst : structured_instruction) : list nat :=
  match inst with
  | ScalarInstruction res _ _
  | LoadInstruction res _ _
  | DimInstruction res _ _
  | CastInstruction res _ _
  | SubViewInstruction res _ _ _ _ _
  | GpuIdentityInstruction res _ _
  | FloatingInstruction res _ _ => [res]
  | StoreInstruction _ _ _
  | BarrierInstruction _ _
  | UnsupportedInstruction _ => []
  | IfInstruction _ results _ yes no =>
      results ++ structured_region_bound_ids yes ++ structured_region_bound_ids no
  | ForInstruction _ _ _ iv args _ results _ body =>
      iv :: args ++ results ++ structured_region_bound_ids body
  end.

Definition id_not_bound_regionb (target : nat) (region : structured_region) : bool :=
  id_absent_listb target (structured_region_bound_ids region).

Lemma run_typed_for_indexed_complete :
  forall A first_fuel second_fuel iw check (first second : typed_loop_body A)
    (P : byte_memory -> Prop) lower upper step,
    (first_fuel <= second_fuel)%nat ->
    0 < step ->
    (forall i vs m out m',
      lower <= i -> i < upper -> P m ->
      first i vs m = Returned (out, m') ->
      second i vs m = Returned (out, m') /\ P m') ->
    forall iv values m out final,
      lower <= iv -> P m ->
      run_typed_for first_fuel iw check first iv upper step values m = Returned (out, final) ->
      run_typed_for second_fuel iw check second iv upper step values m = Returned (out, final).
Proof.
  intros A first_fuel; induction first_fuel as [|first_fuel IH];
    intros second_fuel iw check first second P lower upper step Hfuel Hstep Hbody iv values m out final Hlow Hp E.
  - cbn [run_typed_for] in E; destruct (iv <? upper) eqn:Active; [discriminate|].
    destruct second_fuel; cbn [run_typed_for]; rewrite Active; exact E.
  - destruct second_fuel as [|second_fuel]; [lia|].
    cbn [run_typed_for] in E |- *; destruct (iv <? upper) eqn:Active; [|exact E].
    destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
    unfold check_typed_region_result in E |- *.
    destruct (first iv values m) as [[next state]|r| |r|r] eqn:Estep;
      cbn [bind_execution] in E; try discriminate.
    destruct (Hbody iv values m next state Hlow (proj1 (Z.ltb_lt _ _) Active) Hp Estep)
      as [Esecond Hstate].
    rewrite Esecond; cbn [bind_execution].
    destruct (check next); cbn [bind_execution] in E |- *; [|discriminate].
    eapply IH; [lia|exact Hstep|exact Hbody|lia|exact Hstate|exact E].
Qed.

Lemma eval_region_do_S : forall fuel iw cfg context expected types inst next env memory,
  check_execution_context iw context = Returned tt ->
  eval_region_in_context (S fuel) iw cfg context expected types (RegionDo inst next) env memory =
  bind_execution (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) inst env memory)
    (fun '(local, m) => eval_region_in_context fuel iw cfg context expected types next local m).
Proof.
  intros fuel iw cfg context expected types inst next env memory Hctx.
  cbn [eval_region_in_context]; rewrite Hctx; reflexivity.
Qed.

(** ** Unconditional initialization-extension preservation of structured execution. *)

Lemma eval_runtime_store_initialized_extension : forall iw cfg ctx memory binding args value final,
  eval_runtime_memref_store iw cfg ctx memory binding args value = Returned final ->
  memory_initialized_extension memory final.
Proof.
  intros iw cfg ctx memory binding args value final E.
  rewrite runtime_store_erasure_equation in E.
  destruct (runtime_view_check binding); [|discriminate].
  destruct (runtime_view_layout binding) as [view|]; [|discriminate].
  destruct (runtime_store_value binding value) as [scalar|r| |r|r];
    cbn [bind_execution] in E; try discriminate.
  eapply memref_store_initialized_extension; exact E.
Qed.

Lemma eval_instruction_preserves_initialized_extension :
  forall iw cfg context fuel,
    (forall expected types region env memory out final,
      eval_region_in_context fuel iw cfg context expected types region env memory = Returned (out, final) ->
      memory_initialized_extension memory final) ->
    forall instruction env memory local final,
      eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        instruction env memory = Returned (local, final) ->
      memory_initialized_extension memory final.
Proof.
  intros iw cfg context fuel IHreg instruction env memory local final E.
  destruct instruction; unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|r| |r|r];
    cbn [bind_execution] in E; try discriminate.
  - destruct (lookup_scalars env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_scalar _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_binding env value); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m'|r| |r|r] eqn:Estore;
      cbn [bind_execution] in E; try discriminate.
    inversion E; subst; eapply eval_runtime_store_initialized_extension; exact Estore.
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env dimension); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; apply memory_initialized_extension_refl.
  - rewrite (bind_binding_result_memory _ _ _ _ _ _ E); apply memory_initialized_extension_refl.
  - rewrite (bind_binding_result_memory _ _ _ _ _ _ E); apply memory_initialized_extension_refl.
  - destruct context; [discriminate|].
    destruct (lookup_scalars env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; apply memory_initialized_extension_refl.
  - destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty z|ty]; [|discriminate].
    unfold check_typed_region_result in E.
    destruct (z =? 0).
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types no env memory)
        as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in E; try discriminate.
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results vs); cbn [bind_execution] in E; try discriminate.
      inversion E; subst; eapply IHreg; exact Ebr.
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types yes env memory)
        as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in E; try discriminate.
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results vs); cbn [bind_execution] in E; try discriminate.
      inversion E; subst; eapply IHreg; exact Ebr.
  - destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_bindings env initial) as [vals|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; delta] &&
              runtime_arguments_check iw types vals); [|discriminate].
    destruct lo, hi, delta; try discriminate.
    destruct (0 <? signed_bits iw Index bits1); [|discriminate].
    destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ _ memory)
      as [[out m']|r| |r|r] eqn:Eloop; cbn [bind_execution] in E; try discriminate.
    destruct (bind_runtime_values env results out); cbn [bind_execution] in E; try discriminate.
    inversion E; subst.
    eapply (run_typed_for_preserves_memory_predicate _ _ _ _ _ (memory_initialized_extension memory)
      _ _ _ _ _ _ _ _ (memory_initialized_extension_refl memory) Eloop).
    Unshelve.
    intros i vs m ys n Hpm Eb; cbn beta in Eb.
    destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: vs))
      as [local'|r| |r|r]; cbn [bind_execution] in Eb; try discriminate.
    eapply memory_initialized_extension_trans; [exact Hpm|eapply IHreg; exact Eb].
  - destruct (lookup_bindings env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; apply memory_initialized_extension_refl.
Qed.

Theorem eval_region_preserves_initialized_extension :
  forall fuel iw cfg context expected types region env memory out final,
    eval_region_in_context fuel iw cfg context expected types region env memory = Returned (out, final) ->
    memory_initialized_extension memory final.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types region env memory out final E;
    cbn [eval_region_in_context] in E;
    destruct (check_execution_context iw context) as [[]|r| |r|r];
    cbn [bind_execution] in E; try discriminate.
  destruct region as [kind ids|inst following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E.
    destruct (lookup_bindings env ids); cbn [bind_execution] in E; try discriminate.
    destruct (runtime_arguments_check iw types _); cbn [bind_execution] in E; [|discriminate].
    inversion E; subst; apply memory_initialized_extension_refl.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      inst env memory) as [[local state]|r| |r|r] eqn:Estep; cbn [bind_execution] in E; try discriminate.
    eapply memory_initialized_extension_trans.
    + eapply eval_instruction_preserves_initialized_extension; [exact (IH iw cfg context)|exact Estep].
    + eapply IH; exact E.
Qed.

(** ** Region splitting and splicing at instruction index [k]. *)

Fixpoint splice_at (k : nat) (inst : structured_instruction) (body : structured_region)
  : option structured_region :=
  match k with
  | O => Some (RegionDo inst body)
  | S k' =>
      match body with
      | RegionDo head tail =>
          match splice_at k' inst tail with
          | Some tail' => Some (RegionDo head tail')
          | None => None
          end
      | RegionEnd _ _ => None
      end
  end.

Fixpoint split_region_at (k : nat) (body : structured_region)
  : option (list structured_instruction * structured_instruction * structured_region) :=
  match k, body with
  | O, RegionDo inst suffix => Some ([], inst, suffix)
  | S k', RegionDo inst rest =>
      match split_region_at k' rest with
      | Some (prefix, hoisted, suffix) => Some (inst :: prefix, hoisted, suffix)
      | None => None
      end
  | _, _ => None
  end.

Lemma split_region_at_sound : forall k body prefix hoisted suffix,
  split_region_at k body = Some (prefix, hoisted, suffix) ->
  body = fold_right RegionDo (RegionDo hoisted suffix) prefix /\
  splice_at k hoisted (fold_right RegionDo suffix prefix) = Some body.
Proof.
  induction k as [|k IH]; intros body prefix hoisted suffix E;
    destruct body as [kind ids|head rest]; cbn [split_region_at] in E; try discriminate.
  - inversion E; subst; split; reflexivity.
  - destruct (split_region_at k rest) as [[[pref h] suf]|] eqn:Erest; [|discriminate].
    inversion E; subst.
    destruct (IH rest pref hoisted suffix Erest) as [Hbody Hsplice].
    split; cbn [fold_right splice_at].
    + rewrite Hbody; reflexivity.
    + rewrite Hsplice, Hbody; reflexivity.
Qed.

(** ** Hoistable instruction classification and execution invariance. *)

Inductive hoistable_kind :=
  | HoistPure (res : nat)
  | HoistLoad (res view idx : nat).

Definition hoistable_result (kind : hoistable_kind) : nat :=
  match kind with
  | HoistPure res => res
  | HoistLoad res _ _ => res
  end.

Definition classify_hoistable (inst : structured_instruction) : option hoistable_kind :=
  match inst with
  | ScalarInstruction res _ _ => Some (HoistPure res)
  | FloatingInstruction res _ _ => Some (HoistPure res)
  | DimInstruction res _ _ => Some (HoistPure res)
  | CastInstruction res _ _ => Some (HoistPure res)
  | SubViewInstruction res _ _ _ _ _ => Some (HoistPure res)
  | LoadInstruction res view [idx] => Some (HoistLoad res view idx)
  | _ => None
  end.

Lemma hoistable_instruction_pure_result :
  forall iw cfg context f0 run0 inst res env m0 env_h m0',
    classify_hoistable inst = Some (HoistPure res) ->
    eval_instruction_in_context iw cfg context f0 run0 inst env m0 = Returned (env_h, m0') ->
    m0' = m0 /\
    (forall f1 run1, eval_instruction_in_context iw cfg context f1 run1 inst env m0 = Returned (env_h, m0)) /\
    exists val,
      bind_fresh env res val = Returned env_h /\
      forall f1 run1 env' m1 local' m1',
        existing_bindings_preserved env env' ->
        eval_instruction_in_context iw cfg context f1 run1 inst env' m1 = Returned (local', m1') ->
        m1' = m1 /\ bind_fresh env' res val = Returned local'.
Proof.
  intros iw cfg context f0 run0 inst res env m0 env_h m0' Hclass E0.
  destruct inst as [r op operands|r view indices| |r view dim|r src ty|r src offsets sizes steps ty| | | | |r op operands|];
    cbn [classify_hoistable] in Hclass; try discriminate.
  all: try (destruct indices as [|idx [|extra rest]]; discriminate).
  all: inversion Hclass; subst r; clear Hclass.
  - (* ScalarInstruction *)
    unfold eval_instruction_in_context in E0.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Ectx;
      cbn [bind_execution] in E0; try discriminate.
    destruct (lookup_scalars env operands) as [args|reason| |reason|reason] eqn:Eargs;
      cbn [bind_execution] in E0; try discriminate.
    destruct (eval_scalar iw op args) as [v|reason| |reason|reason] eqn:Eval;
      cbn [bind_execution] in E0; try discriminate.
    destruct (bind_fresh env res (ScalarBinding v)) as [next|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E0; try discriminate.
    inversion E0; subst next m0'; clear E0.
    split; [reflexivity|]; split.
    + intros f1 run1; unfold eval_instruction_in_context;
        rewrite Ectx; cbn [bind_execution]; rewrite Eargs; cbn [bind_execution];
        rewrite Eval; cbn [bind_execution]; rewrite Ebind; reflexivity.
    + exists (ScalarBinding v); split; [exact Ebind|].
      intros f1 run1 env' m1 local' m1' Hpres E1.
      unfold eval_instruction_in_context in E1; rewrite Ectx in E1; cbn [bind_execution] in E1.
      rewrite (existing_scalars_lookup operands env env' args Hpres Eargs) in E1; cbn [bind_execution] in E1.
      rewrite Eval in E1; cbn [bind_execution] in E1.
      destruct (bind_fresh env' res (ScalarBinding v)) as [loc|reason| |reason|reason] eqn:Eb1;
        cbn [bind_execution] in E1; try discriminate.
      inversion E1; subst; auto.
  - (* DimInstruction *)
    unfold eval_instruction_in_context in E0.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Ectx;
      cbn [bind_execution] in E0; try discriminate.
    destruct (lookup_runtime_view env view) as [d|reason| |reason|reason] eqn:Eview;
      cbn [bind_execution] in E0; try discriminate.
    destruct (lookup_scalar env dim) as [dv|reason| |reason|reason] eqn:Edim;
      cbn [bind_execution] in E0; try discriminate.
    destruct (eval_runtime_memref_dim iw d dv) as [v|reason| |reason|reason] eqn:Eval;
      cbn [bind_execution] in E0; try discriminate.
    destruct (bind_fresh env res (ScalarBinding v)) as [next|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E0; try discriminate.
    inversion E0; subst next m0'; clear E0.
    split; [reflexivity|]; split.
    + intros f1 run1; unfold eval_instruction_in_context;
        rewrite Ectx; cbn [bind_execution]; rewrite Eview; cbn [bind_execution];
        rewrite Edim; cbn [bind_execution]; rewrite Eval; cbn [bind_execution];
        rewrite Ebind; reflexivity.
    + exists (ScalarBinding v); split; [exact Ebind|].
      intros f1 run1 env' m1 local' m1' Hpres E1.
      unfold eval_instruction_in_context in E1; rewrite Ectx in E1; cbn [bind_execution] in E1.
      rewrite (existing_view_lookup env env' view d Hpres Eview) in E1; cbn [bind_execution] in E1.
      rewrite (existing_scalar_lookup env env' dim dv Hpres Edim) in E1; cbn [bind_execution] in E1.
      rewrite Eval in E1; cbn [bind_execution] in E1.
      destruct (bind_fresh env' res (ScalarBinding v)) as [loc|reason| |reason|reason] eqn:Eb1;
        cbn [bind_execution] in E1; try discriminate.
      inversion E1; subst; auto.
  - (* CastInstruction *)
    unfold eval_instruction_in_context, bind_binding_result in E0.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Ectx;
      cbn [bind_execution] in E0; try discriminate.
    destruct (eval_runtime_view_cast iw env src ty) as [v|reason| |reason|reason] eqn:Ecast;
      cbn [bind_execution] in E0; try discriminate.
    destruct (bind_fresh env res v) as [next|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E0; try discriminate.
    inversion E0; subst next m0'; clear E0.
    split; [reflexivity|]; split.
    + intros f1 run1; unfold eval_instruction_in_context, bind_binding_result;
        rewrite Ectx; cbn [bind_execution]; rewrite Ecast; cbn [bind_execution];
        rewrite Ebind; reflexivity.
    + exists v; split; [exact Ebind|].
      intros f1 run1 env' m1 local' m1' Hpres E1.
      unfold eval_instruction_in_context, bind_binding_result in E1;
        rewrite Ectx in E1; cbn [bind_execution] in E1.
      rewrite (existing_runtime_view_cast iw env env' src ty v Hpres Ecast) in E1;
        cbn [bind_execution] in E1.
      destruct (bind_fresh env' res v) as [loc|reason| |reason|reason] eqn:Eb1;
        cbn [bind_execution] in E1; try discriminate.
      inversion E1; subst; auto.
  - (* SubViewInstruction *)
    unfold eval_instruction_in_context, bind_binding_result in E0.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Ectx;
      cbn [bind_execution] in E0; try discriminate.
    destruct (eval_runtime_view_subview iw env src offsets sizes steps ty) as [v|reason| |reason|reason] eqn:Esub;
      cbn [bind_execution] in E0; try discriminate.
    destruct (bind_fresh env res v) as [next|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E0; try discriminate.
    inversion E0; subst next m0'; clear E0.
    split; [reflexivity|]; split.
    + intros f1 run1; unfold eval_instruction_in_context, bind_binding_result;
        rewrite Ectx; cbn [bind_execution]; rewrite Esub; cbn [bind_execution];
        rewrite Ebind; reflexivity.
    + exists v; split; [exact Ebind|].
      intros f1 run1 env' m1 local' m1' Hpres E1.
      unfold eval_instruction_in_context, bind_binding_result in E1;
        rewrite Ectx in E1; cbn [bind_execution] in E1.
      rewrite (existing_runtime_view_subview iw env env' src offsets sizes steps ty v Hpres Esub) in E1;
        cbn [bind_execution] in E1.
      destruct (bind_fresh env' res v) as [loc|reason| |reason|reason] eqn:Eb1;
        cbn [bind_execution] in E1; try discriminate.
      inversion E1; subst; auto.
  - (* FloatingInstruction *)
    unfold eval_instruction_in_context in E0.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Ectx;
      cbn [bind_execution] in E0; try discriminate.
    destruct (lookup_bindings env operands) as [args|reason| |reason|reason] eqn:Eargs;
      cbn [bind_execution] in E0; try discriminate.
    destruct (eval_floating_in (config_hardware cfg) iw op args) as [v|reason| |reason|reason] eqn:Eval;
      cbn [bind_execution] in E0; try discriminate.
    destruct (bind_fresh env res v) as [next|reason| |reason|reason] eqn:Ebind;
      cbn [bind_execution] in E0; try discriminate.
    inversion E0; subst next m0'; clear E0.
    split; [reflexivity|]; split.
    + intros f1 run1; unfold eval_instruction_in_context;
        rewrite Ectx; cbn [bind_execution]; rewrite Eargs; cbn [bind_execution];
        rewrite Eval; cbn [bind_execution]; rewrite Ebind; reflexivity.
    + exists v; split; [exact Ebind|].
      intros f1 run1 env' m1 local' m1' Hpres E1.
      unfold eval_instruction_in_context in E1; rewrite Ectx in E1; cbn [bind_execution] in E1.
      rewrite (existing_bindings_lookup operands env env' args Hpres Eargs) in E1;
        cbn [bind_execution] in E1.
      rewrite Eval in E1; cbn [bind_execution] in E1.
      destruct (bind_fresh env' res v) as [loc|reason| |reason|reason] eqn:Eb1;
        cbn [bind_execution] in E1; try discriminate.
      inversion E1; subst; auto.
Qed.

Lemma hoistable_instruction_load_result :
  forall iw cfg context f0 run0 res view idx env m0 env_h m0' read_binding read_desc,
    env view = Some read_binding ->
    runtime_view_layout read_binding = Some read_desc ->
    eval_instruction_in_context iw cfg context f0 run0 (LoadInstruction res view [idx]) env m0 = Returned (env_h, m0') ->
    m0' = m0 /\
    (forall f1 run1, eval_instruction_in_context iw cfg context f1 run1 (LoadInstruction res view [idx]) env m0 = Returned (env_h, m0)) /\
    exists val,
      bind_fresh env res val = Returned env_h /\
      forall f1 run1 env' m1 local' m1',
        existing_bindings_preserved env env' ->
        m1 (view_allocation read_desc) = m0 (view_allocation read_desc) ->
        eval_instruction_in_context iw cfg context f1 run1 (LoadInstruction res view [idx]) env' m1 = Returned (local', m1') ->
        m1' = m1 /\ bind_fresh env' res val = Returned local'.
Proof.
  intros iw cfg context f0 run0 res view idx env m0 env_h m0' read_binding read_desc Hview Hlayout E0.
  unfold eval_instruction_in_context in E0.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Ectx;
    cbn [bind_execution] in E0; try discriminate.
  destruct (lookup_runtime_view env view) as [b0|reason| |reason|reason] eqn:Eb0;
    cbn [bind_execution] in E0; try discriminate.
  pose proof (lookup_runtime_view_some env view b0 Eb0) as Hb0.
  assert (b0 = read_binding) by congruence; subst b0.
  destruct (lookup_scalars env [idx]) as [args|reason| |reason|reason] eqn:Eargs;
    cbn [bind_execution] in E0; try discriminate.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m0 read_binding args)
    as [val|reason| |reason|reason] eqn:Eload; cbn [bind_execution] in E0; try discriminate.
  destruct (bind_fresh env res val) as [next|reason| |reason|reason] eqn:Ebind;
    cbn [bind_execution] in E0; try discriminate.
  inversion E0; subst next m0'; clear E0.
  split; [reflexivity|]; split.
  - intros f1 run1; unfold eval_instruction_in_context;
      rewrite Ectx; cbn [bind_execution]; rewrite Eb0; cbn [bind_execution];
      rewrite Eargs; cbn [bind_execution]; rewrite Eload; cbn [bind_execution];
      rewrite Ebind; reflexivity.
  - exists val; split; [exact Ebind|].
    intros f1 run1 env' m1 local' m1' Hpres Hmem E1.
    unfold eval_instruction_in_context in E1; rewrite Ectx in E1; cbn [bind_execution] in E1.
    rewrite (existing_view_lookup env env' view read_binding Hpres Eb0) in E1; cbn [bind_execution] in E1.
    rewrite (existing_scalars_lookup [idx] env env' args Hpres Eargs) in E1; cbn [bind_execution] in E1.
    rewrite (runtime_load_allocation_local iw cfg (execution_access_context context) m1 m0 read_binding read_desc args Hlayout Hmem) in E1.
    rewrite Eload in E1; cbn [bind_execution] in E1.
    destruct (bind_fresh env' res val) as [loc|reason| |reason|reason] eqn:Eb1;
      cbn [bind_execution] in E1; try discriminate.
    inversion E1; subst; auto.
Qed.

(** ** Readonly allocation separation across arbitrary structured regions. *)

Lemma attached_parameter_binding : forall parameters values arguments env,
  NoDup (map fst parameters) ->
  attach_arguments parameters values = Returned arguments ->
  existing_bindings_preserved (argument_environment arguments) env ->
  forall pos id ty,
    nth_error parameters pos = Some (id, ty) ->
    exists value, nth_error values pos = Some value /\ env id = Some value.
Proof.
  intros parameters values arguments env Hnodup Hattach Hpres pos id ty Hparam.
  destruct (attach_arguments_exact parameters values arguments Hattach) as [Hsig Hvals].
  assert (Harg_ids : NoDup (argument_ids arguments)).
  { rewrite <- Hsig in Hnodup; unfold argument_signature in Hnodup; rewrite map_map in Hnodup; exact Hnodup. }
  rewrite <- Hsig in Hparam; unfold argument_signature in Hparam.
  rewrite nth_error_map in Hparam.
  destruct (nth_error arguments pos) as [arg|] eqn:Earg; [|discriminate].
  injection Hparam as <- <-.
  exists (argument_binding arg); split.
  - rewrite <- Hvals, nth_error_map, Earg; reflexivity.
  - apply Hpres, lookup_argument_member; [exact Harg_ids|eapply nth_error_In; exact Earg].
Qed.

Lemma contract_parameter_view_layout :
  forall iw cfg parameters schema values entries arguments env view_id pos width extent,
    NoDup (map fst parameters) ->
    input_contract_valid iw cfg (map snd parameters) schema values entries ->
    attach_arguments parameters values = Returned arguments ->
    existing_bindings_preserved (argument_environment arguments) env ->
    find_iteration_view parameters view_id = Some (pos, width, extent) ->
    exists binding desc,
      env view_id = Some binding /\
      runtime_view_layout binding = Some desc /\
      argument_view values pos = Some desc.
Proof.
  intros iw cfg parameters schema values entries arguments env view_id pos width extent
    Hnodup Hcontract Hattach Hpres Hfind.
  destruct (find_iteration_view_sound parameters view_id pos width extent Hfind) as [ty [Hparam Hshape]].
  destruct (attached_parameter_binding parameters values arguments env Hnodup Hattach Hpres pos view_id ty Hparam)
    as [val [Hval Henv]].
  assert (Hsig : nth_error (map snd parameters) pos = Some ty).
  { rewrite nth_error_map, Hparam; reflexivity. }
  destruct (iteration_view_shape_sound ty width extent Hshape) as [->|[fmt ->]].
  - destruct (input_contract_rank_one_view iw cfg (map snd parameters) schema values entries pos width extent val
      Hcontract Hsig Hval) as [desc [_ [-> [Harg _]]]].
    exists (MemrefBinding desc), desc; repeat split; assumption || reflexivity.
  - destruct (input_contract_rank_one_floating_view iw cfg (map snd parameters) schema values entries pos fmt width extent val
      Hcontract Hsig Hval) as [desc [_ [-> [Harg _]]]].
    exists (FloatingMemrefBinding fmt desc), desc; repeat split; assumption || reflexivity.
Qed.

Fixpoint region_stores_separated_from
  (parameters : list (nat * runtime_type)) (schema : input_contract_schema) (read_pos : nat)
  (region : structured_region) : bool :=
  match region with
  | RegionEnd _ _ => true
  | RegionDo inst following =>
      instruction_stores_separated_from parameters schema read_pos inst &&
      region_stores_separated_from parameters schema read_pos following
  end
with instruction_stores_separated_from
  (parameters : list (nat * runtime_type)) (schema : input_contract_schema) (read_pos : nat)
  (inst : structured_instruction) : bool :=
  match inst with
  | StoreInstruction store_view _ _ =>
      match find_iteration_view parameters store_view with
      | Some (store_pos, _, _) => iteration_separation_check schema read_pos store_pos
      | None => false
      end
  | IfInstruction _ _ _ yes no =>
      region_stores_separated_from parameters schema read_pos yes &&
      region_stores_separated_from parameters schema read_pos no
  | ForInstruction _ _ _ _ _ _ _ _ body =>
      region_stores_separated_from parameters schema read_pos body
  | ScalarInstruction _ _ _
  | LoadInstruction _ _ _
  | DimInstruction _ _ _
  | CastInstruction _ _ _
  | SubViewInstruction _ _ _ _ _ _
  | GpuIdentityInstruction _ _ _
  | FloatingInstruction _ _ _ => true
  | BarrierInstruction _ _
  | UnsupportedInstruction _ => false
  end.

Lemma region_stores_separated_from_split :
  forall parameters schema read_pos prefix hoisted suffix,
    region_stores_separated_from parameters schema read_pos
      (fold_right RegionDo (RegionDo hoisted suffix) prefix) = true ->
    Forall (fun inst => instruction_stores_separated_from parameters schema read_pos inst = true) prefix /\
    instruction_stores_separated_from parameters schema read_pos hoisted = true /\
    region_stores_separated_from parameters schema read_pos suffix = true.
Proof.
  intros parameters schema read_pos prefix hoisted suffix; induction prefix as [|hd tl IH]; intro H;
    cbn [fold_right region_stores_separated_from] in H; apply andb_true_iff in H as [H1 H2].
  - repeat split; [constructor|exact H1|exact H2].
  - destruct (IH H2) as [Htl [Hh Hs]]; repeat split; [constructor; assumption|exact Hh|exact Hs].
Qed.

Section AllocationFrame.
Context (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context)
  (parameters : list (nat * runtime_type)) (schema : input_contract_schema)
  (values : list runtime_binding) (entries : list allocation_entry) (arguments : list kernel_argument)
  (read_pos : nat) (read_desc : memref_descriptor).
Hypothesis Hnodup : NoDup (map fst parameters).
Hypothesis Hcontract : input_contract_valid iw cfg (map snd parameters) schema values entries.
Hypothesis Hattach : attach_arguments parameters values = Returned arguments.
Hypothesis Hread_arg : argument_view values read_pos = Some read_desc.

Lemma eval_instruction_preserves_allocation :
  forall fuel,
    (forall expected types region env memory out final,
      existing_bindings_preserved (argument_environment arguments) env ->
      region_stores_separated_from parameters schema read_pos region = true ->
      eval_region_in_context fuel iw cfg context expected types region env memory = Returned (out, final) ->
      final (view_allocation read_desc) = memory (view_allocation read_desc)) ->
    forall inst env memory local final,
      existing_bindings_preserved (argument_environment arguments) env ->
      instruction_stores_separated_from parameters schema read_pos inst = true ->
      eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        inst env memory = Returned (local, final) ->
      final (view_allocation read_desc) = memory (view_allocation read_desc).
Proof.
  intros fuel IHreg inst env memory local final Hpres Hsep E.
  destruct inst; cbn [instruction_stores_separated_from] in Hsep; try discriminate;
    unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|r| |r|r];
    cbn [bind_execution] in E; try discriminate.
  - (* Scalar *)
    destruct (lookup_scalars env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_scalar _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; reflexivity.
  - (* Load *)
    destruct (lookup_runtime_view env view); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; reflexivity.
  - (* Store *)
    destruct (find_iteration_view parameters view) as [[[store_pos store_w] store_ext]|] eqn:Hfind; [|discriminate].
    destruct (contract_parameter_view_layout iw cfg parameters schema values entries arguments env
      view store_pos store_w store_ext Hnodup Hcontract Hattach Hpres Hfind)
      as [store_binding [store_desc [Hstore_env [Hstore_layout Hstore_arg]]]].
    pose proof (contract_separated_allocations iw cfg parameters schema values entries Hcontract
      read_pos store_pos read_desc store_desc Hsep Hread_arg Hstore_arg) as Hdiff.
    destruct (lookup_runtime_view env view) as [b|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    pose proof (lookup_runtime_view_some env view b Eb) as Hb.
    assert (b = store_binding) by congruence; subst b.
    destruct (lookup_binding env value); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) memory store_binding _ _)
      as [m'|r| |r|r] eqn:Estore; cbn [bind_execution] in E; try discriminate.
    inversion E; subst.
    eapply runtime_store_other_allocation; [exact Hstore_layout|exact Estore|exact Hdiff].
  - (* Dim *)
    destruct (lookup_runtime_view env view); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env dimension); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; reflexivity.
  - (* Cast *)
    rewrite (bind_binding_result_memory _ _ _ _ _ _ E); reflexivity.
  - (* SubView *)
    rewrite (bind_binding_result_memory _ _ _ _ _ _ E); reflexivity.
  - (* GpuIdentity *)
    destruct context; [discriminate|].
    destruct (lookup_scalars env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; reflexivity.
  - (* If *)
    apply andb_true_iff in Hsep as [Hyes Hno].
    destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty z|ty]; [|discriminate].
    unfold check_typed_region_result in E.
    destruct (z =? 0).
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types no env memory)
        as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in E; try discriminate.
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results vs); cbn [bind_execution] in E; try discriminate.
      inversion E; subst; eapply IHreg; [exact Hpres|exact Hno|exact Ebr].
    + destruct (eval_region_in_context fuel iw cfg context YieldExit types yes env memory)
        as [[vs m']|r| |r|r] eqn:Ebr; cbn [bind_execution] in E; try discriminate.
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results vs); cbn [bind_execution] in E; try discriminate.
      inversion E; subst; eapply IHreg; [exact Hpres|exact Hyes|exact Ebr].
  - (* For *)
    destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_bindings env initial) as [vals|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (Nat.eqb (length arguments0) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; delta] &&
              runtime_arguments_check iw types vals); [|discriminate].
    destruct lo, hi, delta; try discriminate.
    destruct (0 <? signed_bits iw Index bits1); [|discriminate].
    destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ _ memory)
      as [[out m']|r| |r|r] eqn:Eloop; cbn [bind_execution] in E; try discriminate.
    destruct (bind_runtime_values env results out); cbn [bind_execution] in E; try discriminate.
    inversion E; subst.
    eapply (run_typed_for_preserves_memory_predicate _ _ _ _ _
      (fun m => m (view_allocation read_desc) = memory (view_allocation read_desc))
      _ _ _ _ _ _ _ _ eq_refl Eloop).
    Unshelve.
    intros i vs m ys n Hpm Eb; cbn beta in Eb.
    destruct (bind_runtime_values env (induction :: arguments0) (ScalarBinding (make_bits iw Index i) :: vs))
      as [local'|r| |r|r] eqn:Ebind; cbn [bind_execution] in Eb; try discriminate.
    rewrite <- Hpm.
    eapply IHreg; [|exact Hsep|exact Eb].
    eapply existing_bindings_preserved_trans; [exact Hpres|eapply bind_runtime_values_preserves_existing; exact Ebind].
  - (* Floating *)
    destruct (lookup_bindings env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh _ _ _); cbn [bind_execution] in E; try discriminate.
    inversion E; subst; reflexivity.
Qed.

Theorem eval_region_preserves_allocation :
  forall fuel expected types region env memory out final,
    existing_bindings_preserved (argument_environment arguments) env ->
    region_stores_separated_from parameters schema read_pos region = true ->
    eval_region_in_context fuel iw cfg context expected types region env memory = Returned (out, final) ->
    final (view_allocation read_desc) = memory (view_allocation read_desc).
Proof.
  induction fuel as [|fuel IH]; intros expected types region env memory out final Hpres Hsep E;
    cbn [eval_region_in_context] in E;
    destruct (check_execution_context iw context) as [[]|r| |r|r];
    cbn [bind_execution] in E; try discriminate.
  destruct region as [kind ids|inst following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E.
    destruct (lookup_bindings env ids); cbn [bind_execution] in E; try discriminate.
    destruct (runtime_arguments_check iw types _); cbn [bind_execution] in E; [|discriminate].
    inversion E; subst; reflexivity.
  - cbn [region_stores_separated_from] in Hsep; apply andb_true_iff in Hsep as [Hinst Hfol].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      inst env memory) as [[local state]|r| |r|r] eqn:Estep; cbn [bind_execution] in E; try discriminate.
    transitivity (state (view_allocation read_desc)).
    + eapply IH; [|exact Hfol|exact E].
      eapply existing_bindings_preserved_trans;
        [exact Hpres|eapply structured_instruction_preserves_existing; exact Estep].
    + eapply eval_instruction_preserves_allocation; [exact IH|exact Hpres|exact Hinst|exact Estep].
Qed.
End AllocationFrame.

(** ** Prefix and single-iteration correspondence. *)

Lemma eval_prefix_hoist_correspondence :
  forall iw cfg context expected types hoisted res val env_base (P_mem : byte_memory -> Prop)
    prefix suffix,
    check_execution_context iw context = Returned tt ->
    Forall (scoped_structured_instruction (fun id => id <> res)) prefix ->
    (forall inst f env m local m',
      In inst prefix ->
      existing_bindings_preserved env_base env ->
      P_mem m ->
      eval_instruction_in_context iw cfg context f (eval_region_in_context f iw cfg context)
        inst env m = Returned (local, m') ->
      P_mem m') ->
    (forall f env m local m',
      existing_bindings_preserved env_base env ->
      P_mem m ->
      eval_instruction_in_context iw cfg context f (eval_region_in_context f iw cfg context)
        hoisted env m = Returned (local, m') ->
      m' = m /\ bind_fresh env res val = Returned local) ->
    forall fuel env_s env_c m out final,
      environments_agree_in_scope (fun id => id <> res) env_s env_c ->
      env_c res = Some val ->
      existing_bindings_preserved env_base env_s ->
      P_mem m ->
      eval_region_in_context fuel iw cfg context expected types
        (fold_right RegionDo (RegionDo hoisted suffix) prefix) env_s m = Returned (out, final) ->
      eval_region_in_context fuel iw cfg context expected types
        (fold_right RegionDo suffix prefix) env_c m = Returned (out, final).
Proof.
  intros iw cfg context expected types hoisted res val env_base P_mem prefix suffix
    Hctx Hscoped Hpmem Hhoist.
  induction prefix as [|inst rest IH];
    intros fuel env_s env_c m out final Hagree Hval Hpres Hm Esrc;
    cbn [fold_right] in Esrc |- *.
  - (* Base case: prefix = [] *)
    destruct fuel as [|fuel]; cbn [eval_region_in_context] in Esrc;
      rewrite Hctx in Esrc; cbn [bind_execution] in Esrc; try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      hoisted env_s m) as [[local_h m1]|r| |r|r] eqn:Eh; cbn [bind_execution] in Esrc; try discriminate.
    destruct (Hhoist fuel env_s m local_h m1 Hpres Hm Eh) as [-> Hbind].
    assert (Hall : environments_agree local_h env_c).
    { intros id; destruct (Nat.eq_dec id res) as [->|Hneq].
      - rewrite (bind_fresh_lookup env_s res val local_h Hbind), Hval; reflexivity.
      - rewrite (bind_fresh_frame env_s res val local_h id Hbind Hneq); apply Hagree; exact Hneq. }
    eapply region_complete_more_fuel; [apply Nat.le_succ_diag_r|].
    eapply agreeing_region_complete; [exact Hall|exact Esrc].
  - (* Inductive step: prefix = inst :: rest *)
    inversion Hscoped as [|? ? Hinst_scoped Hrest_scoped]; subst.
    destruct fuel as [|fuel]; cbn [eval_region_in_context] in Esrc |- *;
      rewrite Hctx in Esrc |- *; cbn [bind_execution] in Esrc |- *; try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      inst env_s m) as [[mid_s m1]|r| |r|r] eqn:Einst; cbn [bind_execution] in Esrc; try discriminate.
    destruct (scoped_instruction_complete (fun id => id <> res) iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      inst env_s env_c m mid_s m1 Hinst_scoped Hagree
      (fun e ts b f s mem vs n Hb Ha Er => scoped_region_complete fuel (fun id => id <> res) iw cfg context e ts b f s mem vs n Hb Ha Er)
      Einst) as [mid_c [Einst_c Hmid_agree]].
    rewrite Einst_c; cbn [bind_execution].
    assert (Hmid_val : mid_c res = Some val).
    { eapply structured_instruction_preserves_existing; [exact Einst_c|exact Hval]. }
    assert (Hmid_pres : existing_bindings_preserved env_base mid_s).
    { eapply existing_bindings_preserved_trans;
        [exact Hpres|eapply structured_instruction_preserves_existing; exact Einst]. }
    assert (Hm1 : P_mem m1).
    { eapply Hpmem; [left; reflexivity|exact Hpres|exact Hm|exact Einst]. }
    eapply IH; [exact Hrest_scoped| |exact Hmid_agree|exact Hmid_val|exact Hmid_pres|exact Hm1|exact Esrc].
    intros i f env mem loc m' Hin; apply Hpmem; right; exact Hin.
Qed.

(** ** Certified region-tail rewrite interface and target hoist proof. *)

Section HoistPath.
Context (iw : index_width) (scope : thread_execution_context -> Prop)
  (parameters : list (nat * runtime_type)) (schema : input_contract_schema)
  (checker : forall facts instruction, option (contextual_instruction_admission iw scope facts instruction)).

Record hoist_region_rewrite (expected : region_exit) (facts : admission_facts)
  (types : list runtime_type) (source candidate : structured_region) := {
  hoist_region_forward :
    forall cfg context base env memory fuel out final,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      contract_environment iw parameters schema cfg env ->
      memory_initialized_extension base memory ->
      eval_region_in_context fuel iw cfg context expected types source env memory = Returned (out, final) ->
      eval_region_in_context (S fuel) iw cfg context expected types candidate env memory = Returned (out, final)
}.

Theorem hoist_region_joint :
  forall expected facts types source candidate
    (cert : hoist_region_rewrite expected facts types source candidate)
    cfg context base env memory first_fuel second_fuel out final other last,
    scope context ->
    check_execution_context iw context = Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    contract_environment iw parameters schema cfg env ->
    memory_initialized_extension base memory ->
    eval_region_in_context first_fuel iw cfg context expected types source env memory = Returned (out, final) ->
    eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (other, last) ->
    out = other /\ final = last.
Proof.
  intros expected facts types source candidate cert cfg context base env memory first_fuel second_fuel
    out final other last Hscope Hctx Hmodels Hcontract Hinit Hfirst Hsecond.
  pose proof (hoist_region_forward _ _ _ _ _ cert cfg context base env memory first_fuel out final
    Hscope Hctx Hmodels Hcontract Hinit Hfirst) as Hcand.
  exact (completed_region_unique iw cfg context expected types candidate env memory
    (S first_fuel) second_fuel out final other last Hcand Hsecond).
Qed.

(** Shared target hoist proof parameterized by pure or readonly-load evidence. *)
Lemma hoist_target_core expected facts types
  lower upper step iv args initial results loop_types
  prefix hoisted suffix following res
  (checked_hoisted : contextual_instruction_admission iw scope facts hoisted)
  (Hiv_args : id_absent_listb res (iv :: args ++ results) = true)
  (Hprefix_res : forallb (id_absent_instructionb res) prefix = true)
  (Hfol_res : id_absent_regionb res following = true)
  (Hinv :
    forall cfg context base env m0,
      scope context ->
      check_execution_context iw context = Returned tt ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      contract_environment iw parameters schema cfg env ->
      memory_initialized_extension base m0 ->
      exists env_h val (P_mem : byte_memory -> Prop),
        P_mem m0 /\
        bind_fresh env res val = Returned env_h /\
        (forall f1 run1, eval_instruction_in_context iw cfg context f1 run1 hoisted env m0 = Returned (env_h, m0)) /\
        (forall inst f env' m local m',
          In inst prefix ->
          existing_bindings_preserved env env' ->
          P_mem m ->
          eval_instruction_in_context iw cfg context f (eval_region_in_context f iw cfg context)
            inst env' m = Returned (local, m') ->
          P_mem m') /\
        (forall f env' m local m',
          existing_bindings_preserved env env' ->
          P_mem m ->
          eval_instruction_in_context iw cfg context f (eval_region_in_context f iw cfg context)
            hoisted env' m = Returned (local, m') ->
          m' = m /\ bind_fresh env' res val = Returned local) /\
        (forall f env' m out m',
          existing_bindings_preserved env env' ->
          P_mem m ->
          eval_region_in_context f iw cfg context YieldExit loop_types
            (fold_right RegionDo (RegionDo hoisted suffix) prefix) env' m = Returned (out, m') ->
          P_mem m')) :
  hoist_region_rewrite expected facts types
    (RegionDo (ForInstruction lower upper step iv args initial results loop_types
                (fold_right RegionDo (RegionDo hoisted suffix) prefix)) following)
    (RegionDo hoisted
      (RegionDo (ForInstruction lower upper step iv args initial results loop_types
                  (fold_right RegionDo suffix prefix)) following)).
Proof.
  constructor.
  intros cfg context base env m0 fuel out final Hscope Hctx Hmodels Hcontract Hinit Esrc.
  destruct (Hinv cfg context base env m0 Hscope Hctx Hmodels Hcontract Hinit)
    as [env_h [val [P_mem [Hpm0 [Hbind_h [Ehoist_outer [Hprefix_pm [Hhoist_inner Hbody_pm]]]]]]]].
  pose proof (id_absent_listb_sound res (iv :: args ++ results) Hiv_args) as Hscope_hdr.
  inversion Hscope_hdr as [|? ? Hiv_neq Hargs_res]; subst.
  apply Forall_app in Hargs_res as [Hargs_scope Hres_scope].
  assert (Hprefix_scoped : Forall (scoped_structured_instruction (fun id => id <> res)) prefix).
  { apply Forall_forall; intros i Hi; apply id_absent_instructionb_sound.
    rewrite forallb_forall in Hprefix_res; exact (Hprefix_res i Hi). }
  pose proof (id_absent_regionb_sound res following Hfol_res) as Hfol_scoped.
  assert (Hagree_outer : environments_agree_in_scope (fun id => id <> res) env env_h).
  { intros id Hneq; symmetry; eapply bind_fresh_frame; [exact Hbind_h|exact Hneq]. }
  pose proof (bind_fresh_lookup env res val env_h Hbind_h) as Henv_h_val.
  pose proof (bind_fresh_preserves_existing env res val env_h Hbind_h) as Henv_h_pres.
  destruct fuel as [|fuel]; cbn [eval_region_in_context] in Esrc;
    rewrite Hctx in Esrc; cbn [bind_execution] in Esrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (ForInstruction lower upper step iv args initial results loop_types
      (fold_right RegionDo (RegionDo hoisted suffix) prefix)) env m0)
    as [[env_after_s m_loop]|r| |r|r] eqn:Efor; cbn [bind_execution] in Esrc; try discriminate.
  (* Unpack source ForInstruction *)
  unfold eval_instruction_in_context in Efor; rewrite Hctx in Efor; cbn [bind_execution] in Efor.
  destruct (lookup_scalar env lower) as [lo|r| |r|r] eqn:Elo; cbn [bind_execution] in Efor; try discriminate.
  destruct (lookup_scalar env upper) as [hi|r| |r|r] eqn:Ehi; cbn [bind_execution] in Efor; try discriminate.
  destruct (lookup_scalar env step) as [delta|r| |r|r] eqn:Estep; cbn [bind_execution] in Efor; try discriminate.
  destruct (lookup_bindings env initial) as [init_vals|r| |r|r] eqn:Einit; cbn [bind_execution] in Efor; try discriminate.
  destruct (Nat.eqb (length args) (length loop_types) && Nat.eqb (length results) (length loop_types)) eqn:Elen;
    [|discriminate].
  unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Efor.
  destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; delta] &&
            runtime_arguments_check iw loop_types init_vals) eqn:Echk; [|discriminate].
  destruct lo as [tlo zlo|tlo]; try discriminate.
  destruct hi as [thi zhi|thi]; try discriminate.
  destruct delta as [tdelta zdelta|tdelta]; try discriminate.
  destruct (0 <? signed_bits iw Index zdelta) eqn:Hpos; [|discriminate].
  destruct (run_typed_for fuel iw (runtime_arguments_check iw loop_types) _ _ _ _ _ m0)
    as [[loop_out m_loop']|r| |r|r] eqn:Erun; cbn [bind_execution] in Efor; try discriminate.
  destruct (bind_runtime_values env results loop_out) as [after_s|r| |r|r] eqn:Ebind_res;
    cbn [bind_execution] in Efor; try discriminate.
  inversion Efor; subst after_s m_loop'; clear Efor.
  (* Build candidate run_typed_for *)
  assert (Erun_c :
    run_typed_for fuel iw (runtime_arguments_check iw loop_types)
      (fun index carried current =>
        bind_execution (bind_runtime_values env_h (iv :: args) (ScalarBinding (make_bits iw Index index) :: carried))
          (fun local => eval_region_in_context fuel iw cfg context YieldExit loop_types
            (fold_right RegionDo suffix prefix) local current))
      (signed_bits iw Index zlo) (signed_bits iw Index zhi) (signed_bits iw Index zdelta)
      init_vals m0 = Returned (loop_out, m_loop)).
  { eapply (run_typed_for_indexed_complete runtime_binding fuel fuel iw (runtime_arguments_check iw loop_types)
      _ _ P_mem (signed_bits iw Index zlo) (signed_bits iw Index zhi) (signed_bits iw Index zdelta)
      (Nat.le_refl fuel) (proj1 (Z.ltb_lt _ _) Hpos)); [|apply Z.le_refl|exact Hpm0|exact Erun].
    intros i vs m iter_out m' _ _ Hpm Eiter; cbn beta in Eiter |- *.
    destruct (bind_runtime_values env (iv :: args) (ScalarBinding (make_bits iw Index i) :: vs))
      as [iter_env_s|r| |r|r] eqn:Eiter_bind; cbn [bind_execution] in Eiter; try discriminate.
    destruct (scoped_bind_runtime_values (iv :: args) (fun id => id <> res) env env_h
      (ScalarBinding (make_bits iw Index i) :: vs) iter_env_s Hagree_outer
      ltac:(constructor; [exact Hiv_neq|exact Hargs_scope]) Eiter_bind)
      as [iter_env_c [Eiter_bind_c Hiter_agree]].
    rewrite Eiter_bind_c; cbn [bind_execution].
    pose proof (bind_runtime_values_preserves_existing _ _ _ _ Eiter_bind) as Hiter_pres.
    assert (Hiter_val : iter_env_c res = Some val).
    { eapply bind_runtime_values_preserves_existing; [exact Eiter_bind_c|exact Henv_h_val]. }
    split.
    - eapply (eval_prefix_hoist_correspondence iw cfg context YieldExit loop_types hoisted res val env P_mem
        prefix suffix Hctx Hprefix_scoped Hprefix_pm Hhoist_inner
        fuel iter_env_s iter_env_c m iter_out m' Hiter_agree Hiter_val Hiter_pres Hpm Eiter).
    - eapply Hbody_pm; [exact Hiter_pres|exact Hpm|exact Eiter]. }
  (* Bind results in env_h *)
  destruct (scoped_bind_runtime_values results (fun id => id <> res) env env_h loop_out env_after_s
    Hagree_outer Hres_scope Ebind_res) as [env_after_c [Ebind_res_c Hafter_agree]].
  (* Evaluate candidate region at fuel = S (S fuel) *)
  rewrite eval_region_do_S by exact Hctx.
  rewrite (Ehoist_outer (S fuel) (eval_region_in_context (S fuel) iw cfg context)); cbn [bind_execution].
  rewrite eval_region_do_S by exact Hctx.
  assert (Efor_c :
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lower upper step iv args initial results loop_types (fold_right RegionDo suffix prefix))
      env_h m0 = Returned (env_after_c, m_loop)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution].
    rewrite (existing_scalar_lookup env env_h lower _ Henv_h_pres Elo); cbn [bind_execution].
    rewrite (existing_scalar_lookup env env_h upper _ Henv_h_pres Ehi); cbn [bind_execution].
    rewrite (existing_scalar_lookup env env_h step _ Henv_h_pres Estep); cbn [bind_execution].
    rewrite (existing_bindings_lookup initial env env_h init_vals Henv_h_pres Einit); cbn [bind_execution].
    rewrite Elen; unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
    rewrite Echk, Hpos, Erun_c; cbn [bind_execution]; rewrite Ebind_res_c; reflexivity. }
  rewrite Efor_c; cbn [bind_execution].
  eapply scoped_region_complete; [exact Hfol_scoped|exact Hafter_agree|exact Esrc].
Qed.

Lemma hoist_target_pure expected facts types
  lower upper step iv args initial results loop_types
  prefix hoisted suffix following res
  (Hclass : classify_hoistable hoisted = Some (HoistPure res))
  (checked_hoisted : contextual_instruction_admission iw scope facts hoisted)
  (Hiv_args : id_absent_listb res (iv :: args ++ results) = true)
  (Hprefix_res : forallb (id_absent_instructionb res) prefix = true)
  (Hfol_res : id_absent_regionb res following = true) :
  hoist_region_rewrite expected facts types
    (RegionDo (ForInstruction lower upper step iv args initial results loop_types
                (fold_right RegionDo (RegionDo hoisted suffix) prefix)) following)
    (RegionDo hoisted
      (RegionDo (ForInstruction lower upper step iv args initial results loop_types
                  (fold_right RegionDo suffix prefix)) following)).
Proof.
  eapply (hoist_target_core expected facts types lower upper step iv args initial results loop_types
    prefix hoisted suffix following res checked_hoisted Hiv_args Hprefix_res Hfol_res).
  intros cfg context base env m0 Hscope Hctx Hmodels _ Hinit.
  destruct (contextual_instruction_total iw scope facts hoisted checked_hoisted
    cfg context base env m0 (N.to_nat (contextual_instruction_budget _ _ _ _ checked_hoisted))
    Hscope Hctx Hmodels Hinit (Nat.le_refl _)) as [env_h [m0' [E0 _]]].
  destruct (hoistable_instruction_pure_result iw cfg context _ _ hoisted res env m0 env_h m0' Hclass E0)
    as [-> [Eouter [val [Hbind Hinner]]]].
  exists env_h, val, (fun _ => True).
  split; [exact I|].
  split; [exact Hbind|].
  split; [exact Eouter|].
  split; [intros; exact I|].
  split; [intros f_in env_in m_in local_in m'_in Hpres _ E1; eapply Hinner; [exact Hpres|exact E1]|].
  intros; exact I.
Qed.

Lemma hoist_target_load expected facts types
  lower upper step iv args initial results loop_types
  prefix res view idx suffix following read_pos read_width read_extent
  (Hnodup_b : hoist_nat_nodupb (map fst parameters) = true)
  (Hfind : find_iteration_view parameters view = Some (read_pos, read_width, read_extent))
  (Hsep : region_stores_separated_from parameters schema read_pos
            (fold_right RegionDo (RegionDo (LoadInstruction res view [idx]) suffix) prefix) = true)
  (checked_hoisted : contextual_instruction_admission iw scope facts (LoadInstruction res view [idx]))
  (Hiv_args : id_absent_listb res (iv :: args ++ results) = true)
  (Hprefix_res : forallb (id_absent_instructionb res) prefix = true)
  (Hfol_res : id_absent_regionb res following = true) :
  hoist_region_rewrite expected facts types
    (RegionDo (ForInstruction lower upper step iv args initial results loop_types
                (fold_right RegionDo (RegionDo (LoadInstruction res view [idx]) suffix) prefix)) following)
    (RegionDo (LoadInstruction res view [idx])
      (RegionDo (ForInstruction lower upper step iv args initial results loop_types
                  (fold_right RegionDo suffix prefix)) following)).
Proof.
  eapply (hoist_target_core expected facts types lower upper step iv args initial results loop_types
    prefix (LoadInstruction res view [idx]) suffix following res checked_hoisted Hiv_args Hprefix_res Hfol_res).
  intros cfg context base env m0 Hscope Hctx Hmodels [values [entries [arguments [Hcontract [Hattach Harg_pres]]]]] Hinit.
  pose proof (hoist_nat_nodupb_sound _ Hnodup_b) as Hnodup.
  destruct (contract_parameter_view_layout iw cfg parameters schema values entries arguments env
    view read_pos read_width read_extent Hnodup Hcontract Hattach Harg_pres Hfind)
    as [read_binding [read_desc [Hread_env [Hread_layout Hread_arg]]]].
  destruct (contextual_instruction_total iw scope facts (LoadInstruction res view [idx]) checked_hoisted
    cfg context base env m0 (N.to_nat (contextual_instruction_budget _ _ _ _ checked_hoisted))
    Hscope Hctx Hmodels Hinit (Nat.le_refl _)) as [env_h [m0' [E0 _]]].
  destruct (hoistable_instruction_load_result iw cfg context _ _ res view idx env m0 env_h m0'
    read_binding read_desc Hread_env Hread_layout E0)
    as [-> [Eouter [val [Hbind Hinner]]]].
  destruct (region_stores_separated_from_split parameters schema read_pos prefix
    (LoadInstruction res view [idx]) suffix Hsep) as [Hprefix_sep [_ _]].
  exists env_h, val, (fun m => m (view_allocation read_desc) = m0 (view_allocation read_desc)).
  split; [reflexivity|].
  split; [exact Hbind|].
  split; [exact Eouter|].
  split.
  - intros inst f_in env_in m local m' Hin Hpres Hpm Einst.
    rewrite <- Hpm.
    eapply (eval_instruction_preserves_allocation iw cfg context parameters schema values entries arguments
      read_pos read_desc Hnodup Hcontract Hattach Hread_arg f_in
      (eval_region_preserves_allocation iw cfg context parameters schema values entries arguments
        read_pos read_desc Hnodup Hcontract Hattach Hread_arg f_in)
      inst env_in m local m').
    + eapply existing_bindings_preserved_trans; [exact Harg_pres|exact Hpres].
    + rewrite Forall_forall in Hprefix_sep; exact (Hprefix_sep inst Hin).
    + exact Einst.
  - split.
    + intros f_in env_in m local m' Hpres Hpm E1.
      eapply Hinner; [exact Hpres|exact Hpm|exact E1].
    + intros f_in env_in m out m' Hpres Hpm Ebody.
      rewrite <- Hpm.
      eapply (eval_region_preserves_allocation iw cfg context parameters schema values entries arguments
        read_pos read_desc Hnodup Hcontract Hattach Hread_arg f_in YieldExit loop_types _ env_in m out m').
      * eapply existing_bindings_preserved_trans; [exact Harg_pres|exact Hpres].
      * exact Hsep.
      * exact Ebody.
Qed.

(** ** Path composition combinators. *)

Lemma hoist_step_prefix expected facts types inst following next
  (checked : contextual_instruction_admission iw scope facts inst)
  (tail : hoist_region_rewrite expected (contextual_instruction_next _ _ _ _ checked) types following next) :
  hoist_region_rewrite expected facts types (RegionDo inst following) (RegionDo inst next).
Proof.
  constructor.
  intros cfg context base env memory fuel out final Hscope Hctx Hmodels Hcontract Hinit Esrc.
  destruct fuel as [|fuel]; cbn [eval_region_in_context] in Esrc;
    rewrite Hctx in Esrc; cbn [bind_execution] in Esrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    inst env memory) as [[local state]|r| |r|r] eqn:Estep; cbn [bind_execution] in Esrc; try discriminate.
  destruct (completed_instruction_models iw scope facts inst checked cfg context base env memory fuel local state
    Hscope Hctx Hmodels Hinit Estep) as [Hlocal Hstate].
  pose proof (contract_environment_preserved iw parameters schema cfg env local Hcontract
    (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Estep)) as Hlocal_contract.
  rewrite eval_region_do_S by exact Hctx.
  rewrite (instruction_complete_more_fuel iw cfg context fuel (S fuel)
    (eval_region_in_context fuel iw cfg context) (eval_region_in_context (S fuel) iw cfg context)
    inst env memory local state (Nat.le_succ_diag_r fuel)
    (fun e ts b en mem vs n Run => region_complete_more_fuel fuel (S fuel) iw cfg context e ts b en mem vs n (Nat.le_succ_diag_r fuel) Run)
    Estep); cbn [bind_execution].
  exact (hoist_region_forward _ _ _ _ _ tail cfg context base local state fuel out final
    Hscope Hctx Hlocal Hlocal_contract Hstate Esrc).
Qed.

Lemma hoist_in_void_for expected facts types lower upper step iv body body' following
  geometry localfacts
  (Hgeom : check_mapped_loop_geometry iw facts lower upper step geometry = true)
  (Hbind : admission_bind facts iv (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) = Some localfacts)
  (nested : hoist_region_rewrite YieldExit localfacts [] body body') :
  hoist_region_rewrite expected facts types
    (RegionDo (ForInstruction lower upper step iv [] [] [] [] body) following)
    (RegionDo (ForInstruction lower upper step iv [] [] [] [] body') following).
Proof.
  constructor.
  intros cfg context base env memory fuel out final Hscope Hctx Hmodels Hcontract Hinit Esrc.
  destruct fuel as [|fuel]; cbn [eval_region_in_context] in Esrc;
    rewrite Hctx in Esrc; cbn [bind_execution] in Esrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (ForInstruction lower upper step iv [] [] [] [] body) env memory)
    as [[after_env m_loop]|r| |r|r] eqn:Efor; cbn [bind_execution] in Esrc; try discriminate.
  destruct (checked_mapped_loop_geometry iw cfg (execution_access_context context) base facts env
    lower upper step geometry Hgeom Hmodels)
    as [lo [hi [Elo [Ehi [Estep [Hlo_wf [Hhi_wf [Hstep_wf [Hlo_ge [Hlo_lt [Hhi_le [Hstep_pos Hlast]]]]]]]]]]]].
  unfold eval_instruction_in_context in Efor; rewrite Hctx in Efor; cbn [bind_execution] in Efor.
  unfold lookup_scalar in Efor; rewrite Elo, Ehi, Estep in Efor; cbn [bind_execution lookup_bindings] in Efor.
  unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Efor.
  destruct (scalar_arguments_check iw [Index; Index; Index]
    [Bits Index lo; Bits Index hi; Bits Index (geometry_step geometry)] &&
    runtime_arguments_check iw [] []) eqn:Echk; [|discriminate].
  rewrite (signed_nonnegative_index iw lo ltac:(lia)),
          (signed_nonnegative_index iw hi ltac:(lia)),
          (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)) in Efor.
  destruct (0 <? geometry_step geometry) eqn:Hpos; [|discriminate].
  destruct (run_typed_for fuel iw (runtime_arguments_check iw []) _ lo hi (geometry_step geometry) [] memory)
    as [[loop_out m_loop']|r| |r|r] eqn:Erun; cbn [bind_execution] in Efor; try discriminate.
  destruct (bind_runtime_values env [] loop_out) as [after_env'|r| |r|r] eqn:Ebind_out;
    cbn [bind_execution] in Efor; try discriminate.
  inversion Efor; subst after_env' m_loop'; clear Efor.
  assert (Erun_c :
    run_typed_for (S fuel) iw (runtime_arguments_check iw [])
      (fun index carried current =>
        bind_execution (bind_runtime_values env [iv] (ScalarBinding (make_bits iw Index index) :: carried))
          (fun local => eval_region_in_context (S fuel) iw cfg context YieldExit [] body' local current))
      lo hi (geometry_step geometry) [] memory = Returned (loop_out, m_loop)).
  { eapply (run_typed_for_indexed_complete runtime_binding fuel (S fuel) iw (runtime_arguments_check iw [])
      _ _ (memory_initialized_extension base) (geometry_lower geometry) hi (geometry_step geometry)
      (Nat.le_succ_diag_r fuel) ltac:(lia)); [|lia|exact Hinit|exact Erun].
    intros i vs m ys m' Hige Hilt Hpm Eiter; cbn beta in Eiter |- *.
    destruct (bind_runtime_values env [iv] (ScalarBinding (make_bits iw Index i) :: vs))
      as [bound|r| |r|r] eqn:Eiter_bind; cbn [bind_execution] in Eiter; try discriminate.
    destruct vs as [|v vs_rest]; [|cbn [bind_runtime_values] in Eiter_bind;
      destruct (bind_fresh env iv _); cbn [bind_execution] in Eiter_bind; discriminate].
    assert (Hiv_wf : value_well_formed iw (Bits Index i)).
    { unfold value_well_formed; pose proof (index_half_modulus iw); lia. }
    assert (Hiv_models : admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
      (ScalarBinding (make_bits iw Index i))).
    { exists i; unfold make_bits; rewrite (normalize_bits_small iw Index i Hiv_wf); split; [reflexivity|split; [exact Hiv_wf|lia]]. }
    destruct (admission_bind_sound iw cfg (execution_access_context context) base facts env iv _ localfacts
      (ScalarBinding (make_bits iw Index i)) Hbind Hmodels Hiv_models) as [bound' [Ebind' Hbound']].
    cbn [bind_runtime_values] in Eiter_bind; rewrite Ebind' in Eiter_bind; cbn [bind_execution] in Eiter_bind.
    inversion Eiter_bind; subst bound'; clear Eiter_bind.
    pose proof (contract_environment_preserved iw parameters schema cfg env bound Hcontract
      (bind_fresh_preserves_existing env iv _ bound Ebind')) as Hbound_contract.
    split.
    - exact (hoist_region_forward _ _ _ _ _ nested cfg context base bound m fuel ys m'
        Hscope Hctx Hbound' Hbound_contract Hpm Eiter).
    - eapply memory_initialized_extension_trans; [exact Hpm|eapply eval_region_preserves_initialized_extension; exact Eiter]. }
  rewrite eval_region_do_S by exact Hctx.
  assert (Efor_c :
    eval_instruction_in_context iw cfg context (S fuel) (eval_region_in_context (S fuel) iw cfg context)
      (ForInstruction lower upper step iv [] [] [] [] body') env memory = Returned (after_env, m_loop)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution].
    unfold lookup_scalar; rewrite Elo, Ehi, Estep; cbn [bind_execution lookup_bindings].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
    rewrite Echk,
            (signed_nonnegative_index iw lo ltac:(lia)),
            (signed_nonnegative_index iw hi ltac:(lia)),
            (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),
            Hpos, Erun_c; cbn [bind_execution]; rewrite Ebind_out; reflexivity. }
  rewrite Efor_c; cbn [bind_execution].
  eapply region_complete_more_fuel; [apply Nat.le_succ_diag_r|exact Esrc].
Qed.

Lemma hoist_in_if_yes expected facts types cond res_ids br_types yes yes' no following
  (nested : hoist_region_rewrite YieldExit facts br_types yes yes') :
  hoist_region_rewrite expected facts types
    (RegionDo (IfInstruction cond res_ids br_types yes no) following)
    (RegionDo (IfInstruction cond res_ids br_types yes' no) following).
Proof.
  constructor.
  intros cfg context base env memory fuel out final Hscope Hctx Hmodels Hcontract Hinit Esrc.
  destruct fuel as [|fuel]; cbn [eval_region_in_context] in Esrc;
    rewrite Hctx in Esrc; cbn [bind_execution] in Esrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (IfInstruction cond res_ids br_types yes no) env memory)
    as [[after_env m_br]|r| |r|r] eqn:Eif; cbn [bind_execution] in Esrc; try discriminate.
  unfold eval_instruction_in_context in Eif; rewrite Hctx in Eif; cbn [bind_execution] in Eif.
  destruct (lookup_scalar env cond) as [v|r| |r|r] eqn:Econd; cbn [bind_execution] in Eif; try discriminate.
  unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Eif.
  destruct (scalar_arguments_check iw [Integer W1] [v]) eqn:Echk; [|discriminate].
  destruct v as [ty z|ty]; [|discriminate].
  unfold check_typed_region_result in Eif.
  rewrite eval_region_do_S by exact Hctx.
  assert (Eif_c :
    eval_instruction_in_context iw cfg context (S fuel) (eval_region_in_context (S fuel) iw cfg context)
      (IfInstruction cond res_ids br_types yes' no) env memory = Returned (after_env, m_br)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite Econd; cbn [bind_execution].
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if; rewrite Echk; unfold check_typed_region_result.
    destruct (z =? 0).
    - destruct (eval_region_in_context fuel iw cfg context YieldExit br_types no env memory)
        as [[vs m']|r| |r|r] eqn:Eno; cbn [bind_execution] in Eif; try discriminate.
      rewrite (region_complete_more_fuel fuel (S fuel) iw cfg context YieldExit br_types no env memory vs m'
        (Nat.le_succ_diag_r fuel) Eno); exact Eif.
    - destruct (eval_region_in_context fuel iw cfg context YieldExit br_types yes env memory)
        as [[vs m']|r| |r|r] eqn:Eyes; cbn [bind_execution] in Eif; try discriminate.
      rewrite (hoist_region_forward _ _ _ _ _ nested cfg context base env memory fuel vs m'
        Hscope Hctx Hmodels Hcontract Hinit Eyes); exact Eif. }
  rewrite Eif_c; cbn [bind_execution].
  eapply region_complete_more_fuel; [apply Nat.le_succ_diag_r|exact Esrc].
Qed.

Lemma hoist_in_if_no expected facts types cond res_ids br_types yes no no' following
  (nested : hoist_region_rewrite YieldExit facts br_types no no') :
  hoist_region_rewrite expected facts types
    (RegionDo (IfInstruction cond res_ids br_types yes no) following)
    (RegionDo (IfInstruction cond res_ids br_types yes no') following).
Proof.
  constructor.
  intros cfg context base env memory fuel out final Hscope Hctx Hmodels Hcontract Hinit Esrc.
  destruct fuel as [|fuel]; cbn [eval_region_in_context] in Esrc;
    rewrite Hctx in Esrc; cbn [bind_execution] in Esrc; try discriminate.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (IfInstruction cond res_ids br_types yes no) env memory)
    as [[after_env m_br]|r| |r|r] eqn:Eif; cbn [bind_execution] in Esrc; try discriminate.
  unfold eval_instruction_in_context in Eif; rewrite Hctx in Eif; cbn [bind_execution] in Eif.
  destruct (lookup_scalar env cond) as [v|r| |r|r] eqn:Econd; cbn [bind_execution] in Eif; try discriminate.
  unfold bind_instruction_results, eval_runtime_if, eval_typed_if in Eif.
  destruct (scalar_arguments_check iw [Integer W1] [v]) eqn:Echk; [|discriminate].
  destruct v as [ty z|ty]; [|discriminate].
  unfold check_typed_region_result in Eif.
  rewrite eval_region_do_S by exact Hctx.
  assert (Eif_c :
    eval_instruction_in_context iw cfg context (S fuel) (eval_region_in_context (S fuel) iw cfg context)
      (IfInstruction cond res_ids br_types yes no') env memory = Returned (after_env, m_br)).
  { unfold eval_instruction_in_context; rewrite Hctx; cbn [bind_execution]; rewrite Econd; cbn [bind_execution].
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if; rewrite Echk; unfold check_typed_region_result.
    destruct (z =? 0).
    - destruct (eval_region_in_context fuel iw cfg context YieldExit br_types no env memory)
        as [[vs m']|r| |r|r] eqn:Eno; cbn [bind_execution] in Eif; try discriminate.
      rewrite (hoist_region_forward _ _ _ _ _ nested cfg context base env memory fuel vs m'
        Hscope Hctx Hmodels Hcontract Hinit Eno); exact Eif.
    - destruct (eval_region_in_context fuel iw cfg context YieldExit br_types yes env memory)
        as [[vs m']|r| |r|r] eqn:Eyes; cbn [bind_execution] in Eif; try discriminate.
      rewrite (region_complete_more_fuel fuel (S fuel) iw cfg context YieldExit br_types yes env memory vs m'
        (Nat.le_succ_diag_r fuel) Eyes); exact Eif. }
  rewrite Eif_c; cbn [bind_execution].
  eapply region_complete_more_fuel; [apply Nat.le_succ_diag_r|exact Esrc].
Qed.

(** ** Region-tail path certifier. *)

Fixpoint certify_hoist_path
  (expected : region_exit) (facts : admission_facts) (types : list runtime_type)
  (path : list nat) (k : nat) (source candidate : structured_region) {struct source}
  : option (hoist_region_rewrite expected facts types source candidate).
Proof.
  destruct source as [kind ids|inst following]; [exact None|].
  destruct candidate as [ckind cids|cinst cnext]; [exact None|].
  destruct path as [|position rest]; [exact None|].
  destruct position as [|position].
  - destruct rest as [|position rest].
    + (* Target site: path = [0] *)
      destruct inst as [| | | | | | | | |lower upper step iv args initial results loop_types body| |];
        [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
      destruct cnext as [|cfor cfollowing]; [exact None|].
      destruct cfor as [| | | | | | | | |lower' upper' step' iv' args' initial' results' loop_types' body'| |];
        [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
      destruct (structured_instruction_eq_dec
        (ForInstruction lower upper step iv args initial results loop_types (RegionEnd YieldExit []))
        (ForInstruction lower' upper' step' iv' args' initial' results' loop_types' (RegionEnd YieldExit [])))
        as [Hhdr|]; [|exact None].
      injection Hhdr as <- <- <- <- <- <- <- <-.
      destruct (structured_region_eq_dec following cfollowing) as [<-|]; [|exact None].
      destruct (split_region_at k body) as [[[prefix hoisted_src] suffix]|] eqn:Esplit; [|exact None].
      destruct (structured_instruction_eq_dec hoisted_src cinst) as [<-|]; [|exact None].
      destruct (structured_region_eq_dec (fold_right RegionDo suffix prefix) body') as [<-|]; [|exact None].
      destruct (classify_hoistable hoisted_src) as [kind|] eqn:Hclass; [|exact None].
      destruct (certify_precise_contextual_instruction iw scope checker facts hoisted_src)
        as [checked_hoisted|]; [|exact None].
      set (res := hoistable_result kind).
      destruct (id_absent_listb res (iv :: args ++ results)) eqn:Hiv_args; [|exact None].
      destruct (forallb (id_absent_instructionb res) prefix) eqn:Hprefix_res; [|exact None].
      destruct (id_not_bound_regionb res suffix) eqn:Hsuffix_res; [|exact None].
      destruct (id_absent_regionb res following) eqn:Hfol_res; [|exact None].
      destruct kind as [res'|res' view idx].
      * apply Some.
        destruct (split_region_at_sound k body prefix hoisted_src suffix Esplit) as [-> _].
        exact (hoist_target_pure expected facts types lower upper step iv args initial results loop_types
          prefix hoisted_src suffix following res' Hclass checked_hoisted Hiv_args Hprefix_res Hfol_res).
      * destruct (hoist_nat_nodupb (map fst parameters)) eqn:Hnodup; [|exact None].
        destruct (find_iteration_view parameters view) as [[[read_pos read_width] read_extent]|] eqn:Hfind; [|exact None].
        destruct (region_stores_separated_from parameters schema read_pos body) eqn:Hsep; [|exact None].
        apply Some.
        destruct (split_region_at_sound k body prefix hoisted_src suffix Esplit) as [Hbody_eq _].
        subst body.
        destruct hoisted_src as [|r' v' indices'| | | | | | | | | |]; cbn [classify_hoistable] in Hclass; try discriminate.
        destruct indices' as [|i' [|extra tail']]; cbn [classify_hoistable] in Hclass; try discriminate.
        injection Hclass as <- <- <-.
        exact (hoist_target_load expected facts types lower upper step iv args initial results loop_types
          prefix r' v' i' suffix following read_pos read_width read_extent
          Hnodup Hfind Hsep checked_hoisted Hiv_args Hprefix_res Hfol_res).
    + (* Descend into enclosing void ForInstruction or IfInstruction *)
      destruct (structured_region_eq_dec following cnext) as [<-|]; [|exact None].
      destruct inst as [| | | | | | | |cond res_ids br_types yes no|lower upper step iv args initial results loop_types body| |];
        [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| | |exact None|exact None].
      * (* Enclosing IfInstruction *)
        destruct cinst as [| | | | | | | |cond' res_ids' br_types' yes' no'| | |];
          [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None|exact None].
        destruct (structured_instruction_eq_dec
          (IfInstruction cond res_ids br_types (RegionEnd YieldExit []) (RegionEnd YieldExit []))
          (IfInstruction cond' res_ids' br_types' (RegionEnd YieldExit []) (RegionEnd YieldExit [])))
          as [Hhdr|]; [|exact None].
        injection Hhdr as <- <- <-.
        destruct position as [|[|?]].
        -- destruct (structured_region_eq_dec no no') as [<-|]; [|exact None].
           destruct (certify_hoist_path YieldExit facts br_types rest k yes yes') as [nested|]; [|exact None].
           exact (Some (hoist_in_if_yes expected facts types cond res_ids br_types yes yes' no following nested)).
        -- destruct (structured_region_eq_dec yes yes') as [<-|]; [|exact None].
           destruct (certify_hoist_path YieldExit facts br_types rest k no no') as [nested|]; [|exact None].
           exact (Some (hoist_in_if_no expected facts types cond res_ids br_types yes no no' following nested)).
        -- exact None.
      * (* Enclosing void ForInstruction *)
        destruct args; [|exact None]; destruct initial; [|exact None];
        destruct results; [|exact None]; destruct loop_types; [|exact None].
        destruct cinst as [| | | | | | | | |lower' upper' step' iv' args' initial' results' loop_types' body'| |];
          [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
        destruct (structured_instruction_eq_dec
          (ForInstruction lower upper step iv [] [] [] [] (RegionEnd YieldExit []))
          (ForInstruction lower' upper' step' iv' args' initial' results' loop_types' (RegionEnd YieldExit [])))
          as [Hhdr|]; [|exact None].
        injection Hhdr as <- <- <- <- <- <- <- <-.
        destruct (derive_loop_geometry facts lower upper step) as [geometry|]; [|exact None].
        destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Hgeom; [|exact None].
        destruct (admission_bind facts iv (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)))
          as [localfacts|] eqn:Hbind; [|exact None].
        destruct (certify_hoist_path YieldExit localfacts [] (position :: rest) k body body')
          as [nested|]; [|exact None].
        exact (Some (hoist_in_void_for expected facts types lower upper step iv body body' following
          geometry localfacts Hgeom Hbind nested)).
  - (* Step past an unchanged admitted instruction *)
    destruct (structured_instruction_eq_dec inst cinst) as [<-|]; [|exact None].
    destruct (certify_precise_contextual_instruction iw scope checker facts inst) as [checked|]; [|exact None].
    destruct (certify_hoist_path expected (contextual_instruction_next _ _ _ _ checked) types
      (position :: rest) k following cnext) as [tail|]; [|exact None].
    exact (Some (hoist_step_prefix expected facts types inst following cnext checked tail)).
Defined.

End HoistPath.
