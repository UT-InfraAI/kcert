(** * Runs across thread contexts with the same visibility (#1639, STATUS step 3b).
    Generalizes [GroupContext.global_region_context]: when every allocation of the memory is equally visible from
    two access contexts (all global allocations, and the workgroup allocations of a block seen from two threads of
    that block), a structured region without GPU identity instructions returns the same values and final memory in
    both thread contexts, and the final memory keeps the property. The canonical schedule runs each phase
    iteration in its owner's context; this moves it into the single context of [SerialGroup.serial_group]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality LaunchContext.
From Kcert.Analyses.execution Require Import StructuredBodyCorrespondence.
From Kcert.Analyses.groupmap Require Import GroupContext.
Import ListNotations.

Definition memory_visible_same (first second:access_context) (memory:byte_memory) :=
  forall id allocation, memory id = Some allocation ->
    domain_visibleb first (allocation_domain allocation) = domain_visibleb second (allocation_domain allocation).

Lemma visible_byte_access : forall cfg first second mode allocation offset width,
  domain_visibleb first (allocation_domain allocation) = domain_visibleb second (allocation_domain allocation) ->
  byte_access_check cfg first mode allocation offset width = byte_access_check cfg second mode allocation offset width.
Proof. intros cfg first second mode allocation offset width E; unfold byte_access_check; rewrite E; reflexivity. Qed.

Lemma visible_byte_load : forall iw cfg first second memory id offset width,
  memory_visible_same first second memory ->
  eval_byte_load iw cfg first memory id offset width = eval_byte_load iw cfg second memory id offset width.
Proof.
  intros iw cfg first second memory id offset width V; unfold eval_byte_load.
  destruct (memory id) as [allocation|] eqn:E; [|reflexivity].
  rewrite (visible_byte_access cfg first second ReadAccess allocation offset width (V _ _ E)); reflexivity.
Qed.

Lemma visible_byte_store : forall iw cfg first second memory id offset width value,
  memory_visible_same first second memory ->
  eval_byte_store iw cfg first memory id offset width value = eval_byte_store iw cfg second memory id offset width value.
Proof.
  intros iw cfg first second memory id offset width value V; unfold eval_byte_store; destruct value; [|reflexivity].
  destruct (memory id) as [allocation|] eqn:E; [|reflexivity].
  rewrite (visible_byte_access cfg first second WriteAccess allocation offset width (V _ _ E)); reflexivity.
Qed.

Theorem visible_runtime_load_context : forall iw cfg first second memory source args,
  memory_visible_same first second memory ->
  eval_runtime_memref_load iw cfg first memory source args = eval_runtime_memref_load iw cfg second memory source args.
Proof.
  intros iw cfg first second memory source args V; rewrite !runtime_load_erasure_equation.
  destruct (runtime_view_check source); [|reflexivity].
  destruct (runtime_view_layout source) as [view|]; [|reflexivity].
  unfold eval_memref_load.
  destruct (admit_descriptor iw cfg memory view) as [[]|r| |r|r]; cbn [bind_execution]; try reflexivity.
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r]; cbn [bind_execution]; try reflexivity.
  rewrite (visible_byte_load iw cfg first second memory _ offset _ V); reflexivity.
Qed.

Theorem visible_runtime_store_context : forall iw cfg first second memory source args value,
  memory_visible_same first second memory ->
  eval_runtime_memref_store iw cfg first memory source args value = eval_runtime_memref_store iw cfg second memory source args value.
Proof.
  intros iw cfg first second memory source args value V; rewrite !runtime_store_erasure_equation.
  destruct (runtime_view_check source); [|reflexivity].
  destruct (runtime_view_layout source) as [view|]; [|reflexivity].
  destruct (runtime_store_value source value) as [container|r| |r|r]; cbn [bind_execution]; try reflexivity.
  unfold eval_memref_store.
  destruct (admit_descriptor iw cfg memory view) as [[]|r| |r|r]; cbn [bind_execution]; try reflexivity.
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r]; cbn [bind_execution]; try reflexivity.
  rewrite (visible_byte_store iw cfg first second memory _ offset _ _ V); reflexivity.
Qed.

Theorem runtime_store_visible_same : forall iw cfg ctx first second memory source args value final,
  memory_visible_same first second memory -> eval_runtime_memref_store iw cfg ctx memory source args value = Returned final ->
  memory_visible_same first second final.
Proof.
  intros iw cfg ctx first second memory source args value final V E; rewrite runtime_store_erasure_equation in E.
  destruct (runtime_view_check source); [|discriminate].
  destruct (runtime_view_layout source) as [view|]; [|discriminate].
  destruct (runtime_store_value source value) as [container|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  pose proof (memref_store_initialized_extension _ _ _ _ _ _ _ _ E) as Hextension.
  intros id allocation Efinal; specialize (Hextension id); rewrite Efinal in Hextension.
  destruct (memory id) as [before|] eqn:Ebefore; [|contradiction].
  destruct Hextension as [Hheader _].
  assert (Hd : allocation_domain before = allocation_domain allocation) by (unfold allocation_header in Hheader; congruence).
  rewrite <- Hd; exact (V _ _ Ebefore).
Qed.

Definition visible_context_runner (P:byte_memory -> Prop) (first_run second_run:region_runner) :=
  forall expected types body env memory values final,
    gp_identity_freeb body = true -> P memory ->
    first_run expected types body env memory = Returned (values, final) ->
    second_run expected types body env memory = Returned (values, final) /\ P final.

Theorem visible_instruction_context : forall iw cfg first second fuel first_run second_run instruction env memory local final,
  check_execution_context iw first = Returned tt -> check_execution_context iw second = Returned tt ->
  gp_instruction_identity_freeb instruction = true -> visible_context_runner (memory_visible_same (execution_access_context first) (execution_access_context second)) first_run second_run ->
  memory_visible_same (execution_access_context first) (execution_access_context second) memory ->
  eval_instruction_in_context iw cfg first fuel first_run instruction env memory = Returned (local, final) ->
  eval_instruction_in_context iw cfg second fuel second_run instruction env memory = Returned (local, final) /\
  memory_visible_same (execution_access_context first) (execution_access_context second) final.
Proof.
  intros iw cfg first second fuel first_run second_run instruction env memory local final
    C1 C2 Free Runner Global E.
  unfold eval_instruction_in_context in E |- *; rewrite C1 in E; rewrite C2; cbn [bind_execution] in E |- *.
  destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
    cbn [gp_instruction_identity_freeb] in Free; try discriminate.
  - destruct (lookup_scalars env operands); cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_scalar iw operation _); cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact Global].
  - destruct (lookup_runtime_view env view) as [source|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    rewrite <- (visible_runtime_load_context iw cfg (execution_access_context first) (execution_access_context second)
      memory source args Global).
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact Global].
  - destruct (lookup_runtime_view env view) as [source|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_binding env value) as [stored|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    rewrite <- (visible_runtime_store_context iw cfg (execution_access_context first) (execution_access_context second)
      memory source args stored Global).
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [next|r| |r|r] eqn:S; cbn [bind_execution] in E |- *;
      try discriminate.
    injection E as <- <-; split; [reflexivity|exact (runtime_store_visible_same _ _ _ _ _ _ _ _ _ _ Global S)].
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env dimension); cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact Global].
  - unfold bind_binding_result in E |- *.
    destruct (eval_runtime_view_cast _ _ _ _); cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact Global].
  - unfold bind_binding_result in E |- *.
    destruct (eval_runtime_view_subview _ _ _ _ _ _ _); cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact Global].
  - (* if *)
    apply andb_true_iff in Free as [FreeYes FreeNo].
    destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E |- *.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (Z.eqb bits 0); unfold check_typed_region_result in E |- *.
    + destruct (first_run YieldExit types no env memory) as [[values state]|r| |r|r] eqn:Eb;
        cbn [bind_execution] in E; try discriminate.
      destruct (Runner _ _ _ _ _ _ _ FreeNo Global Eb) as [E2 G2]; rewrite E2; cbn [bind_execution].
      destruct (runtime_arguments_check iw types values); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values env results values); cbn [bind_execution] in E |- *; try discriminate.
      injection E as <- <-; split; [reflexivity|exact G2].
    + destruct (first_run YieldExit types yes env memory) as [[values state]|r| |r|r] eqn:Eb;
        cbn [bind_execution] in E; try discriminate.
      destruct (Runner _ _ _ _ _ _ _ FreeYes Global Eb) as [E2 G2]; rewrite E2; cbn [bind_execution].
      destruct (runtime_arguments_check iw types values); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values env results values); cbn [bind_execution] in E |- *; try discriminate.
      injection E as <- <-; split; [reflexivity|exact G2].
  - (* for *)
    destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_bindings env initial) as [values|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results in E |- *.
    destruct (eval_runtime_for fuel iw types _ lo hi delta values memory) as [[out state]|r| |r|r] eqn:Ef;
      cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_for_transport fuel iw types
      (fun index carried current => bind_execution
        (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index index) :: carried))
        (fun mapped => first_run YieldExit types body mapped current))
      (fun index carried current => bind_execution
        (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index index) :: carried))
        (fun mapped => second_run YieldExit types body mapped current))
      (memory_visible_same (execution_access_context first) (execution_access_context second)) lo hi delta values memory out state) as [E2 G2].
    { intros index carried current next fin Gc Eb; cbn beta in Eb |- *.
      destruct (bind_runtime_values env (induction :: arguments) _) as [bodyenv|r| |r|r];
        cbn [bind_execution] in Eb |- *; try discriminate.
      exact (Runner _ _ _ _ _ _ _ Free Gc Eb). }
    { exact Global. }
    { exact Ef. }
    rewrite E2; cbn [bind_execution].
    destruct (bind_runtime_values env results out); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact G2].
  - destruct (lookup_bindings env operands); cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_floating_in _ iw operation _); cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact Global].
Qed.

Theorem visible_region_context : forall fuel iw cfg first second expected types body env memory values final,
  check_execution_context iw first = Returned tt -> check_execution_context iw second = Returned tt ->
  gp_identity_freeb body = true -> memory_visible_same (execution_access_context first) (execution_access_context second) memory ->
  eval_region_in_context fuel iw cfg first expected types body env memory = Returned (values, final) ->
  eval_region_in_context fuel iw cfg second expected types body env memory = Returned (values, final) /\
  memory_visible_same (execution_access_context first) (execution_access_context second) final.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg first second expected types body env memory values final C1 C2 Free Global E;
    cbn [eval_region_in_context] in E |- *; rewrite C1 in E; rewrite C2; cbn [bind_execution] in E |- *; [discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E |- *.
    destruct (lookup_bindings env ids); cbn [bind_execution] in E |- *; try discriminate.
    destruct (runtime_arguments_check iw types _); [|discriminate].
    injection E as <- <-; split; [reflexivity|exact Global].
  - cbn [gp_identity_freeb] in Free; apply andb_true_iff in Free as [FreeI FreeF].
    destruct (eval_instruction_in_context iw cfg first fuel (eval_region_in_context fuel iw cfg first) instruction env memory)
      as [[local mid]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    destruct (visible_instruction_context iw cfg first second fuel (eval_region_in_context fuel iw cfg first)
      (eval_region_in_context fuel iw cfg second) instruction env memory local mid C1 C2 FreeI
      (fun e t b en m v f Fb Gm Er => IH iw cfg first second e t b en m v f C1 C2 Fb Gm Er) Global Ei) as [E2 Gmid].
    rewrite E2; cbn [bind_execution].
    exact (IH iw cfg first second expected types following local mid values final C1 C2 FreeF Gmid E).
Qed.

(** Two threads of one block see every global and workgroup allocation alike. *)
Lemma same_block_visible : forall first second memory,
  context_block first = context_block second ->
  (forall id allocation, memory id = Some allocation ->
     match allocation_domain allocation with PrivateDomain _ _ => False | _ => True end) ->
  memory_visible_same first second memory.
Proof.
  intros first second memory Same NoPrivate id allocation E; specialize (NoPrivate id allocation E).
  destruct (allocation_domain allocation) as [|b|b t]; cbn; [reflexivity|rewrite Same; reflexivity|contradiction].
Qed.
