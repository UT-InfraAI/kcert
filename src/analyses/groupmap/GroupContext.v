(** * Global-memory runs across thread contexts for [loop.map_group_pipeline] (#1639, STATUS gap (ii)).
    The serial source runs in the serial launch context; the group-pipeline kernel runs every phase iteration
    in a thread context of its block. On a memory whose allocations are all global (the caller memory of a
    source invocation, [caller_memory_global_domains]), a structured region without GPU identity instructions
    returns the same values and the same final memory in every checked context, and the final memory is again
    all global. [GroupRedirect.gr_region_effect] therefore applies to the source run with the kernel's thread
    context as its single context. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.execution Require Import StructuredBodyCorrespondence.
Import ListNotations.

Fixpoint gp_identity_freeb (region:structured_region) : bool :=
  match region with
  | RegionEnd _ _ => true
  | RegionDo instruction following => gp_instruction_identity_freeb instruction && gp_identity_freeb following
  end
with gp_instruction_identity_freeb (instruction:structured_instruction) : bool :=
  match instruction with
  | GpuIdentityInstruction _ _ _ => false
  | IfInstruction _ _ _ yes no => gp_identity_freeb yes && gp_identity_freeb no
  | ForInstruction _ _ _ _ _ _ _ _ body => gp_identity_freeb body
  | _ => true
  end.

Definition global_context_runner (first_run second_run:region_runner) :=
  forall expected types body env memory values final,
    gp_identity_freeb body = true -> memory_global_domains memory ->
    first_run expected types body env memory = Returned (values, final) ->
    second_run expected types body env memory = Returned (values, final) /\ memory_global_domains final.

Theorem global_instruction_context : forall iw cfg first second fuel first_run second_run instruction env memory local final,
  check_execution_context iw first = Returned tt -> check_execution_context iw second = Returned tt ->
  gp_instruction_identity_freeb instruction = true -> global_context_runner first_run second_run ->
  memory_global_domains memory ->
  eval_instruction_in_context iw cfg first fuel first_run instruction env memory = Returned (local, final) ->
  eval_instruction_in_context iw cfg second fuel second_run instruction env memory = Returned (local, final) /\
  memory_global_domains final.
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
    rewrite <- (global_runtime_load_context iw cfg (execution_access_context first) (execution_access_context second)
      memory source args Global).
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; split; [reflexivity|exact Global].
  - destruct (lookup_runtime_view env view) as [source|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_binding env value) as [stored|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    rewrite <- (global_runtime_store_context iw cfg (execution_access_context first) (execution_access_context second)
      memory source args stored Global).
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [next|r| |r|r] eqn:S; cbn [bind_execution] in E |- *;
      try discriminate.
    injection E as <- <-; split; [reflexivity|exact (runtime_store_global_domains _ _ _ _ _ _ _ _ Global S)].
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
      memory_global_domains lo hi delta values memory out state) as [E2 G2].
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

Theorem global_region_context : forall fuel iw cfg first second expected types body env memory values final,
  check_execution_context iw first = Returned tt -> check_execution_context iw second = Returned tt ->
  gp_identity_freeb body = true -> memory_global_domains memory ->
  eval_region_in_context fuel iw cfg first expected types body env memory = Returned (values, final) ->
  eval_region_in_context fuel iw cfg second expected types body env memory = Returned (values, final) /\
  memory_global_domains final.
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
    destruct (global_instruction_context iw cfg first second fuel (eval_region_in_context fuel iw cfg first)
      (eval_region_in_context fuel iw cfg second) instruction env memory local mid C1 C2 FreeI
      (fun e t b en m v f Fb Gm Er => IH iw cfg first second e t b en m v f C1 C2 Fb Gm Er) Global Ei) as [E2 Gmid].
    rewrite E2; cbn [bind_execution].
    exact (IH iw cfg first second expected types following local mid values final C1 C2 FreeF Gmid E).
Qed.
