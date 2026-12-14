(** * Resumable structured thread execution
    A transition executes one primitive or one structured control action.
    Shared byte memory is a reference interleaving state, not a hardware visibility model. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome Structured StructuredIR RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Record region_resume := {
  resume_exit : region_exit;
  resume_types : list runtime_type;
  resume_results : list nat;
  resume_region : structured_region;
  resume_environment : runtime_environment;
}.

Record loop_resume := {
  loop_parent : region_resume;
  loop_induction : nat;
  loop_arguments : list nat;
  loop_types : list runtime_type;
  loop_region : structured_region;
  loop_next_index : Z;
  loop_upper : Z;
  loop_step : Z;
}.

Inductive thread_continuation :=
  | FinishThread
  | ResumeBranch (parent : region_resume) (rest : thread_continuation)
  | ResumeLoop (loop : loop_resume) (rest : thread_continuation).

Inductive thread_control :=
  | ThreadRunning (expected : region_exit) (types : list runtime_type)
      (region : structured_region) (env : runtime_environment) (continuation : thread_continuation)
  | ThreadFinished.

Definition initial_thread_control (body : structured_region) (env : runtime_environment) :=
  ThreadRunning ReturnExit [] body env FinishThread.

Definition resume_parent (p : region_resume) (k : thread_continuation) (values : list runtime_binding)
    : execution_outcome thread_control :=
  bind_execution (bind_runtime_values (resume_environment p) (resume_results p) values) (fun env =>
    Returned (ThreadRunning (resume_exit p) (resume_types p) (resume_region p) env k)).

Definition enter_loop (iw : index_width) (p : region_resume) (induction : nat)
    (arguments : list nat) (types : list runtime_type) (body : structured_region)
    (iv upper step : Z) (values : list runtime_binding) (k : thread_continuation)
    : execution_outcome thread_control :=
  if runtime_arguments_check iw types values then
    if iv <? upper then
      if signed_index_rangeb iw (iv + step) then
        bind_execution (bind_runtime_values (resume_environment p) (induction :: arguments)
          (ScalarBinding (make_bits iw Index iv) :: values)) (fun env =>
            Returned (ThreadRunning YieldExit types body env
              (ResumeLoop {| loop_parent := p; loop_induction := induction; loop_arguments := arguments;
                loop_types := types; loop_region := body; loop_next_index := iv + step;
                loop_upper := upper; loop_step := step |} k)))
      else Undefined "loop induction update overflow"
    else resume_parent p k values
  else Unsupported "loop carried types or values".

Definition resume_continuation (iw : index_width) (k : thread_continuation) (values : list runtime_binding)
    : execution_outcome thread_control :=
  match k with
  | FinishThread => match values with [] => Returned ThreadFinished | _ => Unsupported "physical thread return values" end
  | ResumeBranch p rest => resume_parent p rest values
  | ResumeLoop l rest => enter_loop iw (loop_parent l) (loop_induction l) (loop_arguments l)
      (loop_types l) (loop_region l) (loop_next_index l) (loop_upper l) (loop_step l) values rest
  end.

Definition begin_loop (iw : index_width) (p : region_resume) (induction : nat)
    (arguments : list nat) (types : list runtime_type) (body : structured_region)
    (lower upper step : scalar_value) (values : list runtime_binding) (k : thread_continuation)
    : execution_outcome thread_control :=
  if Nat.eqb (length arguments) (length types) && Nat.eqb (length (resume_results p)) (length types) then
    if scalar_arguments_check iw [Index; Index; Index] [lower; upper; step] &&
       runtime_arguments_check iw types values then
      match lower, upper, step with
      | Bits _ lo, Bits _ hi, Bits _ delta =>
          let s := signed_bits iw Index delta in
          if 0 <? s then enter_loop iw p induction arguments types body
            (signed_bits iw Index lo) (signed_bits iw Index hi) s values k
          else Undefined "nonpositive loop step"
      | _, _, _ => Undefined "poison loop control"
      end
    else Unsupported "loop input types or values"
  else Unsupported "loop region or result arity".

Definition begin_branch (iw : index_width) (p : region_resume) (types : list runtime_type)
    (yes no : structured_region) (condition : scalar_value) (env : runtime_environment)
    (k : thread_continuation) : execution_outcome thread_control :=
  if scalar_arguments_check iw [Integer W1] [condition] then
    match condition with
    | Bits _ z => Returned (ThreadRunning YieldExit types (if z =? 0 then no else yes) env (ResumeBranch p k))
    | Poison _ => Undefined "poison branch condition"
    end
  else Unsupported "branch condition type or value".

Definition no_nested_runner : region_runner := fun _ _ _ _ _ => Unsupported "nested evaluator in primitive step".
Definition primitive_instruction (i : structured_instruction) : bool :=
  match i with IfInstruction _ _ _ _ _ | ForInstruction _ _ _ _ _ _ _ _ _ => false | _ => true end.

Definition step_thread (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context)
    (control : thread_control) (memory : byte_memory) : execution_outcome (thread_control * byte_memory) :=
  bind_execution (check_execution_context iw context) (fun _ =>
    match control with
    | ThreadFinished => Unsupported "scheduled finished thread"
    | ThreadRunning expected types region env k =>
        match region with
        | RegionEnd kind ids =>
            if exit_eqb kind expected then
              bind_execution (lookup_bindings env ids) (fun values =>
                if runtime_arguments_check iw types values then
                  bind_execution (resume_continuation iw k values) (fun next => Returned (next, memory))
                else Unsupported "region result types or values")
            else Unsupported "wrong region terminator"
        | RegionDo i next =>
            match i with
            | IfInstruction condition results branch_types yes no =>
                bind_execution (lookup_scalar env condition) (fun v =>
                  bind_execution (begin_branch iw
                    {| resume_exit := expected; resume_types := types; resume_results := results;
                       resume_region := next; resume_environment := env |} branch_types yes no v env k)
                    (fun active => Returned (active, memory)))
            | ForInstruction lower upper delta induction args initial results carried_types body =>
                bind_execution (lookup_scalar env lower) (fun lo =>
                  bind_execution (lookup_scalar env upper) (fun hi =>
                    bind_execution (lookup_scalar env delta) (fun s =>
                      bind_execution (lookup_bindings env initial) (fun values =>
                        bind_execution (begin_loop iw
                          {| resume_exit := expected; resume_types := types; resume_results := results;
                             resume_region := next; resume_environment := env |}
                          induction args carried_types body lo hi s values k)
                          (fun active => Returned (active, memory))))))
            | _ => bind_execution (eval_instruction_in_context iw cfg context 0 no_nested_runner i env memory)
                (fun '(local, m) => Returned (ThreadRunning expected types next local k, m))
            end
        end
    end).

Lemma enter_loop_zero_iterations : forall iw p induction args types body iv upper step values k,
  runtime_arguments_check iw types values = true -> upper <= iv ->
  enter_loop iw p induction args types body iv upper step values k = resume_parent p k values.
Proof. intros. unfold enter_loop. rewrite H, (proj2 (Z.ltb_ge _ _) H0). reflexivity. Qed.

Theorem enter_loop_active_update_checked : forall iw p induction args types body iv upper step values k out,
  iv < upper -> enter_loop iw p induction args types body iv upper step values k = Returned out ->
  runtime_arguments_check iw types values = true /\ signed_index_range iw (iv + step).
Proof.
  intros. unfold enter_loop in H0. destruct (runtime_arguments_check iw types values) eqn:E; [|discriminate].
  rewrite (proj2 (Z.ltb_lt _ _) H) in H0.
  destruct (signed_index_rangeb iw (iv + step)) eqn:Er; [|discriminate].
  split; [reflexivity|apply signed_index_rangeb_spec; exact Er].
Qed.

Theorem resume_parent_scope : forall p k values env other,
  resume_parent p k values = Returned (ThreadRunning (resume_exit p) (resume_types p) (resume_region p) env k) ->
  ~ In other (resume_results p) -> env other = resume_environment p other.
Proof.
  intros. unfold resume_parent in H.
  destruct (bind_runtime_values (resume_environment p) (resume_results p) values) as [local|r| |r|r] eqn:E;
    cbn in H; try discriminate. inversion H; subst. eapply bind_runtime_values_frame; eassumption.
Qed.

Lemma resume_continuation_void_return : forall iw values,
  resume_continuation iw FinishThread values = Returned ThreadFinished -> values = [].
Proof. intros iw [|v vs]; cbn; intros; [reflexivity|discriminate]. Qed.

Theorem step_thread_primitive_correspondence : forall iw cfg context expected types i next env k memory loop_fuel run,
  primitive_instruction i = true -> check_execution_context iw context = Returned tt ->
  step_thread iw cfg context (ThreadRunning expected types (RegionDo i next) env k) memory =
  bind_execution (eval_instruction_in_context iw cfg context loop_fuel run i env memory)
    (fun '(local, m) => Returned (ThreadRunning expected types next local k, m)).
Proof. intros. unfold step_thread. rewrite H0. cbn. destruct i; try reflexivity; discriminate. Qed.

Theorem step_thread_control_keeps_memory : forall iw cfg context expected types region env k memory control m',
  (match region with RegionEnd _ _ => True | RegionDo i _ => primitive_instruction i = false end) ->
  step_thread iw cfg context (ThreadRunning expected types region env k) memory = Returned (control, m') -> m' = memory.
Proof.
  intros iw cfg context expected types region env k memory control m' Hp H.
  unfold step_thread in H. destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct region as [kind ids|i next].
  - destruct (exit_eqb kind expected); [|discriminate].
    destruct (lookup_bindings env ids); cbn in H; try discriminate.
    destruct (runtime_arguments_check iw types value); [|discriminate].
    destruct (resume_continuation iw k value); cbn in H; try discriminate. inversion H. reflexivity.
  - destruct i; cbn in Hp; try discriminate.
    + destruct (lookup_scalar env condition); cbn in H; try discriminate.
      destruct (begin_branch _ _ _ _ _ _ _ _); cbn in H; try discriminate. inversion H. reflexivity.
    + destruct (lookup_scalar env lower); cbn in H; try discriminate.
      destruct (lookup_scalar env upper); cbn in H; try discriminate.
      destruct (lookup_scalar env step); cbn in H; try discriminate.
      destruct (lookup_bindings env initial); cbn in H; try discriminate.
      destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _); cbn in H; try discriminate. inversion H. reflexivity.
Qed.
