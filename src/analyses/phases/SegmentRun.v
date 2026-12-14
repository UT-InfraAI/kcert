(** * Compositional barrier-free runs of structured regions.
    A segment run executes a prefix of a region in any continuation, keeping the
    region's exit and result types. Primitive steps, conditionals and counted loops
    compose from the actual thread transitions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeTypes Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun.
Import ListNotations.
Open Scope Z_scope.

Section Segments.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.

Definition segment_run expected types region env memory steps rest local final_memory : Prop :=
  forall continuation,phase_run iw cfg context (ThreadRunning expected types region env continuation) memory steps
    (ThreadRunning expected types rest local continuation) final_memory.

Lemma segment_refl : forall expected types region env memory,
  segment_run expected types region env memory [] region env memory.
Proof. intros;intros continuation;constructor. Qed.
Lemma segment_trans : forall expected types region env memory steps middle middle_env middle_memory more rest local final_memory,
  segment_run expected types region env memory steps middle middle_env middle_memory ->
  segment_run expected types middle middle_env middle_memory more rest local final_memory ->
  segment_run expected types region env memory (steps++more) rest local final_memory.
Proof.
  intros expected types region env memory steps middle middle_env middle_memory more rest local final_memory First Second continuation.
  apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eauto.
Qed.

(** A primitive instruction is one actual thread step. *)
Lemma segment_primitive : forall expected types instruction rest env memory local next_memory observation,
  primitive_instruction instruction=true ->
  check_execution_context iw context=Returned tt ->
  eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory=Returned (local,next_memory) ->
  (forall continuation,thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction rest) env continuation) memory=
    Returned observation) ->
  segment_run expected types (RegionDo instruction rest) env memory [observation] rest local next_memory.
Proof.
  intros expected types instruction rest env memory local next_memory observation Primitive Context Eval Access continuation.
  econstructor;[|exact (Access continuation)|constructor].
  rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction rest env continuation memory 0 no_nested_runner
    Primitive Context),Eval;reflexivity.
Qed.

(** A conditional enters one branch, runs it to its yield and binds the results. *)
Lemma segment_if : forall expected types condition results branch_types yes no rest env memory z steps branch_env ids values final_memory local,
  check_execution_context iw context=Returned tt ->
  lookup_scalar env condition=Returned (Bits (Integer W1) z) ->
  scalar_arguments_check iw [Integer W1] [Bits (Integer W1) z]=true ->
  segment_run YieldExit branch_types (if z=?0 then no else yes) env memory steps (RegionEnd YieldExit ids) branch_env final_memory ->
  lookup_bindings branch_env ids=Returned values -> runtime_arguments_check iw branch_types values=true ->
  bind_runtime_values env results values=Returned local ->
  segment_run expected types (RegionDo (IfInstruction condition results branch_types yes no) rest) env memory
    (None::steps++[None]) rest local final_memory.
Proof.
  intros expected types condition results branch_types yes no rest env memory z steps branch_env ids values final_memory local
    Context Condition Check Branch Lookup Typed Bind continuation.
  econstructor.
  - unfold step_thread;rewrite Context;cbn [bind_execution];rewrite Condition;cbn [bind_execution].
    unfold begin_branch;rewrite Check;reflexivity.
  - reflexivity.
  - apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)).
    eexists _,_;split;[apply Branch|].
    econstructor;[|reflexivity|constructor].
    unfold step_thread;rewrite Context;cbn [bind_execution exit_eqb];rewrite Lookup;cbn [bind_execution];rewrite Typed.
    unfold resume_continuation,resume_parent;cbn [resume_environment resume_results resume_exit resume_types resume_region];
      rewrite Bind;reflexivity.
Qed.

(** Counted loop iterations from one induction value to the exit. *)
Inductive loop_iterations (parent:region_resume) (induction:nat) (arguments:list nat) (types:list runtime_type)
    (body:structured_region) (upper step:Z)
    : Z -> list runtime_binding -> byte_memory -> list (option byte_access_event) -> list runtime_binding -> byte_memory -> Prop :=
| LoopExit : forall iv values memory,upper<=iv -> runtime_arguments_check iw types values=true ->
    loop_iterations parent induction arguments types body upper step iv values memory [] values memory
| LoopIteration : forall iv values memory local steps body_env ids yielded middle rest final final_memory,
    iv<upper -> runtime_arguments_check iw types values=true -> signed_index_rangeb iw (iv+step)=true ->
    bind_runtime_values (resume_environment parent) (induction::arguments) (ScalarBinding (make_bits iw Index iv)::values)=Returned local ->
    segment_run YieldExit types body local memory steps (RegionEnd YieldExit ids) body_env middle ->
    lookup_bindings body_env ids=Returned yielded -> runtime_arguments_check iw types yielded=true ->
    loop_iterations parent induction arguments types body upper step (iv+step) yielded middle rest final final_memory ->
    loop_iterations parent induction arguments types body upper step iv values memory (steps++None::rest) final final_memory.

Lemma loop_iterations_run : forall parent induction arguments types body upper step iv values memory steps final final_memory local,
  check_execution_context iw context=Returned tt ->
  loop_iterations parent induction arguments types body upper step iv values memory steps final final_memory ->
  bind_runtime_values (resume_environment parent) (resume_results parent) final=Returned local ->
  forall continuation,phase_run iw cfg context
    (match enter_loop iw parent induction arguments types body iv upper step values continuation with
     | Returned control=>control | _=>ThreadFinished end) memory steps
    (ThreadRunning (resume_exit parent) (resume_types parent) (resume_region parent) local continuation) final_memory /\
    exists control,enter_loop iw parent induction arguments types body iv upper step values continuation=Returned control.
Proof.
  intros parent induction arguments types body upper step iv values memory steps final final_memory local Context Loop;
    induction Loop as [iv values memory Above Typed|iv values memory iteration body_steps body_env ids yielded middle rest final final_memory
      Below Typed Range Entry_bind Body Lookup Yield_typed Later IH];intros Bind continuation.
  - unfold enter_loop;rewrite Typed,(proj2 (Z.ltb_ge _ _) Above);unfold resume_parent;rewrite Bind;cbn [bind_execution].
    split;[constructor|eauto].
  - destruct (IH Bind continuation) as [Rest [control Enter]].
    assert (Entry:enter_loop iw parent induction arguments types body iv upper step values continuation=
      Returned (ThreadRunning YieldExit types body iteration (ResumeLoop {|loop_parent:=parent;loop_induction:=induction;
        loop_arguments:=arguments;loop_types:=types;loop_region:=body;loop_next_index:=iv+step;loop_upper:=upper;loop_step:=step|}
        continuation))).
    { unfold enter_loop;rewrite Typed,(proj2 (Z.ltb_lt _ _) Below),Range,Entry_bind;reflexivity. }
    rewrite Entry;split;[|eauto].
    apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split;[apply Body|].
    econstructor;[|reflexivity|rewrite Enter in Rest;exact Rest].
    unfold step_thread;rewrite Context;cbn [bind_execution exit_eqb];rewrite Lookup;cbn [bind_execution];rewrite Yield_typed.
    cbn [resume_continuation loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index loop_upper loop_step].
    rewrite Enter;reflexivity.
Qed.

(** A counted loop starts, runs its iterations and binds its results. *)
Lemma segment_for : forall expected types lower upper step induction arguments initial results loop_types body rest env memory
    lo hi delta values steps final final_memory local,
  check_execution_context iw context=Returned tt ->
  lookup_scalar env lower=Returned (Bits Index lo) -> lookup_scalar env upper=Returned (Bits Index hi) ->
  lookup_scalar env step=Returned (Bits Index delta) -> lookup_bindings env initial=Returned values ->
  Nat.eqb (length arguments) (length loop_types) && Nat.eqb (length results) (length loop_types)=true ->
  scalar_arguments_check iw [Index;Index;Index] [Bits Index lo;Bits Index hi;Bits Index delta]=true ->
  runtime_arguments_check iw loop_types values=true -> 0<signed_bits iw Index delta ->
  loop_iterations {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=rest;resume_environment:=env|}
    induction arguments loop_types body (signed_bits iw Index hi) (signed_bits iw Index delta) (signed_bits iw Index lo)
    values memory steps final final_memory ->
  bind_runtime_values env results final=Returned local ->
  segment_run expected types (RegionDo (ForInstruction lower upper step induction arguments initial results loop_types body) rest)
    env memory (None::steps) rest local final_memory.
Proof.
  intros expected types lower upper step induction arguments initial results loop_types body rest env memory
    lo hi delta values steps final final_memory local Context Lower Upper Step Initial Lengths Checks Typed Positive Loop Bind continuation.
  destruct (loop_iterations_run _ _ _ _ _ _ _ _ _ _ _ _ _ local Context Loop Bind continuation) as [Run [control Enter]].
  rewrite Enter in Run;econstructor;[|reflexivity|exact Run].
  unfold step_thread;rewrite Context;cbn [bind_execution];rewrite Lower,Upper,Step,Initial;cbn [bind_execution].
  unfold begin_loop;cbn [resume_results];rewrite Lengths,Checks,Typed;cbn [andb].
  rewrite (proj2 (Z.ltb_lt _ _) Positive),Enter;reflexivity.
Qed.
End Segments.
