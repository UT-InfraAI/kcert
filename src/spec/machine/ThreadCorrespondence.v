(** * Successful hierarchical regions simulate actual thread transitions *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Spec.target Require Import Launch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Inductive thread_execution iw cfg context : thread_control -> byte_memory -> thread_control -> byte_memory -> Prop :=
  | thread_execution_refl : forall control memory, thread_execution iw cfg context control memory control memory
  | thread_execution_step : forall control memory middle next_memory final final_memory,
      step_thread iw cfg context control memory=Returned (middle,next_memory) ->
      thread_execution iw cfg context middle next_memory final final_memory ->
      thread_execution iw cfg context control memory final final_memory.
Theorem thread_execution_trans : forall iw cfg context control memory middle next_memory final final_memory,
  thread_execution iw cfg context control memory middle next_memory ->
  thread_execution iw cfg context middle next_memory final final_memory ->
  thread_execution iw cfg context control memory final final_memory.
Proof. intros iw cfg context control memory middle next_memory final final_memory H. induction H;intros Hr;[exact Hr|econstructor;eauto]. Qed.
Theorem thread_execution_once : forall iw cfg context control memory next next_memory,
  step_thread iw cfg context control memory=Returned (next,next_memory) ->
  thread_execution iw cfg context control memory next next_memory.
Proof. intros. econstructor;[exact H|constructor]. Qed.
Fixpoint run_thread_steps (steps : nat) iw cfg context control memory : execution_outcome (thread_control*byte_memory) :=
  match steps with O=>Returned (control,memory) | S rest=>bind_execution (step_thread iw cfg context control memory)
    (fun '(next,next_memory)=>run_thread_steps rest iw cfg context next next_memory) end.
Theorem thread_execution_finite_steps : forall iw cfg context control memory final final_memory,
  thread_execution iw cfg context control memory final final_memory ->
  exists steps, run_thread_steps steps iw cfg context control memory=Returned (final,final_memory).
Proof.
  intros iw cfg context control memory final final_memory H. induction H.
  - exists 0%nat. reflexivity.
  - destruct IHthread_execution as [steps E]. exists (S steps). cbn. rewrite H. cbn. exact E.
Qed.
Theorem run_thread_steps_execution : forall steps iw cfg context control memory final final_memory,
  run_thread_steps steps iw cfg context control memory=Returned (final,final_memory) ->
  thread_execution iw cfg context control memory final final_memory.
Proof.
  induction steps;intros;cbn in H.
  - inversion H;constructor.
  - destruct (step_thread iw cfg context control memory) as [[middle next_memory]|r| |r|r] eqn:E;cbn in H;try discriminate.
    econstructor;[exact E|eapply IHsteps;exact H].
Qed.
Definition loop_region_body iw p induction arguments types body (run : region_runner) : runtime_loop_body :=
  fun iv values memory=>bind_execution
    (bind_runtime_values (resume_environment p) (induction::arguments) (ScalarBinding (make_bits iw Index iv)::values))
    (fun local=>run YieldExit types body local memory).
Theorem run_for_thread_execution : forall iw cfg context p induction arguments types body run,
  (forall iv values memory local out next_memory continuation next,
    bind_runtime_values (resume_environment p) (induction::arguments) (ScalarBinding (make_bits iw Index iv)::values)=Returned local ->
    run YieldExit types body local memory=Returned (out,next_memory) ->
    resume_continuation iw continuation out=Returned next ->
    thread_execution iw cfg context (ThreadRunning YieldExit types body local continuation) memory next next_memory) ->
  forall fuel iv upper step values memory continuation out final_memory final,
    runtime_arguments_check iw types values=true ->
    run_runtime_for fuel iw types (loop_region_body iw p induction arguments types body run) iv upper step values memory=Returned (out,final_memory) ->
    resume_parent p continuation out=Returned final ->
    exists start, enter_loop iw p induction arguments types body iv upper step values continuation=Returned start /\
      thread_execution iw cfg context start memory final final_memory.
Proof.
  intros iw cfg context p induction arguments types body run Hb.
  induction fuel as [|fuel IH];intros iv upper step values memory continuation out final_memory final Hv Hr Hfinal.
  - cbn [run_runtime_for run_typed_for] in Hr. destruct (iv <? upper) eqn:Ei;[discriminate|].
    inversion Hr;subst. exists final. split;[unfold enter_loop;rewrite Hv,Ei;exact Hfinal|constructor].
  - cbn [run_runtime_for run_typed_for] in Hr. destruct (iv <? upper) eqn:Ei.
    + destruct (signed_index_rangeb iw (iv+step)) eqn:Eu;[|discriminate].
      unfold loop_region_body in Hr.
      destruct (bind_runtime_values (resume_environment p) (induction::arguments) (ScalarBinding (make_bits iw Index iv)::values)) as [local|r| |r|r] eqn:Eb;cbn in Hr;try discriminate.
      destruct (run YieldExit types body local memory) as [[ys next_memory]|r| |r|r] eqn:Er;cbn in Hr;try discriminate.
      destruct (runtime_arguments_check iw types ys) eqn:Et;cbn in Hr;try discriminate.
      destruct (IH (iv+step) upper step ys next_memory continuation out final_memory final Et Hr Hfinal) as [middle [Em Htail]].
      set (saved := {| loop_parent:=p;loop_induction:=induction;loop_arguments:=arguments;loop_types:=types;
        loop_region:=body;loop_next_index:=iv+step;loop_upper:=upper;loop_step:=step |}).
      exists (ThreadRunning YieldExit types body local (ResumeLoop saved continuation)). split.
      * unfold enter_loop. rewrite Hv,Ei,Eu,Eb. reflexivity.
      * eapply thread_execution_trans;[eapply Hb;[exact Eb|exact Er|exact Em]|exact Htail].
    + inversion Hr;subst. exists final. split;[unfold enter_loop;rewrite Hv,Ei;exact Hfinal|constructor].
Qed.
Definition region_thread_correspondence iw cfg context (run : region_runner) : Prop :=
  forall expected types region env memory values next_memory continuation next,
    run expected types region env memory=Returned (values,next_memory) ->
    resume_continuation iw continuation values=Returned next ->
    thread_execution iw cfg context (ThreadRunning expected types region env continuation) memory next next_memory.
Theorem checked_runtime_result_success : forall iw types outcome values memory,
  check_runtime_region_result iw types outcome=Returned (values,memory) -> outcome=Returned (values,memory).
Proof.
  intros iw types [[vs m]|r| |r|r] values memory H;cbn in H;try discriminate.
  destruct (runtime_arguments_check iw types vs);[|discriminate]. inversion H;reflexivity.
Qed.
Theorem branch_start_correspondence : forall iw types yes no env memory condition values final_memory (run : region_runner) parent continuation,
  eval_runtime_if iw types condition (run YieldExit types yes env) (run YieldExit types no env) memory=Returned (values,final_memory) ->
  exists selected, begin_branch iw parent types yes no condition env continuation=
    Returned (ThreadRunning YieldExit types selected env (ResumeBranch parent continuation)) /\
    run YieldExit types selected env memory=Returned (values,final_memory).
Proof.
  intros. unfold eval_runtime_if,eval_typed_if in H.
  destruct (scalar_arguments_check iw [Integer W1] [condition]) eqn:E;[|discriminate].
  destruct condition as [ty bits|ty];[|discriminate].
  apply checked_runtime_result_success in H.
  destruct (bits =? 0) eqn:Eb;cbn in H.
  - exists no. split;[unfold begin_branch;rewrite E;cbn;rewrite Eb;reflexivity|exact H].
  - exists yes. split;[unfold begin_branch;rewrite E;cbn;rewrite Eb;reflexivity|exact H].
Qed.

Theorem instruction_thread_execution : forall iw cfg context run,
  check_execution_context iw context=Returned tt -> region_thread_correspondence iw cfg context run ->
  forall fuel expected types instruction following env memory continuation local final_memory,
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final_memory) ->
  thread_execution iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) memory
    (ThreadRunning expected types following local continuation) final_memory.
Proof.
  intros iw cfg context run Ec Hregions fuel expected types instruction following env memory continuation local final_memory H.
  destruct (primitive_instruction instruction) eqn:Ep.
  - apply thread_execution_once. rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation memory fuel run Ep Ec). rewrite H. reflexivity.
  - destruct instruction as [id op operands|id view indices|view value indices|id view dimension|id source ty|id source offsets sizes steps ty|
      id op operands|op operands|condition results branch_types yes no|lower upper step induction arguments initial results carried_types body|id op operands|name];
      cbn in Ep;try discriminate.
    + unfold eval_instruction_in_context in H. rewrite Ec in H. cbn in H.
      destruct (lookup_scalar env condition) as [value|r| |r|r] eqn:El;cbn in H;try discriminate.
      unfold bind_instruction_results in H.
      destruct (eval_runtime_if iw branch_types value (run YieldExit branch_types yes env) (run YieldExit branch_types no env) memory)
        as [[values next_memory]|r| |r|r] eqn:Eif;cbn in H;try discriminate.
      destruct (bind_runtime_values env results values) as [next_env|r| |r|r] eqn:Eb;cbn in H;try discriminate.
      inversion H;subst local final_memory.
      set (parent := {| resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env |}).
      destruct (branch_start_correspondence iw branch_types yes no env memory value values next_memory run parent continuation Eif)
        as [selected [Eentry Er]].
      eapply thread_execution_step with
        (middle:=ThreadRunning YieldExit branch_types selected env (ResumeBranch parent continuation)) (next_memory:=memory).
      * unfold step_thread. rewrite Ec. cbn -[begin_branch lookup_scalar]. rewrite El. cbn -[begin_branch].
        change (bind_execution (begin_branch iw parent branch_types yes no value env continuation)
          (fun active=>Returned (active,memory))=Returned
          (ThreadRunning YieldExit branch_types selected env (ResumeBranch parent continuation),memory)).
        rewrite Eentry. reflexivity.
      * eapply Hregions;[exact Er|]. cbn. unfold resume_parent. cbn. rewrite Eb. reflexivity.
    + unfold eval_instruction_in_context in H. rewrite Ec in H. cbn in H.
      destruct (lookup_scalar env lower) as [lo|r| |r|r] eqn:El;cbn in H;try discriminate.
      destruct (lookup_scalar env upper) as [hi|r| |r|r] eqn:Eh;cbn in H;try discriminate.
      destruct (lookup_scalar env step) as [delta|r| |r|r] eqn:Es;cbn in H;try discriminate.
      destruct (lookup_bindings env initial) as [values|r| |r|r] eqn:Ev;cbn in H;try discriminate.
      destruct (Nat.eqb (length arguments) (length carried_types) && Nat.eqb (length results) (length carried_types)) eqn:Earity;[|discriminate].
      unfold bind_instruction_results,eval_runtime_for,eval_typed_for in H.
      destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw carried_types values) eqn:Et;cbn in H;try discriminate.
      destruct lo as [lot lob|lot];destruct hi as [hit hib|hit];destruct delta as [st sb|st];try discriminate.
      destruct (0 <? signed_bits iw Index sb) eqn:Epositive;[|discriminate].
      set (parent := {| resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env |}).
      change (bind_execution (run_runtime_for fuel iw carried_types
        (loop_region_body iw parent induction arguments carried_types body run)
        (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) values memory)
        (fun '(ys,m)=>bind_execution (bind_runtime_values env results ys) (fun next=>Returned (next,m)))=Returned (local,final_memory)) in H.
      destruct (run_runtime_for fuel iw carried_types (loop_region_body iw parent induction arguments carried_types body run)
        (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) values memory)
        as [[out next_memory]|r| |r|r] eqn:Er;cbn in H;try discriminate.
      destruct (bind_runtime_values env results out) as [next_env|r| |r|r] eqn:Eb;cbn in H;try discriminate.
      inversion H;subst local final_memory.
      assert (Hb : forall iv vs m local ys n k next,
        bind_runtime_values (resume_environment parent) (induction::arguments) (ScalarBinding (make_bits iw Index iv)::vs)=Returned local ->
        run YieldExit carried_types body local m=Returned (ys,n) -> resume_continuation iw k ys=Returned next ->
        thread_execution iw cfg context (ThreadRunning YieldExit carried_types body local k) m next n).
      { intros. eapply Hregions;eassumption. }
      assert (Hresume : resume_parent parent continuation out=Returned (ThreadRunning expected types following next_env continuation)).
      { unfold resume_parent;cbn;rewrite Eb;reflexivity. }
      pose proof Et as [_ Hv]%Bool.andb_true_iff.
      destruct (run_for_thread_execution iw cfg context parent induction arguments carried_types body run Hb fuel
        (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) values memory continuation out next_memory
        (ThreadRunning expected types following next_env continuation) Hv Er Hresume) as [start [Estart Hsteps]].
      eapply thread_execution_step with (middle:=start) (next_memory:=memory);[|exact Hsteps].
      unfold step_thread. rewrite Ec. cbn -[lookup_scalar lookup_bindings begin_loop]. rewrite El,Eh,Es,Ev. cbn -[begin_loop].
      change (bind_execution (begin_loop iw parent induction arguments carried_types body
        (Bits lot lob) (Bits hit hib) (Bits st sb) values continuation) (fun active=>Returned (active,memory))=Returned (start,memory)).
      assert (Eparentresults : resume_results parent=results) by reflexivity.
      unfold begin_loop. rewrite Eparentresults,Earity,Et. cbn -[enter_loop]. rewrite Epositive,Estart. reflexivity.
Qed.
Theorem eval_region_thread_execution : forall fuel iw cfg context expected types region env memory values final_memory continuation final,
  eval_region_in_context fuel iw cfg context expected types region env memory=Returned (values,final_memory) ->
  resume_continuation iw continuation values=Returned final ->
  thread_execution iw cfg context (ThreadRunning expected types region env continuation) memory final final_memory.
Proof.
  induction fuel as [|fuel IH];intros iw cfg context expected types region env memory values final_memory continuation final H Hr;
    cbn [eval_region_in_context] in H;
    destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec;cbn in H;try discriminate.
  destruct region as [kind ids|instruction following].
  - destruct (exit_eqb kind expected) eqn:Ex;[|discriminate].
    unfold check_runtime_region_result,check_typed_region_result in H.
    destruct (lookup_bindings env ids) as [vs|r| |r|r] eqn:El;cbn in H;try discriminate.
    destruct (runtime_arguments_check iw types vs) eqn:Et;cbn in H;try discriminate.
    inversion H;subst values final_memory. apply thread_execution_once.
    unfold step_thread. rewrite Ec. cbn -[lookup_bindings runtime_arguments_check]. rewrite Ex,El. cbn -[runtime_arguments_check]. rewrite Et,Hr. reflexivity.
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local next_memory]|r| |r|r] eqn:Ei;cbn in H;try discriminate.
    eapply thread_execution_trans.
    + eapply instruction_thread_execution;[exact Ec| |exact Ei].
      unfold region_thread_correspondence. intros. eapply IH;eassumption.
    + eapply IH;[exact H|exact Hr].
Qed.
Theorem eval_physical_thread_finite_execution : forall fuel limits shape context cfg body env memory final_memory,
  eval_physical_thread fuel limits shape context cfg body env memory=Returned ([],final_memory) ->
  exists steps, run_thread_steps steps (launch_index_width limits) cfg (PhysicalContext limits context)
    (initial_thread_control body env) memory=Returned (ThreadFinished,final_memory).
Proof.
  intros. unfold eval_physical_thread in H.
  destruct (check_bound_launch_context limits shape context) as [[]|r| |r|r] eqn:E;cbn in H;try discriminate.
  apply thread_execution_finite_steps. eapply eval_region_thread_execution;[exact H|reflexivity].
Qed.
Theorem finished_thread_no_transition : forall iw cfg context memory next next_memory,
  step_thread iw cfg context ThreadFinished memory<>Returned (next,next_memory).
Proof. intros. unfold step_thread. destruct (check_execution_context iw context) as [[]|r| |r|r];discriminate. Qed.
Theorem finished_thread_steps : forall steps iw cfg context memory next next_memory,
  run_thread_steps steps iw cfg context ThreadFinished memory=Returned (next,next_memory) ->
  steps=0%nat /\ next=ThreadFinished /\ next_memory=memory.
Proof.
  intros [|steps] iw cfg context memory next next_memory H;cbn in H.
  - inversion H;auto.
  - destruct (step_thread iw cfg context ThreadFinished memory) as [[middle m]|r| |r|r] eqn:E;cbn in H;try discriminate.
    exfalso. eapply finished_thread_no_transition;exact E.
Qed.
Theorem completed_thread_steps_unique : forall steps iw cfg context control memory first_memory other_steps other_memory,
  run_thread_steps steps iw cfg context control memory=Returned (ThreadFinished,first_memory) ->
  run_thread_steps other_steps iw cfg context control memory=Returned (ThreadFinished,other_memory) -> first_memory=other_memory.
Proof.
  induction steps as [|steps IH];intros iw cfg context control memory first_memory other_steps other_memory Hfirst Hother;cbn in Hfirst.
  - inversion Hfirst;subst. pose proof (finished_thread_steps _ _ _ _ _ _ _ Hother) as [_ [_ E]]. symmetry;exact E.
  - destruct (step_thread iw cfg context control memory) as [[next next_memory]|r| |r|r] eqn:E;cbn in Hfirst;try discriminate.
    destruct other_steps as [|other_steps];cbn in Hother.
    + inversion Hother;subst. exfalso. eapply finished_thread_no_transition;exact E.
    + rewrite E in Hother. cbn in Hother. eapply IH;eassumption.
Qed.
Theorem completed_thread_execution_unique : forall iw cfg context control memory first_memory other_memory,
  thread_execution iw cfg context control memory ThreadFinished first_memory ->
  thread_execution iw cfg context control memory ThreadFinished other_memory -> first_memory=other_memory.
Proof.
  intros. apply thread_execution_finite_steps in H as [steps E]. apply thread_execution_finite_steps in H0 as [other_steps Eother].
  eapply completed_thread_steps_unique;eassumption.
Qed.
Theorem physical_thread_execution_matches_evaluation : forall fuel limits shape context cfg body env memory expected_memory actual_memory,
  eval_physical_thread fuel limits shape context cfg body env memory=Returned ([],expected_memory) ->
  thread_execution (launch_index_width limits) cfg (PhysicalContext limits context)
    (initial_thread_control body env) memory ThreadFinished actual_memory -> actual_memory=expected_memory.
Proof.
  intros. apply eval_physical_thread_finite_execution in H as [steps E].
  eapply completed_thread_execution_unique;[exact H0|eapply run_thread_steps_execution;exact E].
Qed.
Theorem physical_thread_terminating_correspondence : forall limits shape context cfg body env memory,
  (exists fuel final_memory, eval_physical_thread fuel limits shape context cfg body env memory=Returned ([],final_memory)) ->
  forall actual_memory,
  (exists steps, run_thread_steps steps (launch_index_width limits) cfg (PhysicalContext limits context)
    (initial_thread_control body env) memory=Returned (ThreadFinished,actual_memory)) <->
  (exists fuel, eval_physical_thread fuel limits shape context cfg body env memory=Returned ([],actual_memory)).
Proof.
  intros limits shape context cfg body env memory [fuel [expected_memory E]] actual_memory. split.
  - intros [steps Es]. assert (actual_memory=expected_memory).
    { eapply physical_thread_execution_matches_evaluation;[exact E|eapply run_thread_steps_execution;exact Es]. }
    subst. exists fuel;exact E.
  - intros [bound Eb]. eapply eval_physical_thread_finite_execution;exact Eb.
Qed.
Theorem thread_steps_prefix_complete : forall prefix_steps total_steps iw cfg context control memory next next_memory final_memory,
  run_thread_steps total_steps iw cfg context control memory=Returned (ThreadFinished,final_memory) ->
  run_thread_steps prefix_steps iw cfg context control memory=Returned (next,next_memory) ->
  exists remaining, run_thread_steps remaining iw cfg context next next_memory=Returned (ThreadFinished,final_memory) /\
    (prefix_steps+remaining=total_steps)%nat.
Proof.
  induction prefix_steps as [|prefix IH];intros total_steps iw cfg context control memory next next_memory final_memory Htotal Hprefix;cbn in Hprefix.
  - inversion Hprefix;subst. exists total_steps. split;[exact Htotal|reflexivity].
  - destruct (step_thread iw cfg context control memory) as [[middle middle_memory]|r| |r|r] eqn:E;cbn in Hprefix;try discriminate.
    destruct total_steps as [|total];cbn in Htotal.
    + inversion Htotal;subst. exfalso. eapply finished_thread_no_transition;exact E.
    + rewrite E in Htotal;cbn in Htotal.
      destruct (IH total iw cfg context middle middle_memory next next_memory final_memory Htotal Hprefix) as [remaining [Er El]].
      exists remaining. split;[exact Er|cbn;rewrite El;reflexivity].
Qed.
Theorem thread_execution_prefix_complete : forall iw cfg context control memory next next_memory final_memory,
  thread_execution iw cfg context control memory ThreadFinished final_memory ->
  thread_execution iw cfg context control memory next next_memory ->
  thread_execution iw cfg context next next_memory ThreadFinished final_memory.
Proof.
  intros. apply thread_execution_finite_steps in H as [total Et]. apply thread_execution_finite_steps in H0 as [prefix Ep].
  destruct (thread_steps_prefix_complete prefix total iw cfg context control memory next next_memory final_memory Et Ep) as [remaining [Er _]].
  eapply run_thread_steps_execution;exact Er.
Qed.
Theorem terminating_thread_prefix_enabled : forall iw cfg context control memory next next_memory final_memory,
  thread_execution iw cfg context control memory ThreadFinished final_memory ->
  thread_execution iw cfg context control memory next next_memory -> next<>ThreadFinished ->
  exists active active_memory, step_thread iw cfg context next next_memory=Returned (active,active_memory).
Proof.
  intros. pose proof (thread_execution_prefix_complete _ _ _ _ _ _ _ _ H H0) as Htail.
  inversion Htail;subst;[contradiction|eauto].
Qed.
Theorem hierarchical_thread_prefix_enabled : forall fuel limits shape context cfg body env memory final_memory next next_memory,
  eval_physical_thread fuel limits shape context cfg body env memory=Returned ([],final_memory) ->
  thread_execution (launch_index_width limits) cfg (PhysicalContext limits context)
    (initial_thread_control body env) memory next next_memory -> next<>ThreadFinished ->
  exists active active_memory, step_thread (launch_index_width limits) cfg (PhysicalContext limits context)
    next next_memory=Returned (active,active_memory).
Proof.
  intros. apply eval_physical_thread_finite_execution in H as [steps E].
  eapply terminating_thread_prefix_enabled;[eapply run_thread_steps_execution;exact E|exact H0|exact H1].
Qed.
