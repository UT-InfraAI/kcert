(** * Scoped residual admission for arbitrary empty-result loop nesting.
    Saved continuations retain their parent facts and structural body trees.
    The memory-extension premise permits interleaved stores admitted by the
    shared primitive rules. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.Wf_nat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence ThreadRank.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.MappedLoopAdmission admission.AdmissionCertificate contextual.ContextualAdmission contextual.ContextualAdmissionTree.
Import ListNotations.
Open Scope Z_scope.
Definition contextual_loop_parent expected following env :=
  {|resume_exit:=expected;resume_types:=[];resume_results:=[];resume_region:=following;resume_environment:=env|}.
Definition contextual_loop_frame expected following env induction body next upper stride :=
  {|loop_parent:=contextual_loop_parent expected following env;loop_induction:=induction;loop_arguments:=[];loop_types:=[];
    loop_region:=body;loop_next_index:=next;loop_upper:=upper;loop_step:=stride|}.
Inductive contextual_continuation_admitted iw scope cfg context base : region_exit->thread_continuation->Prop :=
  | ContextualContinuationFinish : contextual_continuation_admitted iw scope cfg context base ReturnExit FinishThread
  | ContextualContinuationLoop : forall expected facts env following induction body geometry localfacts upper next rest,
      admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some localfacts ->
      contextual_admission_tree iw scope YieldExit localfacts body ->
      contextual_admission_tree iw scope expected facts following ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      0<=geometry_lower geometry<=next -> 0<=upper<=geometry_upper_bound geometry ->
      0<geometry_step geometry<scalar_half iw Index ->
      geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
      contextual_continuation_admitted iw scope cfg context base expected rest ->
      contextual_continuation_admitted iw scope cfg context base YieldExit
        (ResumeLoop (contextual_loop_frame expected following env induction body next upper (geometry_step geometry)) rest).
Inductive contextual_control_admitted iw scope cfg context base : thread_control->Prop :=
  | ContextualControlFinished : contextual_control_admitted iw scope cfg context base ThreadFinished
  | ContextualControlRunning : forall expected facts region env rest,
      contextual_admission_tree iw scope expected facts region ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      contextual_continuation_admitted iw scope cfg context base expected rest ->
      contextual_control_admitted iw scope cfg context base (ThreadRunning expected [] region env rest).

Theorem contextual_enter_loop_admitted : forall iw scope cfg context base expected facts env following induction body geometry localfacts
    upper index rest,
  admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some localfacts ->
  contextual_admission_tree iw scope YieldExit localfacts body ->
  contextual_admission_tree iw scope expected facts following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  0<=geometry_lower geometry<=index -> 0<=upper<=geometry_upper_bound geometry ->
  0<geometry_step geometry<scalar_half iw Index -> geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
  contextual_continuation_admitted iw scope cfg context base expected rest ->
  exists active,
    enter_loop iw (contextual_loop_parent expected following env) induction [] [] body index upper (geometry_step geometry) [] rest=Returned active /\
    contextual_control_admitted iw scope cfg context base active.
Proof.
  intros iw scope cfg context base expected facts env following induction body geometry localfacts upper index rest
    Ebindfacts Hbody Hfollowing Henv Hindex Hupper Hstep Hlast Hrest.
  destruct (index<?upper) eqn:Eactive.
  - apply Z.ltb_lt in Eactive.
    assert (Hrange:signed_index_range iw (index+geometry_step geometry)) by (unfold signed_index_range;lia).
    assert (Hvalid:value_well_formed iw (Bits Index index)).
    { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
    assert (Hbinding:admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) (ScalarBinding (make_bits iw Index index))).
    { exists index;unfold make_bits;rewrite normalize_bits_small by exact Hvalid.
      split;[reflexivity|];split;[exact Hvalid|lia]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Ebindfacts Henv Hbinding) as [local [Ebind Hlocal]].
    exists (ThreadRunning YieldExit [] body local
      (ResumeLoop (contextual_loop_frame expected following env induction body (index+geometry_step geometry) upper (geometry_step geometry)) rest)).
    split.
    + unfold enter_loop;cbn [runtime_arguments_check];rewrite (proj2 (Z.ltb_lt _ _) Eactive),
        (proj2 (signed_index_rangeb_spec _ _) Hrange).
      cbn [contextual_loop_parent resume_environment bind_runtime_values];rewrite Ebind;reflexivity.
    + eapply ContextualControlRunning;[exact Hbody|exact Hlocal|].
      eapply ContextualContinuationLoop;try eassumption;lia.
  - apply Z.ltb_ge in Eactive.
    exists (ThreadRunning expected [] following env rest);split.
    + unfold enter_loop;cbn [runtime_arguments_check];rewrite (proj2 (Z.ltb_ge _ _) Eactive);reflexivity.
    + eapply ContextualControlRunning;eassumption.
Qed.

Theorem contextual_primitive_control_step : forall iw scope cfg context base expected facts instruction following
    (checked:contextual_instruction_admission iw scope facts instruction) env rest memory,
  primitive_instruction instruction=true -> scope context -> check_execution_context iw context=Returned tt ->
  contextual_admission_tree iw scope expected (contextual_instruction_next _ _ _ _ checked) following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  contextual_continuation_admitted iw scope cfg context base expected rest -> memory_initialized_extension base memory ->
  exists active final,
    step_thread iw cfg context (ThreadRunning expected [] (RegionDo instruction following) env rest) memory=Returned (active,final) /\
    contextual_control_admitted iw scope cfg context base active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base expected facts instruction following checked env rest memory Hprimitive Hscope Hcontext Hfollowing Henv Hrest Hmemory.
  destruct (contextual_primitive_step_total _ _ _ _ checked _ _ _ _ _ Hprimitive Hscope Hcontext Henv Hmemory)
    as [local [final [E [Hlocal Hfinal]]]].
  exists (ThreadRunning expected [] following local rest),final;split.
  - rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),E;reflexivity.
  - split;[eapply ContextualControlRunning;eassumption|exact Hfinal].
Qed.

Theorem contextual_control_step : forall iw scope cfg context base control memory,
  scope context -> check_execution_context iw context=Returned tt ->
  contextual_control_admitted iw scope cfg context base control ->
  memory_initialized_extension base memory -> control<>ThreadFinished ->
  exists active final,step_thread iw cfg context control memory=Returned (active,final) /\
    contextual_control_admitted iw scope cfg context base active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base control memory Hscope Hcontext Hadmitted Hmemory Hunfinished.
  destruct Hadmitted as [|expected facts region env rest Htree Henv Hrest];[contradiction|].
  destruct Htree as [expected facts kind Eexit|expected facts instruction following checked Hprimitive Hfollowing|
    expected facts lower upper step induction body following geometry localfacts Hgeometry Ebind Hbody Hfollowing].
  - destruct Hrest as [|parent_expected parentfacts parentenv following induction body geometry localfacts upper next rest
      Ebind Hbody Hfollowing Hparent Hnext Hupper Hstep Hlast Hrest].
    + exists ThreadFinished,memory;split.
      * unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit;reflexivity.
      * split;[constructor|exact Hmemory].
    + destruct (contextual_enter_loop_admitted iw scope cfg context base parent_expected parentfacts parentenv following
        induction body geometry localfacts upper next rest Ebind Hbody Hfollowing Hparent Hnext Hupper Hstep Hlast Hrest)
        as [active [Eenter Hactive]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit.
      cbn [lookup_bindings runtime_arguments_check bind_execution resume_continuation contextual_loop_frame
        loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index loop_upper loop_step].
      rewrite Eenter;reflexivity.
  - eapply contextual_primitive_control_step;eassumption.
  - destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
      as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
        [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
    destruct (contextual_enter_loop_admitted iw scope cfg context base expected facts env following induction body geometry localfacts
      actual_upper actual_lower rest Ebind Hbody Hfollowing Henv Hlower Hupper Hstep Hlast Hrest)
      as [active [Eenter Hactive]].
    exists active,memory;split;[|auto].
    unfold step_thread;rewrite Hcontext;cbn [bind_execution].
    unfold lookup_scalar;rewrite Elower;cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;
      cbn [bind_execution lookup_bindings].
    unfold begin_loop;cbn [length Nat.eqb andb runtime_arguments_check].
    assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
      [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
    { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) Hlowerbits),
        (proj2 (value_wfb_spec _ _) Hupperbits),(proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
    rewrite Harguments;cbn [andb].
    rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
      (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),(proj2 (Z.ltb_lt _ _) (proj1 Hstep)).
    change (bind_execution
      (enter_loop iw (contextual_loop_parent expected following env) induction [] [] body actual_lower actual_upper
        (geometry_step geometry) [] rest) (fun active=>Returned (active,memory))=Returned (active,memory)).
    rewrite Eenter;reflexivity.
Qed.

Lemma contextual_continuation_positive : forall iw scope cfg context base expected rest,
  contextual_continuation_admitted iw scope cfg context base expected rest -> continuation_positive rest.
Proof.
  intros iw scope cfg context base expected rest H;induction H.
  - exact I.
  - cbn [continuation_positive contextual_loop_frame loop_step];split;[lia|exact IHcontextual_continuation_admitted].
Qed.
Lemma contextual_control_positive : forall iw scope cfg context base control,
  contextual_control_admitted iw scope cfg context base control -> control_positive control.
Proof.
  intros iw scope cfg context base control H;destruct H;[exact I|].
  cbn [control_positive];eapply contextual_continuation_positive;eassumption.
Qed.
Theorem contextual_control_total : forall iw scope cfg context base control memory,
  scope context -> check_execution_context iw context=Returned tt ->
  contextual_control_admitted iw scope cfg context base control -> memory_initialized_extension base memory ->
  exists final,thread_execution iw cfg context control memory ThreadFinished final /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base control memory Hscope Hcontext Hadmitted Hmemory.
  assert (Htotal:forall bound control memory,
    thread_variant iw control=bound -> contextual_control_admitted iw scope cfg context base control ->
    memory_initialized_extension base memory ->
    exists final,thread_execution iw cfg context control memory ThreadFinished final /\ memory_initialized_extension base final).
  { intro bound;induction bound using lt_wf_ind;intros current state Hbound Hcurrent Hstate.
    destruct current as [expected types region env rest|].
    - destruct (contextual_control_step _ _ _ _ _ _ _ Hscope Hcontext Hcurrent Hstate ltac:(discriminate))
        as [active [next_memory [Estep [Hactive Hnext]]]].
      pose proof (step_thread_variant_decreases _ _ _ _ _ _ _ (contextual_control_positive _ _ _ _ _ _ Hcurrent) Estep) as Hdrop.
      rewrite Hbound in Hdrop.
      destruct (H (thread_variant iw active) Hdrop active next_memory eq_refl Hactive Hnext) as [final [Efinal Hfinal]].
      exists final;split;[econstructor;eassumption|exact Hfinal].
    - exists state;split;[constructor|exact Hstate]. }
  eapply Htotal;[reflexivity|exact Hadmitted|exact Hmemory].
Qed.

Theorem contextual_control_step_preserves : forall iw scope cfg context base control memory active final,
  scope context -> check_execution_context iw context=Returned tt ->
  contextual_control_admitted iw scope cfg context base control -> memory_initialized_extension base memory ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  contextual_control_admitted iw scope cfg context base active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base control memory active final Hscope Hcontext Hcontrol Hmemory Estep.
  assert (Hunfinished:control<>ThreadFinished).
  { intros E;subst control;unfold step_thread in Estep;rewrite Hcontext in Estep;discriminate. }
  destruct (contextual_control_step _ _ _ _ _ _ _ Hscope Hcontext Hcontrol Hmemory Hunfinished)
    as [next [next_memory [E [Hnext Hfinal]]]].
  rewrite Estep in E;inversion E;subst;auto.
Qed.
Theorem contextual_initial_control_admitted : forall iw scope cfg context base facts body env,
  contextual_admission_tree iw scope ReturnExit facts body ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  contextual_control_admitted iw scope cfg context base (initial_thread_control body env).
Proof. intros;eapply ContextualControlRunning;[exact H|exact H0|constructor]. Qed.
