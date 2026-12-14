(** * Residual completion for scoped loops with scalar carried values.
    Saved frames retain parent facts, typed result bindings, and a typed body
    tree. Every small step preserves these facts under initialized memory
    extensions. Access independence is a separate premise for parallelization. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.Wf_nat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission
  FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence ThreadRank.
From Kcert.Analyses Require Import admission.ExactExportFacts contextual.ContextualAliasStep memory.RankOneAccess admission.LoopAdmission admission.MappedLoopAdmission admission.AdmissionCertificate admission.ValueRegionAdmission contextual.ContextualAdmission contextual.ContextualAdmissionTree contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree admission.ConditionalAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition contextual_value_parent expected types results following env :=
  {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}.
Definition contextual_value_frame expected types results following env induction arguments carried_types body next upper stride :=
  {|loop_parent:=contextual_value_parent expected types results following env;loop_induction:=induction;
    loop_arguments:=arguments;loop_types:=carried_types;loop_region:=body;loop_next_index:=next;loop_upper:=upper;loop_step:=stride|}.
Inductive contextual_value_continuation_admitted iw scope cfg context base :
    region_exit->list runtime_type->thread_continuation->Prop :=
  | ContextualValueContinuationFinish :
      contextual_value_continuation_admitted iw scope cfg context base ReturnExit [] FinishThread
  | ContextualValueContinuationLoop : forall expected types facts env following induction arguments results carried_types body
      geometry inductionfacts localfacts resultfacts upper next rest,
      admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts ->
      admission_bind_typed inductionfacts arguments carried_types=Some localfacts ->
      admission_bind_typed facts results carried_types=Some resultfacts ->
      contextual_value_tree iw scope YieldExit localfacts carried_types body ->
      contextual_value_tree iw scope expected resultfacts types following ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      0<=geometry_lower geometry<=next -> 0<=upper<=geometry_upper_bound geometry ->
      0<geometry_step geometry<scalar_half iw Index -> geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
      contextual_value_continuation_admitted iw scope cfg context base expected types rest ->
      contextual_value_continuation_admitted iw scope cfg context base YieldExit carried_types
        (ResumeLoop (contextual_value_frame expected types results following env induction arguments carried_types body next upper
          (geometry_step geometry)) rest)
  | ContextualValueContinuationBranch : forall expected types facts env following results branch_types resultfacts rest,
      admission_bind_typed facts results branch_types=Some resultfacts ->
      contextual_value_tree iw scope expected resultfacts types following ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      contextual_value_continuation_admitted iw scope cfg context base expected types rest ->
      contextual_value_continuation_admitted iw scope cfg context base YieldExit branch_types
        (ResumeBranch (contextual_value_parent expected types results following env) rest).
Inductive contextual_value_control_admitted iw scope cfg context base : thread_control->Prop :=
  | ContextualValueControlFinished : contextual_value_control_admitted iw scope cfg context base ThreadFinished
  | ContextualValueControlRunning : forall expected facts types region env rest,
      contextual_value_tree iw scope expected facts types region ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      contextual_value_continuation_admitted iw scope cfg context base expected types rest ->
      contextual_value_control_admitted iw scope cfg context base (ThreadRunning expected types region env rest)
  | ContextualValueControlAlias : forall expected types facts env operands results branch_types following resultfacts rest,
      admission_runtime_operands_check facts operands branch_types=true->
      admission_copy_exports facts results facts operands=Some resultfacts->
      contextual_value_tree iw scope expected resultfacts types following->
      admission_environment_models iw cfg(execution_access_context context)base facts env->
      contextual_value_continuation_admitted iw scope cfg context base expected types rest->
      contextual_value_control_admitted iw scope cfg context base
       (ThreadRunning YieldExit branch_types(RegionEnd YieldExit operands)env
        (ResumeBranch(contextual_value_parent expected types results following env)rest)).

Theorem contextual_value_resume_parent_admitted : forall iw scope cfg context base expected types facts env following results
    carried_types resultfacts rest values,
  admission_bind_typed facts results carried_types=Some resultfacts ->
  contextual_value_tree iw scope expected resultfacts types following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  contextual_value_continuation_admitted iw scope cfg context base expected types rest ->
  Forall2 (defined_runtime_value iw) carried_types values ->
  exists active,resume_parent (contextual_value_parent expected types results following env) rest values=Returned active /\
    contextual_value_control_admitted iw scope cfg context base active.
Proof.
  intros iw scope cfg context base expected types facts env following results carried_types resultfacts rest values
    Eresults Hfollowing Henv Hrest Hvalues.
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hvalues Henv) as [local [Elocal Hlocal]].
  exists (ThreadRunning expected types following local rest);split.
  - unfold resume_parent;cbn [contextual_value_parent resume_environment resume_results];rewrite Elocal;reflexivity.
  - eapply ContextualValueControlRunning;eassumption.
Qed.

Theorem contextual_value_enter_loop_admitted : forall iw scope cfg context base expected types facts env following induction
    arguments results carried_types body geometry inductionfacts localfacts resultfacts upper index rest values,
  admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts ->
  admission_bind_typed inductionfacts arguments carried_types=Some localfacts ->
  admission_bind_typed facts results carried_types=Some resultfacts ->
  contextual_value_tree iw scope YieldExit localfacts carried_types body ->
  contextual_value_tree iw scope expected resultfacts types following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  0<=geometry_lower geometry<=index -> 0<=upper<=geometry_upper_bound geometry ->
  0<geometry_step geometry<scalar_half iw Index -> geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
  contextual_value_continuation_admitted iw scope cfg context base expected types rest ->
  Forall2 (defined_runtime_value iw) carried_types values ->
  exists active,enter_loop iw (contextual_value_parent expected types results following env) induction arguments carried_types body
    index upper (geometry_step geometry) values rest=Returned active /\
    contextual_value_control_admitted iw scope cfg context base active.
Proof.
  intros iw scope cfg context base expected types facts env following induction arguments results carried_types body geometry
    inductionfacts localfacts resultfacts upper index rest values Einduction Earguments Eresults Hbody Hfollowing Henv
    Hindex Hupper Hstep Hlast Hrest Hvalues.
  pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
  destruct (index<?upper) eqn:Eactive.
  - apply Z.ltb_lt in Eactive.
    assert (Hrange:signed_index_range iw (index+geometry_step geometry)) by (unfold signed_index_range;lia).
    assert (Hvalid:value_well_formed iw (Bits Index index)).
    { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
    assert (Hbinding:admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) (ScalarBinding (make_bits iw Index index))).
    { exists index;unfold make_bits;rewrite normalize_bits_small by exact Hvalid;split;[reflexivity|];split;[exact Hvalid|lia]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Einduction Henv Hbinding) as [withindex [Eindex Hwithindex]].
    destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Earguments Hvalues Hwithindex) as [local [Elocal Hlocal]].
    exists (ThreadRunning YieldExit carried_types body local
      (ResumeLoop (contextual_value_frame expected types results following env induction arguments carried_types body
        (index+geometry_step geometry) upper (geometry_step geometry)) rest));split.
    + unfold enter_loop;rewrite Htypes,(proj2 (Z.ltb_lt _ _) Eactive),(proj2 (signed_index_rangeb_spec _ _) Hrange).
      cbn [contextual_value_parent resume_environment bind_runtime_values];rewrite Eindex;cbn [bind_execution];rewrite Elocal;reflexivity.
    + eapply ContextualValueControlRunning;[exact Hbody|exact Hlocal|].
      eapply ContextualValueContinuationLoop;try eassumption;lia.
  - apply Z.ltb_ge in Eactive.
    destruct (contextual_value_resume_parent_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eresults Hfollowing Henv Hrest Hvalues)
      as [active [Eparent Hactive]].
    exists active;split;[unfold enter_loop;rewrite Htypes,(proj2 (Z.ltb_ge _ _) Eactive);exact Eparent|exact Hactive].
Qed.

Theorem contextual_value_primitive_control_step : forall iw scope cfg context base expected facts types instruction following
    (checked:contextual_instruction_admission iw scope facts instruction) env rest memory,
  primitive_instruction instruction=true -> scope context -> check_execution_context iw context=Returned tt ->
  contextual_value_tree iw scope expected (contextual_instruction_next _ _ _ _ checked) types following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  contextual_value_continuation_admitted iw scope cfg context base expected types rest -> memory_initialized_extension base memory ->
  exists active final,step_thread iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (active,final) /\
    contextual_value_control_admitted iw scope cfg context base active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base expected facts types instruction following checked env rest memory Hprimitive Hscope Hcontext Hfollowing Henv Hrest Hmemory.
  destruct (contextual_primitive_step_total _ _ _ _ checked _ _ _ _ _ Hprimitive Hscope Hcontext Henv Hmemory)
    as [local [final [E [Hlocal Hfinal]]]].
  exists (ThreadRunning expected types following local rest),final;split.
  - rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),E;reflexivity.
  - split;[eapply ContextualValueControlRunning;eassumption|exact Hfinal].
Qed.

Theorem contextual_value_control_step : forall iw scope cfg context base control memory,
  scope context -> check_execution_context iw context=Returned tt ->
  contextual_value_control_admitted iw scope cfg context base control ->
  memory_initialized_extension base memory -> control<>ThreadFinished ->
  exists active final,step_thread iw cfg context control memory=Returned (active,final) /\
    contextual_value_control_admitted iw scope cfg context base active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base control memory Hscope Hcontext Hadmitted Hmemory Hunfinished.
  destruct Hadmitted as [|expected facts types region env rest Htree Henv Hrest|
    expected types facts env operands results branch_types following resultfacts rest Typed Copy Following Models Rest];[contradiction| |].
  2:{ destruct(exact_alias_yield_actual_step iw cfg context base facts env operands results branch_types resultfacts expected types following rest memory Hcontext Typed Copy Models)
      as[local[Step Local]].
      exists(ThreadRunning expected types following local rest),memory;split;[exact Step|].
      split;[eapply ContextualValueControlRunning;eassumption|exact Hmemory]. }
  destruct Htree as [expected facts types kind ids Eexit Hids|
    expected facts types instruction following checked Hprimitive Hfollowing|
    expected facts types lower upper step induction arguments initial results carried_types body following geometry
      inductionfacts localfacts resultfacts Hgeometry Einduction Earguments Eresults Hinitial Hbody Hfollowing|
    expected facts types lower upper step induction arguments initial results carried_types body following geometry
      resultfacts Hgeometry Hempty Harity Eresults Hinitial Hfollowing|
    expected facts types condition results branch_types yes no following resultfacts Hcondition Eresults Hyes Hno Hfollowing|
    expected facts types condition results branch_types operands following resultfacts Hcondition Htyped Hcopy Hfollowing].
  - destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hids Henv) as [values [Evalues Hvalues]].
    pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
    destruct Hrest as [|parent_expected parent_types parentfacts parentenv following induction arguments results carried_types body
      geometry inductionfacts localfacts resultfacts upper next rest Einduction Earguments Eresults Hbody Hfollowing Hparent
      Hnext Hupper Hstep Hlast Hrest|
      parent_expected parent_types parentfacts parentenv following results branch_types resultfacts rest Eresults Hfollowing Hparent Hrest].
    + inversion Hvalues;subst values.
      exists ThreadFinished,memory;split.
      * unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit,Evalues;reflexivity.
      * split;[constructor|exact Hmemory].
    + destruct (contextual_value_enter_loop_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Einduction Earguments Eresults Hbody Hfollowing Hparent Hnext Hupper Hstep Hlast Hrest Hvalues)
        as [active [Eenter Hactive]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit,Evalues;cbn [bind_execution];rewrite Htypes.
      cbn [resume_continuation contextual_value_frame loop_parent loop_induction loop_arguments loop_types
        loop_region loop_next_index loop_upper loop_step];rewrite Eenter;reflexivity.
    + destruct (contextual_value_resume_parent_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eresults Hfollowing Hparent Hrest Hvalues)
        as [active [Eparent Hactive]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit,Evalues;cbn [bind_execution];rewrite Htypes.
      cbn [resume_continuation];rewrite Eparent;reflexivity.
  - eapply contextual_value_primitive_control_step;eassumption.
  - destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
      as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
        [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
    destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
    destruct (contextual_value_enter_loop_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Einduction Earguments Eresults Hbody Hfollowing Henv Hlower Hupper Hstep Hlast Hrest Hvalues)
      as [active [Eenter Hactive]].
    exists active,memory;split;[|auto].
    unfold step_thread;rewrite Hcontext;cbn [bind_execution].
    unfold lookup_scalar;rewrite Elower;cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;
      cbn [bind_execution];rewrite Evalues;cbn [bind_execution].
    unfold begin_loop;cbn [contextual_value_parent resume_results].
    rewrite (admission_bind_typed_length _ _ _ _ Earguments),(admission_bind_typed_length _ _ _ _ Eresults),Nat.eqb_refl;cbn [andb].
    assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
      [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
    { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) Hlowerbits),
        (proj2 (value_wfb_spec _ _) Hupperbits),(proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
    rewrite Harguments,(defined_runtime_arguments_checked _ _ _ Hvalues);cbn [andb].
    rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
      (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),(proj2 (Z.ltb_lt _ _) (proj1 Hstep)).
    change (bind_execution (enter_loop iw (contextual_value_parent expected types results following env) induction arguments
      carried_types body actual_lower actual_upper (geometry_step geometry) values rest)
      (fun active=>Returned (active,memory))=Returned (active,memory));rewrite Eenter;reflexivity.
  - destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
      as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
        [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
    destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
    destruct (contextual_value_resume_parent_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eresults Hfollowing Henv Hrest Hvalues)
      as [active [Eparent Hactive]].
    exists active,memory;split;[|auto].
    unfold step_thread;rewrite Hcontext;cbn [bind_execution].
    unfold lookup_scalar;rewrite Elower;cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;
      cbn [bind_execution];rewrite Evalues;cbn [bind_execution].
    unfold begin_loop;cbn [contextual_value_parent resume_results].
    rewrite Harity,(admission_bind_typed_length _ _ _ _ Eresults),Nat.eqb_refl;cbn [andb].
    assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
      [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
    { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) Hlowerbits),
        (proj2 (value_wfb_spec _ _) Hupperbits),(proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
    rewrite Harguments,(defined_runtime_arguments_checked _ _ _ Hvalues);cbn [andb].
    rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
      (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),(proj2 (Z.ltb_lt _ _) (proj1 Hstep)).
    change (bind_execution (enter_loop iw (contextual_value_parent expected types results following env) induction arguments
      carried_types body actual_lower actual_upper (geometry_step geometry) values rest)
      (fun active=>Returned (active,memory))=Returned (active,memory)).
    rewrite enter_loop_zero_iterations;[rewrite Eparent;reflexivity|apply defined_runtime_arguments_checked;exact Hvalues|lia].
  - destruct (admitted_boolean_lookup iw cfg (execution_access_context context) base facts env condition Hcondition Henv)
      as [bits [Econdition Hbits]].
    exists (ThreadRunning YieldExit branch_types (if bits=?0 then no else yes) env
      (ResumeBranch (contextual_value_parent expected types results following env) rest)),memory;split.
    + unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Econdition;cbn [bind_execution].
      unfold begin_branch;rewrite Hbits;reflexivity.
    + split;[|exact Hmemory].
      eapply ContextualValueControlRunning with (facts:=facts);[destruct (bits=?0);assumption|exact Henv|].
      eapply ContextualValueContinuationBranch;eassumption.
  - destruct(admitted_boolean_lookup _ _ _ _ _ _ _ Hcondition Henv)as[bits[Condition Bits]].
    exists(ThreadRunning YieldExit branch_types(RegionEnd YieldExit operands)env
      (ResumeBranch(contextual_value_parent expected types results following env)rest)),memory;split.
    + unfold step_thread;rewrite Hcontext;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
      unfold begin_branch;rewrite Bits;destruct(bits=?0)%Z;reflexivity.
    + split;[eapply ContextualValueControlAlias;eassumption|exact Hmemory].

Qed.

Lemma contextual_value_continuation_positive : forall iw scope cfg context base expected types rest,
  contextual_value_continuation_admitted iw scope cfg context base expected types rest -> continuation_positive rest.
Proof.
  intros iw scope cfg context base expected types rest H;induction H.
  - exact I.
  - cbn [continuation_positive contextual_value_frame loop_step];split;[lia|exact IHcontextual_value_continuation_admitted].
  - cbn [continuation_positive];exact IHcontextual_value_continuation_admitted.
Qed.
Lemma contextual_value_control_positive : forall iw scope cfg context base control,
  contextual_value_control_admitted iw scope cfg context base control -> control_positive control.
Proof.
  intros iw scope cfg context base control H;destruct H;[exact I| |].
  all:cbn[control_positive continuation_positive];eapply contextual_value_continuation_positive;eassumption.
Qed.
Theorem contextual_value_control_total : forall iw scope cfg context base control memory,
  scope context -> check_execution_context iw context=Returned tt ->
  contextual_value_control_admitted iw scope cfg context base control -> memory_initialized_extension base memory ->
  exists final,thread_execution iw cfg context control memory ThreadFinished final /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base control memory Hscope Hcontext Hadmitted Hmemory.
  assert (Htotal:forall bound control memory,
    thread_variant iw control=bound -> contextual_value_control_admitted iw scope cfg context base control ->
    memory_initialized_extension base memory ->
    exists final,thread_execution iw cfg context control memory ThreadFinished final /\ memory_initialized_extension base final).
  { intro bound;induction bound using lt_wf_ind;intros current state Hbound Hcurrent Hstate.
    destruct current as [expected types region env rest|].
    - destruct (contextual_value_control_step _ _ _ _ _ _ _ Hscope Hcontext Hcurrent Hstate ltac:(discriminate))
        as [active [next_memory [Estep [Hactive Hnext]]]].
      pose proof (step_thread_variant_decreases _ _ _ _ _ _ _ (contextual_value_control_positive _ _ _ _ _ _ Hcurrent) Estep) as Hdrop.
      rewrite Hbound in Hdrop.
      destruct (H (thread_variant iw active) Hdrop active next_memory eq_refl Hactive Hnext) as [final [Efinal Hfinal]].
      exists final;split;[econstructor;eassumption|exact Hfinal].
    - exists state;split;[constructor|exact Hstate]. }
  eapply Htotal;[reflexivity|exact Hadmitted|exact Hmemory].
Qed.
Theorem contextual_value_control_step_preserves : forall iw scope cfg context base control memory active final,
  scope context -> check_execution_context iw context=Returned tt ->
  contextual_value_control_admitted iw scope cfg context base control -> memory_initialized_extension base memory ->
  step_thread iw cfg context control memory=Returned (active,final) ->
  contextual_value_control_admitted iw scope cfg context base active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base control memory active final Hscope Hcontext Hcontrol Hmemory Estep.
  assert (Hunfinished:control<>ThreadFinished).
  { intros E;subst control;unfold step_thread in Estep;rewrite Hcontext in Estep;discriminate. }
  destruct (contextual_value_control_step _ _ _ _ _ _ _ Hscope Hcontext Hcontrol Hmemory Hunfinished)
    as [next [next_memory [E [Hnext Hfinal]]]].
  rewrite Estep in E;inversion E;subst;auto.
Qed.
Theorem contextual_value_initial_control_admitted : forall iw scope cfg context base facts body env,
  contextual_value_tree iw scope ReturnExit facts [] body ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  contextual_value_control_admitted iw scope cfg context base (initial_thread_control body env).
Proof. intros;eapply ContextualValueControlRunning;[exact H|exact H0|constructor]. Qed.
