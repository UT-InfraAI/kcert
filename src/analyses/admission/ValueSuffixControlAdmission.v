(** * Residual typed admission up to an arbitrary executable suffix.
    A checked typed region supplies its result bindings. Saved loop and branch
    frames retain the same certificates used by contextual value admission.
    The suffix begins with derived result facts; its own safety is a separate
    phase obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.Wf_nat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission
  FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence ThreadRank.
From Kcert.Analyses Require Import admission.ExactExportFacts contextual.ContextualAliasStep memory.RankOneAccess admission.LoopAdmission admission.MappedLoopAdmission admission.AdmissionCertificate admission.ValueRegionAdmission contextual.ContextualAdmission contextual.ContextualAdmissionTree contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree admission.ConditionalAdmission.
Import ListNotations.
Open Scope Z_scope.
Record checked_value_suffix iw cfg context base := {
  suffix_types:list runtime_type;
  suffix_ids:list nat;
  suffix_region:structured_region;
  suffix_environment:runtime_environment;
  suffix_facts:admission_facts;
  suffix_result_facts:admission_facts;
  suffix_binding:admission_bind_typed suffix_facts suffix_ids suffix_types=Some suffix_result_facts;
  suffix_models:admission_environment_models iw cfg (execution_access_context context) base suffix_facts suffix_environment;
}.
Definition suffix_parent iw cfg context base (sink:checked_value_suffix iw cfg context base):region_resume:={|
  resume_exit:=ReturnExit;resume_types:=[];resume_results:=suffix_ids _ _ _ _ sink;
  resume_region:=suffix_region _ _ _ _ sink;resume_environment:=suffix_environment _ _ _ _ sink|}.
Definition suffix_value_parent expected types results following env :=
  {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}.
Definition suffix_value_frame expected types results following env induction arguments carried_types body next upper stride :=
  {|loop_parent:=suffix_value_parent expected types results following env;loop_induction:=induction;
    loop_arguments:=arguments;loop_types:=carried_types;loop_region:=body;loop_next_index:=next;loop_upper:=upper;loop_step:=stride|}.
Inductive suffix_value_continuation_admitted iw scope cfg context base (sink:checked_value_suffix iw cfg context base) :
    region_exit->list runtime_type->thread_continuation->Prop :=
  | SuffixValueContinuationTerminal :
      suffix_value_continuation_admitted iw scope cfg context base sink YieldExit (suffix_types _ _ _ _ sink)
        (ResumeBranch(suffix_parent _ _ _ _ sink)FinishThread)
  | SuffixValueContinuationTerminalLoop : forall induction arguments body geometry inductionfacts localfacts upper next,
      admission_bind (suffix_facts _ _ _ _ sink) induction
        (AdmissionIndex (geometry_lower geometry)(geometry_upper_bound geometry))=Some inductionfacts ->
      admission_bind_typed inductionfacts arguments (suffix_types _ _ _ _ sink)=Some localfacts ->
      contextual_value_tree iw scope YieldExit localfacts (suffix_types _ _ _ _ sink) body ->
      0<=geometry_lower geometry<=next ->0<=upper<=geometry_upper_bound geometry ->
      0<geometry_step geometry<scalar_half iw Index ->
      geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
      suffix_value_continuation_admitted iw scope cfg context base sink YieldExit (suffix_types _ _ _ _ sink)
        (ResumeLoop(suffix_value_frame ReturnExit [] (suffix_ids _ _ _ _ sink)(suffix_region _ _ _ _ sink)
          (suffix_environment _ _ _ _ sink)induction arguments (suffix_types _ _ _ _ sink)body next upper
          (geometry_step geometry))FinishThread)
  | SuffixValueContinuationLoop : forall expected types facts env following induction arguments results carried_types body
      geometry inductionfacts localfacts resultfacts upper next rest,
      admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts ->
      admission_bind_typed inductionfacts arguments carried_types=Some localfacts ->
      admission_bind_typed facts results carried_types=Some resultfacts ->
      contextual_value_tree iw scope YieldExit localfacts carried_types body ->
      contextual_value_tree iw scope expected resultfacts types following ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      0<=geometry_lower geometry<=next -> 0<=upper<=geometry_upper_bound geometry ->
      0<geometry_step geometry<scalar_half iw Index -> geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
      suffix_value_continuation_admitted iw scope cfg context base sink expected types rest ->
      suffix_value_continuation_admitted iw scope cfg context base sink YieldExit carried_types
        (ResumeLoop (suffix_value_frame expected types results following env induction arguments carried_types body next upper
          (geometry_step geometry)) rest)
  | SuffixValueContinuationBranch : forall expected types facts env following results branch_types resultfacts rest,
      admission_bind_typed facts results branch_types=Some resultfacts ->
      contextual_value_tree iw scope expected resultfacts types following ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      suffix_value_continuation_admitted iw scope cfg context base sink expected types rest ->
      suffix_value_continuation_admitted iw scope cfg context base sink YieldExit branch_types
        (ResumeBranch (suffix_value_parent expected types results following env) rest).
Inductive suffix_value_control_admitted iw scope cfg context base (sink:checked_value_suffix iw cfg context base) : thread_control->Prop :=
  | SuffixValueControlReady : forall local,
      admission_environment_models iw cfg (execution_access_context context) base (suffix_result_facts _ _ _ _ sink) local ->
      suffix_value_control_admitted iw scope cfg context base sink
        (ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink) local FinishThread)
  | SuffixValueControlRunning : forall expected facts types region env rest,
      contextual_value_tree iw scope expected facts types region ->
      admission_environment_models iw cfg (execution_access_context context) base facts env ->
      suffix_value_continuation_admitted iw scope cfg context base sink expected types rest ->
      suffix_value_control_admitted iw scope cfg context base sink (ThreadRunning expected types region env rest)
  | SuffixValueControlAlias : forall expected types facts env operands results branch_types following resultfacts rest,
      admission_runtime_operands_check facts operands branch_types=true->
      admission_copy_exports facts results facts operands=Some resultfacts->
      contextual_value_tree iw scope expected resultfacts types following->
      admission_environment_models iw cfg(execution_access_context context)base facts env->
      suffix_value_continuation_admitted iw scope cfg context base sink expected types rest->
      suffix_value_control_admitted iw scope cfg context base sink
       (ThreadRunning YieldExit branch_types(RegionEnd YieldExit operands)env
        (ResumeBranch(suffix_value_parent expected types results following env)rest)).

Theorem suffix_value_resume_parent_admitted : forall iw scope cfg context base sink expected types facts env following results
    carried_types resultfacts rest values,
  admission_bind_typed facts results carried_types=Some resultfacts ->
  contextual_value_tree iw scope expected resultfacts types following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  suffix_value_continuation_admitted iw scope cfg context base sink expected types rest ->
  Forall2 (defined_runtime_value iw) carried_types values ->
  exists active,resume_parent (suffix_value_parent expected types results following env) rest values=Returned active /\
    suffix_value_control_admitted iw scope cfg context base sink active.
Proof.
  intros iw scope cfg context base sink expected types facts env following results carried_types resultfacts rest values
    Eresults Hfollowing Henv Hrest Hvalues.
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hvalues Henv) as [local [Elocal Hlocal]].
  exists (ThreadRunning expected types following local rest);split.
  - unfold resume_parent;cbn [suffix_value_parent resume_environment resume_results];rewrite Elocal;reflexivity.
  - eapply SuffixValueControlRunning;eassumption.
Qed.

Theorem suffix_value_enter_terminal_loop_admitted : forall iw scope cfg context base sink induction arguments body
    geometry inductionfacts localfacts upper index values,
  admission_bind (suffix_facts _ _ _ _ sink) induction
    (AdmissionIndex(geometry_lower geometry)(geometry_upper_bound geometry))=Some inductionfacts ->
  admission_bind_typed inductionfacts arguments(suffix_types _ _ _ _ sink)=Some localfacts ->
  contextual_value_tree iw scope YieldExit localfacts(suffix_types _ _ _ _ sink)body ->
  0<=geometry_lower geometry<=index ->0<=upper<=geometry_upper_bound geometry ->
  0<geometry_step geometry<scalar_half iw Index ->
  geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
  Forall2(defined_runtime_value iw)(suffix_types _ _ _ _ sink)values ->
  exists active,enter_loop iw(suffix_parent _ _ _ _ sink)induction arguments(suffix_types _ _ _ _ sink)body
    index upper(geometry_step geometry)values FinishThread=Returned active /\
    suffix_value_control_admitted iw scope cfg context base sink active.
Proof.
  intros iw scope cfg context base sink induction arguments body geometry inductionfacts localfacts upper index values
    Induction Arguments Body BoundIndex Upper Step Last Values.
  pose proof(defined_runtime_arguments_checked _ _ _ Values)as Checked.
  destruct(index<?upper)eqn:Active.
  - apply Z.ltb_lt in Active.
    assert(Range:signed_index_range iw(index+geometry_step geometry))by(unfold signed_index_range;lia).
    assert(Valid:value_well_formed iw(Bits Index index)).
    { unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
    assert(Binding:admission_binding_models iw cfg(execution_access_context context)base
      (AdmissionIndex(geometry_lower geometry)(geometry_upper_bound geometry))
      (ScalarBinding(make_bits iw Index index))).
    { exists index;unfold make_bits;rewrite normalize_bits_small by exact Valid;split;[reflexivity|];split;[exact Valid|lia]. }
    destruct(admission_bind_sound _ _ _ _ _ _ _ _ _ _ Induction(suffix_models _ _ _ _ sink)Binding)
      as [withindex[WithIndex IndexModels]].
    destruct(admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Arguments Values IndexModels)
      as [local[Local LocalModels]].
    exists(ThreadRunning YieldExit(suffix_types _ _ _ _ sink)body local
      (ResumeLoop(suffix_value_frame ReturnExit [] (suffix_ids _ _ _ _ sink)(suffix_region _ _ _ _ sink)
        (suffix_environment _ _ _ _ sink)induction arguments(suffix_types _ _ _ _ sink)body
        (index+geometry_step geometry)upper(geometry_step geometry))FinishThread));split.
    + unfold enter_loop;rewrite Checked,(proj2(Z.ltb_lt _ _)Active),(proj2(signed_index_rangeb_spec _ _)Range).
      cbn [suffix_parent resume_environment bind_runtime_values];rewrite WithIndex;cbn [bind_execution];rewrite Local;reflexivity.
    + eapply SuffixValueControlRunning;[exact Body|exact LocalModels|].
      eapply SuffixValueContinuationTerminalLoop;try eassumption;lia.
  - apply Z.ltb_ge in Active.
    destruct(admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _(suffix_binding _ _ _ _ sink)Values(suffix_models _ _ _ _ sink))
      as [local[Local LocalModels]].
    exists(ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread);split.
    + unfold enter_loop;rewrite Checked,(proj2(Z.ltb_ge _ _)Active);unfold resume_parent,suffix_parent;
        cbn [resume_environment resume_results];rewrite Local;reflexivity.
    + apply SuffixValueControlReady;exact LocalModels.
Qed.

Theorem suffix_value_enter_loop_admitted : forall iw scope cfg context base sink expected types facts env following induction
    arguments results carried_types body geometry inductionfacts localfacts resultfacts upper index rest values,
  admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts ->
  admission_bind_typed inductionfacts arguments carried_types=Some localfacts ->
  admission_bind_typed facts results carried_types=Some resultfacts ->
  contextual_value_tree iw scope YieldExit localfacts carried_types body ->
  contextual_value_tree iw scope expected resultfacts types following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  0<=geometry_lower geometry<=index -> 0<=upper<=geometry_upper_bound geometry ->
  0<geometry_step geometry<scalar_half iw Index -> geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
  suffix_value_continuation_admitted iw scope cfg context base sink expected types rest ->
  Forall2 (defined_runtime_value iw) carried_types values ->
  exists active,enter_loop iw (suffix_value_parent expected types results following env) induction arguments carried_types body
    index upper (geometry_step geometry) values rest=Returned active /\
    suffix_value_control_admitted iw scope cfg context base sink active.
Proof.
  intros iw scope cfg context base sink expected types facts env following induction arguments results carried_types body geometry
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
      (ResumeLoop (suffix_value_frame expected types results following env induction arguments carried_types body
        (index+geometry_step geometry) upper (geometry_step geometry)) rest));split.
    + unfold enter_loop;rewrite Htypes,(proj2 (Z.ltb_lt _ _) Eactive),(proj2 (signed_index_rangeb_spec _ _) Hrange).
      cbn [suffix_value_parent resume_environment bind_runtime_values];rewrite Eindex;cbn [bind_execution];rewrite Elocal;reflexivity.
    + eapply SuffixValueControlRunning;[exact Hbody|exact Hlocal|].
      eapply SuffixValueContinuationLoop;try eassumption;lia.
  - apply Z.ltb_ge in Eactive.
    destruct (suffix_value_resume_parent_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eresults Hfollowing Henv Hrest Hvalues)
      as [active [Eparent Hactive]].
    exists active;split;[unfold enter_loop;rewrite Htypes,(proj2 (Z.ltb_ge _ _) Eactive);exact Eparent|exact Hactive].
Qed.

Theorem suffix_value_primitive_control_step : forall iw scope cfg context base sink expected facts types instruction following
    (checked:contextual_instruction_admission iw scope facts instruction) env rest memory,
  primitive_instruction instruction=true -> scope context -> check_execution_context iw context=Returned tt ->
  contextual_value_tree iw scope expected (contextual_instruction_next _ _ _ _ checked) types following ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  suffix_value_continuation_admitted iw scope cfg context base sink expected types rest -> memory_initialized_extension base memory ->
  exists active final,step_thread iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (active,final) /\
    suffix_value_control_admitted iw scope cfg context base sink active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base sink expected facts types instruction following checked env rest memory Hprimitive Hscope Hcontext Hfollowing Henv Hrest Hmemory.
  destruct (contextual_primitive_step_total _ _ _ _ checked _ _ _ _ _ Hprimitive Hscope Hcontext Henv Hmemory)
    as [local [final [E [Hlocal Hfinal]]]].
  exists (ThreadRunning expected types following local rest),final;split.
  - rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),E;reflexivity.
  - split;[eapply SuffixValueControlRunning;eassumption|exact Hfinal].
Qed.

Theorem suffix_value_control_step : forall iw scope cfg context base sink control memory,
  scope context -> check_execution_context iw context=Returned tt ->
  suffix_value_control_admitted iw scope cfg context base sink control ->
  memory_initialized_extension base memory -> (forall local,control<>ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink) local FinishThread) ->
  exists active final,step_thread iw cfg context control memory=Returned (active,final) /\
    suffix_value_control_admitted iw scope cfg context base sink active /\ memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base sink control memory Hscope Hcontext Hadmitted Hmemory Hunfinished.
  destruct Hadmitted as [local Models|expected facts types region env rest Htree Henv Hrest|
    expected types facts env operands results branch_types following resultfacts rest Typed Copy Following Models Rest].
  3:{ destruct(exact_alias_yield_actual_step iw cfg context base facts env operands results branch_types resultfacts expected types following rest memory Hcontext Typed Copy Models)
      as[local[Step Local]].
      exists(ThreadRunning expected types following local rest),memory;split;[exact Step|].
      split;[eapply SuffixValueControlRunning;eassumption|exact Hmemory]. }
  { exfalso;apply(Hunfinished local);reflexivity. }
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
    destruct Hrest as [|terminal_induction terminal_arguments terminal_body terminal_geometry terminal_inductionfacts terminal_localfacts terminal_upper terminal_next
      TerminalInduction TerminalArguments TerminalBody TerminalNext TerminalUpper TerminalStep TerminalLast|parent_expected parent_types parentfacts parentenv following induction arguments results carried_types body
      geometry inductionfacts localfacts resultfacts upper next rest Einduction Earguments Eresults Hbody Hfollowing Hparent
      Hnext Hupper Hstep Hlast Hrest|
      parent_expected parent_types parentfacts parentenv following results branch_types resultfacts rest Eresults Hfollowing Hparent Hrest].
    + destruct(admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _
        (suffix_binding _ _ _ _ sink) Hvalues (suffix_models _ _ _ _ sink)) as [local[Binding Models]].
      exists (ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink) local FinishThread),memory;split.
      * unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit,Evalues;cbn [bind_execution].
        rewrite Htypes;cbn [resume_continuation];unfold resume_parent,suffix_parent;
          cbn [resume_environment resume_results resume_exit resume_types resume_region];rewrite Binding;reflexivity.
      * split;[constructor;exact Models|exact Hmemory].
    + destruct(suffix_value_enter_terminal_loop_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        TerminalInduction TerminalArguments TerminalBody TerminalNext TerminalUpper TerminalStep TerminalLast Hvalues)
        as [active[Enter DescriptorChecked]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit,Evalues;cbn [bind_execution];rewrite Htypes.
      cbn [resume_continuation suffix_value_frame loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index loop_upper loop_step].
      change(bind_execution(enter_loop iw(suffix_parent _ _ _ _ sink)terminal_induction terminal_arguments
        (suffix_types _ _ _ _ sink)terminal_body terminal_next terminal_upper(geometry_step terminal_geometry)values FinishThread)
        (fun active=>Returned(active,memory))=Returned(active,memory)).
      rewrite Enter;reflexivity.
    + destruct (suffix_value_enter_loop_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Einduction Earguments Eresults Hbody Hfollowing Hparent Hnext Hupper Hstep Hlast Hrest Hvalues)
        as [active [Eenter Hactive]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit,Evalues;cbn [bind_execution];rewrite Htypes.
      cbn [resume_continuation suffix_value_frame loop_parent loop_induction loop_arguments loop_types
        loop_region loop_next_index loop_upper loop_step];rewrite Eenter;reflexivity.
    + destruct (suffix_value_resume_parent_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eresults Hfollowing Hparent Hrest Hvalues)
        as [active [Eparent Hactive]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit,Evalues;cbn [bind_execution];rewrite Htypes.
      cbn [resume_continuation];rewrite Eparent;reflexivity.
  - eapply suffix_value_primitive_control_step;eassumption.
  - destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
      as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
        [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
    destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
    destruct (suffix_value_enter_loop_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Einduction Earguments Eresults Hbody Hfollowing Henv Hlower Hupper Hstep Hlast Hrest Hvalues)
      as [active [Eenter Hactive]].
    exists active,memory;split;[|auto].
    unfold step_thread;rewrite Hcontext;cbn [bind_execution].
    unfold lookup_scalar;rewrite Elower;cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;
      cbn [bind_execution];rewrite Evalues;cbn [bind_execution].
    unfold begin_loop;cbn [suffix_value_parent resume_results].
    rewrite (admission_bind_typed_length _ _ _ _ Earguments),(admission_bind_typed_length _ _ _ _ Eresults),Nat.eqb_refl;cbn [andb].
    assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
      [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
    { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) Hlowerbits),
        (proj2 (value_wfb_spec _ _) Hupperbits),(proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
    rewrite Harguments,(defined_runtime_arguments_checked _ _ _ Hvalues);cbn [andb].
    rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
      (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),(proj2 (Z.ltb_lt _ _) (proj1 Hstep)).
    change (bind_execution (enter_loop iw (suffix_value_parent expected types results following env) induction arguments
      carried_types body actual_lower actual_upper (geometry_step geometry) values rest)
      (fun active=>Returned (active,memory))=Returned (active,memory));rewrite Eenter;reflexivity.
  - destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
      as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
        [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
    destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
    destruct (suffix_value_resume_parent_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eresults Hfollowing Henv Hrest Hvalues)
      as [active [Eparent Hactive]].
    exists active,memory;split;[|auto].
    unfold step_thread;rewrite Hcontext;cbn [bind_execution].
    unfold lookup_scalar;rewrite Elower;cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;
      cbn [bind_execution];rewrite Evalues;cbn [bind_execution].
    unfold begin_loop;cbn [suffix_value_parent resume_results].
    rewrite Harity,(admission_bind_typed_length _ _ _ _ Eresults),Nat.eqb_refl;cbn [andb].
    assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
      [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
    { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) Hlowerbits),
        (proj2 (value_wfb_spec _ _) Hupperbits),(proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
    rewrite Harguments,(defined_runtime_arguments_checked _ _ _ Hvalues);cbn [andb].
    rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
      (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),(proj2 (Z.ltb_lt _ _) (proj1 Hstep)).
    change (bind_execution (enter_loop iw (suffix_value_parent expected types results following env) induction arguments
      carried_types body actual_lower actual_upper (geometry_step geometry) values rest)
      (fun active=>Returned (active,memory))=Returned (active,memory)).
    rewrite enter_loop_zero_iterations;[rewrite Eparent;reflexivity|apply defined_runtime_arguments_checked;exact Hvalues|lia].
  - destruct (admitted_boolean_lookup iw cfg (execution_access_context context) base facts env condition Hcondition Henv)
      as [bits [Econdition Hbits]].
    exists (ThreadRunning YieldExit branch_types (if bits=?0 then no else yes) env
      (ResumeBranch (suffix_value_parent expected types results following env) rest)),memory;split.
    + unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Econdition;cbn [bind_execution].
      unfold begin_branch;rewrite Hbits;reflexivity.
    + split;[|exact Hmemory].
      eapply SuffixValueControlRunning with (facts:=facts);[destruct (bits=?0);assumption|exact Henv|].
      eapply SuffixValueContinuationBranch;eassumption.
  - destruct(admitted_boolean_lookup _ _ _ _ _ _ _ Hcondition Henv)as[bits[Condition Bits]].
    exists(ThreadRunning YieldExit branch_types(RegionEnd YieldExit operands)env
      (ResumeBranch(suffix_value_parent expected types results following env)rest)),memory;split.
    + unfold step_thread;rewrite Hcontext;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
      unfold begin_branch;rewrite Bits;destruct(bits=?0)%Z;reflexivity.
    + split;[eapply SuffixValueControlAlias;eassumption|exact Hmemory].

Qed.

Lemma suffix_value_continuation_not_finish : forall iw scope cfg context base sink expected types rest,
  suffix_value_continuation_admitted iw scope cfg context base sink expected types rest ->rest<>FinishThread.
Proof. intros iw scope cfg context base sink expected types rest H;destruct H;discriminate. Qed.
Lemma suffix_value_continuation_positive : forall iw scope cfg context base sink expected types rest,
  suffix_value_continuation_admitted iw scope cfg context base sink expected types rest ->continuation_positive rest.
Proof.
  intros iw scope cfg context base sink expected types rest H;induction H.
  - exact I.
  - cbn [continuation_positive suffix_value_frame loop_step];split;[lia|exact I].
  - cbn [continuation_positive suffix_value_frame loop_step];split;[lia|exact IHsuffix_value_continuation_admitted].
  - cbn [continuation_positive];exact IHsuffix_value_continuation_admitted.
Qed.
Lemma suffix_value_control_positive : forall iw scope cfg context base sink control,
  suffix_value_control_admitted iw scope cfg context base sink control ->control_positive control.
Proof.
  intros iw scope cfg context base sink control H;destruct H;[exact I| |].
  all:cbn[control_positive continuation_positive];eapply suffix_value_continuation_positive;eassumption.
Qed.
Theorem suffix_value_control_total : forall iw scope cfg context base sink control memory,
  scope context ->check_execution_context iw context=Returned tt ->
  suffix_value_control_admitted iw scope cfg context base sink control ->memory_initialized_extension base memory ->
  exists local final,
    thread_execution iw cfg context control memory
      (ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink) local FinishThread)final /\
    admission_environment_models iw cfg(execution_access_context context)base(suffix_result_facts _ _ _ _ sink)local /\
    memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base sink control memory Scope Context DescriptorChecked Extension.
  assert(Total:forall bound control memory,thread_variant iw control=bound ->
    suffix_value_control_admitted iw scope cfg context base sink control ->memory_initialized_extension base memory ->
    exists local final,thread_execution iw cfg context control memory
      (ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread)final /\
      admission_environment_models iw cfg(execution_access_context context)base(suffix_result_facts _ _ _ _ sink)local /\
      memory_initialized_extension base final).
  { intro bound;induction bound using lt_wf_ind;intros current state Rank Checked Initialized.
    destruct Checked as [local Models|expected facts types region env rest Tree Models Rest|
     expected types facts env operands results branch_types following resultfacts rest Typed Copy Following Models Rest].
    - exists local,state;split;[constructor|auto].
    - assert(NotReady:forall local,ThreadRunning expected types region env rest<>
        ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread).
      { intros local E;inversion E;subst;exfalso;eapply suffix_value_continuation_not_finish;[exact Rest|reflexivity]. }
      assert(Active:suffix_value_control_admitted iw scope cfg context base sink
        (ThreadRunning expected types region env rest))by(econstructor;eassumption).
      destruct(suffix_value_control_step _ _ _ _ _ _ _ _ Scope Context Active Initialized NotReady)
        as [next[nextmemory[Step[Next NextMemory]]]].
      pose proof(step_thread_variant_decreases _ _ _ _ _ _ _
        (suffix_value_control_positive _ _ _ _ _ _ _ Active)Step)as Drop;rewrite Rank in Drop.
      destruct(H(thread_variant iw next)Drop next nextmemory eq_refl Next NextMemory)
        as [local[final[Execution[FinalModels FinalInitialized]]]].
      exists local,final;split;[econstructor;eassumption|auto].
    - assert(Active:suffix_value_control_admitted iw scope cfg context base sink
       (ThreadRunning YieldExit branch_types(RegionEnd YieldExit operands)env
        (ResumeBranch(suffix_value_parent expected types results following env)rest)))
       by(eapply SuffixValueControlAlias;eassumption).
      destruct(suffix_value_control_step _ _ _ _ _ _ _ _ Scope Context Active Initialized ltac:(intros local Equal;discriminate))
       as[next[nextmemory[Step[Next NextMemory]]]].
      pose proof(step_thread_variant_decreases _ _ _ _ _ _ _
       (suffix_value_control_positive _ _ _ _ _ _ _ Active)Step)as Drop;rewrite Rank in Drop.
      destruct(H(thread_variant iw next)Drop next nextmemory eq_refl Next NextMemory)
       as[local[final[Execution[FinalModels FinalInitialized]]]].
      exists local,final;split;[econstructor;eassumption|auto]. }
  eapply Total;[reflexivity|exact DescriptorChecked|exact Extension].
Qed.
Theorem suffix_value_control_step_preserves : forall iw scope cfg context base sink control memory active final,
  scope context ->check_execution_context iw context=Returned tt ->
  suffix_value_control_admitted iw scope cfg context base sink control ->memory_initialized_extension base memory ->
  (forall local,control<>ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread) ->
  step_thread iw cfg context control memory=Returned(active,final) ->
  suffix_value_control_admitted iw scope cfg context base sink active /\memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base sink control memory active final Scope Context Checked Initialized NotReady Step.
  destruct(suffix_value_control_step _ _ _ _ _ _ _ _ Scope Context Checked Initialized NotReady)
    as [next[nextmemory[Actual[Next NextMemory]]]].
  rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
