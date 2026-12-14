(** * Residual admission for sequential mapped thread controls.
    Primitive steps retain admission facts. Saved loop continuations retain
    the parent facts and the checked body, under shared memory extension. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.MappedLoopAdmission admission.LaunchAdmission admission.ProgramAdmission admission.MappedProgramAdmission admission.IndexQuotientAdmission admission.IndexSequenceAdmission.
Import ListNotations.
Open Scope Z_scope.

Inductive mapped_control_admitted iw cfg context shape base : thread_control -> Prop :=
  | MappedControlFinished : mapped_control_admitted iw cfg context shape base ThreadFinished
  | MappedControlTop : forall facts region env allow_loop budget next,
      check_mapped_program_sequence iw shape ReturnExit facts allow_loop region=Some (budget,next) ->
      admission_environment_models iw cfg (physical_access_context context) base facts env ->
      mapped_control_admitted iw cfg context shape base
        (ThreadRunning ReturnExit [] region env FinishThread)
  | MappedControlBody : forall facts env following induction body geometry upper index
      localfacts suffix outfacts local budget next,
      check_loop_body iw facts induction body geometry=true ->
      admission_environment_models iw cfg (physical_access_context context) base facts env ->
      check_mapped_program_sequence iw shape ReturnExit facts true following=Some (budget,next) ->
      0<=geometry_lower geometry<=index -> index<upper ->
      0<=upper<=geometry_upper_bound geometry ->
      0<geometry_step geometry<scalar_half iw Index ->
      geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
      check_index_admission_sequence iw YieldExit localfacts suffix=Some outfacts ->
      admission_environment_models iw cfg (physical_access_context context) base localfacts local ->
      mapped_control_admitted iw cfg context shape base
        (ThreadRunning YieldExit [] suffix local
          (ResumeLoop {|loop_parent:={|resume_exit:=ReturnExit;resume_types:=[];resume_results:=[];
               resume_region:=following;resume_environment:=env|};
            loop_induction:=induction;loop_arguments:=[];loop_types:=[];loop_region:=body;
            loop_next_index:=index+geometry_step geometry;loop_upper:=upper;loop_step:=geometry_step geometry|}
            FinishThread)).

Lemma mapped_enter_loop_admitted : forall iw cfg context shape base facts env following induction body geometry
    upper index budget next,
  check_loop_body iw facts induction body geometry=true ->
  admission_environment_models iw cfg (physical_access_context context) base facts env ->
  check_mapped_program_sequence iw shape ReturnExit facts true following=Some (budget,next) ->
  0<=geometry_lower geometry<=index ->
  0<=upper<=geometry_upper_bound geometry ->
  0<geometry_step geometry<scalar_half iw Index ->
  geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index ->
  exists active,
    enter_loop iw {|resume_exit:=ReturnExit;resume_types:=[];resume_results:=[];
      resume_region:=following;resume_environment:=env|} induction [] [] body index upper
      (geometry_step geometry) [] FinishThread=Returned active /\
    mapped_control_admitted iw cfg context shape base active.
Proof.
  intros iw cfg context shape base facts env following induction body geometry upper index budget next
    Hbody Henv Hfollowing Hindex Hupper Hstep Hlast.
  destruct (index <? upper) eqn:Eactive.
  - apply Z.ltb_lt in Eactive.
    assert (Hrange:signed_index_range iw (index+geometry_step geometry)).
    { unfold signed_index_range;lia. }
    assert (Hvalid:value_well_formed iw (Bits Index index)).
    { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
    destruct (checked_loop_body_certificate _ _ _ _ _ Hbody ltac:(lia))
      as [localfacts [outfacts [Ebind Ebody]]].
    assert (Hbinding:admission_binding_models iw cfg (physical_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
      (ScalarBinding (make_bits iw Index index))).
    { exists index;unfold make_bits;rewrite (normalize_bits_small _ _ _ Hvalid).
      split;[reflexivity|];split;[exact Hvalid|lia]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Ebind Henv Hbinding) as [local [Elocal Hlocal]].
    eexists;split.
    + unfold enter_loop;cbn [runtime_arguments_check];rewrite (proj2 (Z.ltb_lt _ _) Eactive),
        (proj2 (signed_index_rangeb_spec _ _) Hrange).
      cbn [resume_environment bind_runtime_values];rewrite Elocal;reflexivity.
    + eapply MappedControlBody;eassumption.
  - apply Z.ltb_ge in Eactive.
    exists (ThreadRunning ReturnExit [] following env FinishThread);split.
    + unfold enter_loop;cbn [runtime_arguments_check];rewrite (proj2 (Z.ltb_ge _ _) Eactive);reflexivity.
    + eapply MappedControlTop;[exact Hfollowing|exact Henv].
Qed.



Lemma launch_admitted_primitive : forall iw shape facts instruction next,
  check_launch_admission_instruction iw shape facts instruction=Some next ->
  primitive_instruction instruction=true.
Proof.
  intros;destruct instruction;try reflexivity;
    cbn [check_launch_admission_instruction generated_index_rule check_admission_instruction] in H;discriminate.
Qed.
Lemma straight_admitted_primitive : forall iw facts instruction next,
  check_index_admission_instruction iw facts instruction=Some next -> primitive_instruction instruction=true.
Proof.
  intros;destruct instruction;try reflexivity;
    cbn [check_index_admission_instruction generated_bounded_index_rule
      generated_index_quotient_rule check_admission_instruction] in H;discriminate.
Qed.

Theorem mapped_control_step : forall iw cfg limits context shape base control memory,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  mapped_control_admitted iw cfg context shape base control ->
  memory_initialized_extension base memory -> control<>ThreadFinished ->
  exists active final,
    step_thread iw cfg (PhysicalContext limits context) control memory=Returned (active,final) /\
    mapped_control_admitted iw cfg context shape base active /\ memory_initialized_extension base final.
Proof.
  intros iw cfg limits context shape base control memory Hcontext Hshape Hadmitted Hmemory Hunfinished.
  destruct Hadmitted as [|facts region env allow_loop budget next E Henv|
    facts env following induction body geometry upper index localfacts suffix outfacts local budget next
    Hbody Henv Hfollowing Hindex Hactive Hupper Hstep Hlast Esequence Hlocal].
  - contradiction.
  - destruct region as [kind ids|instruction following].
    + destruct ids;cbn [check_mapped_program_sequence] in E;[|discriminate].
      destruct (exit_eqb kind ReturnExit) eqn:Eexit;[|discriminate].
      exists ThreadFinished,memory;split.
      * unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit;reflexivity.
      * split;[constructor|exact Hmemory].
    + assert (Hordinary:forall middle rest,
        check_launch_admission_instruction iw shape facts instruction=Some middle ->
        check_mapped_program_sequence iw shape ReturnExit middle allow_loop following=Some (rest,next) ->
        exists active final,
          step_thread iw cfg (PhysicalContext limits context)
            (ThreadRunning ReturnExit [] (RegionDo instruction following) env FinishThread) memory=Returned (active,final) /\
          mapped_control_admitted iw cfg context shape base active /\ memory_initialized_extension base final).
      { intros middle rest Einstruction Efollowing.
        destruct (launch_admission_instruction_total iw cfg limits context shape 0 no_nested_runner
          base facts env memory instruction middle Hcontext Hshape Einstruction Henv Hmemory)
          as [after [state [Estep [Hafter Hstate]]]].
        exists (ThreadRunning ReturnExit [] following after FinishThread),state;split.
        - rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner
            (launch_admitted_primitive _ _ _ _ _ Einstruction) Hcontext),Estep;reflexivity.
        - split;[eapply MappedControlTop;eassumption|exact Hstate]. }
      destruct instruction as [result operation operands|result view indices|view value indices|
        result view dimension|result source ty|result source offsets sizes steps ty|
        result operation operands|operation operands|condition results types yes no|
        lower upper step induction arguments initial results types body|result operation operands|name];
        cbn [check_mapped_program_sequence] in E;
        try (match type of E with
          | context[check_launch_admission_instruction ?width ?launch ?before ?primitive]=>
              destruct (check_launch_admission_instruction width launch before primitive) as [middle|] eqn:Einstruction
          end;[|discriminate];
          destruct (check_mapped_program_sequence iw shape ReturnExit middle allow_loop following) as [[rest finalfacts]|] eqn:Efollowing;[|discriminate];
          inversion E;subst budget finalfacts;eapply Hordinary;eassumption || reflexivity).
      destruct arguments,initial,results,types;try discriminate.
      destruct allow_loop;[|discriminate].
      destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|discriminate].
      destruct (check_mapped_loop_geometry iw facts lower upper step geometry && check_loop_body iw facts induction body geometry)
        eqn:Echecks;[|discriminate].
      destruct (check_mapped_program_sequence iw shape ReturnExit facts true following) as [[rest finalfacts]|]
        eqn:Efollowing;[|discriminate].
      inversion E;subst budget finalfacts;apply Bool.andb_true_iff in Echecks as [Hgeometry Hbody].
      destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
        as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
          [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
      destruct (mapped_enter_loop_admitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbody Henv Efollowing
        Hlower Hupper Hstep Hlast) as [active [Eenter Hactive]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution].
      unfold lookup_scalar;rewrite Elower;cbn [bind_execution];rewrite Eupper;cbn [bind_execution];
        rewrite Estep;cbn [bind_execution lookup_bindings].
      unfold begin_loop;cbn [length Nat.eqb andb runtime_arguments_check].
      assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
        [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
      { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) Hlowerbits),
          (proj2 (value_wfb_spec _ _) Hupperbits),(proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
      rewrite Harguments;cbn [andb].
      rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),
        (signed_nonnegative_index iw actual_upper ltac:(lia)),
        (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),
        (proj2 (Z.ltb_lt _ _) (proj1 Hstep)).
      rewrite Eenter;reflexivity.
  - destruct suffix as [kind ids|instruction following_body].
    + destruct ids;cbn [check_index_admission_sequence] in Esequence;[|discriminate].
      destruct (exit_eqb kind YieldExit) eqn:Eexit;[|discriminate].
      destruct (mapped_enter_loop_admitted iw cfg context shape base facts env following induction body geometry
        upper (index+geometry_step geometry) budget next Hbody Henv Hfollowing
        ltac:(lia) Hupper Hstep Hlast) as [active [Eenter Hnext]].
      exists active,memory;split;[|auto].
      unfold step_thread;rewrite Hcontext;cbn [bind_execution];rewrite Eexit.
      cbn [bind_execution lookup_bindings runtime_arguments_check resume_continuation loop_parent loop_induction loop_arguments
        loop_types loop_region loop_next_index loop_upper loop_step].
      rewrite Eenter;reflexivity.
    + cbn [check_index_admission_sequence] in Esequence.
      destruct (check_index_admission_instruction iw localfacts instruction) as [middle|] eqn:Einstruction;[|discriminate].
      destruct (index_admission_instruction_total iw cfg (PhysicalContext limits context) 0 no_nested_runner
        localfacts instruction middle base local memory Hcontext Einstruction Hlocal Hmemory)
        as [after [state [Estep [Hafter Hstate]]]].
      eexists;exists state;split.
      * rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner
          (straight_admitted_primitive _ _ _ _ Einstruction) Hcontext),Estep;reflexivity.
      * split;[eapply MappedControlBody;eassumption|exact Hstate].
Qed.

Theorem mapped_control_step_preserves : forall iw cfg limits context shape base control memory active final,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  mapped_control_admitted iw cfg context shape base control -> memory_initialized_extension base memory ->
  step_thread iw cfg (PhysicalContext limits context) control memory=Returned (active,final) ->
  mapped_control_admitted iw cfg context shape base active /\ memory_initialized_extension base final.
Proof.
  intros iw cfg limits context shape base control memory active final Hcontext Hshape Hcontrol Hmemory Estep.
  assert (Hunfinished:control<>ThreadFinished).
  { intros E;subst control;unfold step_thread in Estep;rewrite Hcontext in Estep;discriminate. }
  destruct (mapped_control_step _ _ _ _ _ _ _ _ Hcontext Hshape Hcontrol Hmemory Hunfinished)
    as [next [state [Enext Hnext]]].
  rewrite Estep in Enext;inversion Enext;subst;exact Hnext.
Qed.
