(** * Recover actual admitted loop values before a saved following region.
    These laws retain the existing flat-loop admission relation.
    The entry equation also supports arbitrary saved continuations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import admission.LoopAdmission admission.ProgramAdmission admission.MappedLoopAdmission admission.MappedProgramAdmission admission.MappedControlAdmission execution.IterationControl correspondence.SerialIterationContinuation memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Theorem admitted_void_loop_continuation_values : forall iw cfg context shape base lower upper step induction body following env rest,
  mapped_control_admitted iw cfg context shape base
    (ThreadRunning ReturnExit [] (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env rest) ->
  exists actual_lower actual_upper stride,
    env lower=Some (ScalarBinding (Bits Index actual_lower)) /\
    env upper=Some (ScalarBinding (Bits Index actual_upper)) /\
    env step=Some (ScalarBinding (Bits Index stride)) /\
    0<=actual_lower<scalar_half iw Index /\ 0<=actual_upper<scalar_half iw Index /\
    0<stride<scalar_half iw Index /\ actual_upper+stride<=scalar_half iw Index.
Proof.
  intros iw cfg context shape base lower upper step induction body following env rest Hcontrol.
  inversion Hcontrol as [|facts ffacts region local allow budget next E Henv Hff|];subst.
  cbn [check_mapped_program_sequence_ext] in E;destruct allow;[|discriminate].
  destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|discriminate].
  destruct (check_mapped_loop_geometry iw facts lower upper step geometry && check_loop_body_with_floats iw facts ffacts induction body geometry)
    eqn:Echecks;[|discriminate].
  apply Bool.andb_true_iff in Echecks as [Hgeometry Hbody].
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
      [Hlower [Hlowerbound [Hupper [Hstride Hlast]]]]]]]]]]]].
  exists actual_lower,actual_upper,(geometry_step geometry);repeat split;try assumption;lia.
Qed.

Theorem admitted_void_loop_continuation_bounds : forall iw cfg context shape base lower upper step induction body following env rest
    actual_lower actual_upper stride,
  mapped_control_admitted iw cfg context shape base
    (ThreadRunning ReturnExit [] (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env rest) ->
  env lower=Some (ScalarBinding (Bits Index actual_lower)) -> env upper=Some (ScalarBinding (Bits Index actual_upper)) ->
  env step=Some (ScalarBinding (Bits Index stride)) ->
  0<=actual_lower<scalar_half iw Index /\ 0<=actual_upper<scalar_half iw Index /\
  0<stride<scalar_half iw Index /\ actual_upper+stride<=scalar_half iw Index.
Proof.
  intros iw cfg context shape base lower upper step induction body following env rest actual_lower actual_upper stride
    Hcontrol Hlower Hupper Hstride.
  destruct (admitted_void_loop_continuation_values _ _ _ _ _ _ _ _ _ _ _ _ _ Hcontrol)
    as [low [high [delta [Elower [Eupper [Estep Hbounds]]]]]].
  rewrite Hlower in Elower;inversion Elower;subst low.
  rewrite Hupper in Eupper;inversion Eupper;subst high.
  rewrite Hstride in Estep;inversion Estep;subst delta;exact Hbounds.
Qed.

Theorem admitted_void_loop_continuation_bound_value : forall iw cfg context shape base lower upper step induction body following env rest stride,
  mapped_control_admitted iw cfg context shape base
    (ThreadRunning ReturnExit [] (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env rest) ->
  env step=Some (ScalarBinding (Bits Index stride)) ->
  exists actual_lower actual_upper,
    env lower=Some (ScalarBinding (Bits Index actual_lower)) /\ env upper=Some (ScalarBinding (Bits Index actual_upper)) /\
    0<=actual_lower<scalar_half iw Index /\ 0<=actual_upper<scalar_half iw Index /\
    0<stride<scalar_half iw Index /\ actual_upper+stride<=scalar_half iw Index.
Proof.
  intros iw cfg context shape base lower upper step induction body following env rest stride Hcontrol Hstride.
  destruct (admitted_void_loop_continuation_values _ _ _ _ _ _ _ _ _ _ _ _ _ Hcontrol)
    as [low [high [delta [Elower [Eupper [Estep Hbounds]]]]]].
  rewrite Hstride in Estep;inversion Estep;subst delta.
  exists low,high;split;[exact Elower|];split;[exact Eupper|exact Hbounds].
Qed.

Theorem void_loop_continuation_step_entry : forall iw cfg context lower upper step induction body following env rest memory index bound stride,
  check_execution_context iw context=Returned tt ->
  env lower=Some (ScalarBinding (Bits Index index)) -> env upper=Some (ScalarBinding (Bits Index bound)) ->
  env step=Some (ScalarBinding (Bits Index stride)) ->
  0<=index<scalar_half iw Index -> 0<=bound<scalar_half iw Index -> 0<stride<scalar_half iw Index ->
  step_thread iw cfg context
    (ThreadRunning ReturnExit [] (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) env rest) memory=
    bind_execution (enter_loop iw (iteration_parent_continuation env following) induction [] [] body index bound stride [] rest)
      (fun control=>Returned (control,memory)).
Proof.
  intros iw cfg context lower upper step induction body following env rest memory index bound stride
    Hcontext Hlower Hupper Hstep Hindex Hbound Hstride.
  unfold step_thread;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;
    rewrite Hlower;cbn [bind_execution];rewrite Hupper;cbn [bind_execution];rewrite Hstep;cbn [bind_execution lookup_bindings].
  unfold begin_loop;cbn [length Nat.eqb andb runtime_arguments_check].
  assert (Hvalid:forall value,0<=value<scalar_half iw Index -> value_well_formed iw (Bits Index value)).
  { intros value Hvalue;unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Harguments:scalar_arguments_check iw [Index;Index;Index] [Bits Index index;Bits Index bound;Bits Index stride]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (value_wfb_spec _ _) (Hvalid _ Hindex)),
      (proj2 (value_wfb_spec _ _) (Hvalid _ Hbound)),(proj2 (value_wfb_spec _ _) (Hvalid stride ltac:(lia)));reflexivity. }
  rewrite Harguments;cbn [andb];rewrite (signed_nonnegative_index iw index Hindex),(signed_nonnegative_index iw bound Hbound),
    (signed_nonnegative_index iw stride ltac:(lia)),(proj2 (Z.ltb_lt _ _) (proj1 Hstride));reflexivity.
Qed.
