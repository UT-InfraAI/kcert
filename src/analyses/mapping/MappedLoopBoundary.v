(** * Recover actual loop bounds at an admitted mapped control boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import admission.LoopAdmission admission.ProgramAdmission admission.MappedLoopAdmission admission.MappedProgramAdmission admission.MappedControlAdmission execution.IterationControl memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Theorem admitted_thread_execution_preserves : forall iw cfg limits context shape base control memory active final,
  thread_execution iw cfg (PhysicalContext limits context) control memory active final ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  mapped_control_admitted iw cfg context shape base control -> memory_initialized_extension base memory ->
  mapped_control_admitted iw cfg context shape base active /\ memory_initialized_extension base final.
Proof.
  intros iw cfg limits context shape base control memory active final Hrun;induction Hrun;intros Hcontext Hshape Hcontrol Hmemory.
  - auto.
  - destruct (mapped_control_step_preserves _ _ _ _ _ _ _ _ _ _ Hcontext Hshape Hcontrol Hmemory H) as [Hmiddle Hnext].
    apply IHHrun;assumption.
Qed.

Theorem admitted_void_loop_bounds : forall iw cfg context shape base lower upper step induction body env actual_upper stride,
  mapped_control_admitted iw cfg context shape base
    (ThreadRunning ReturnExit [] (iteration_loop_region lower upper step induction body) env FinishThread) ->
  env upper=Some (ScalarBinding (Bits Index actual_upper)) -> env step=Some (ScalarBinding (Bits Index stride)) ->
  0<=actual_upper /\ 0<stride<scalar_half iw Index /\ actual_upper+stride<=scalar_half iw Index.
Proof.
  intros iw cfg context shape base lower upper step induction body env actual_upper stride Hcontrol Hupper Hstride.
  inversion Hcontrol as [|facts ffacts region local allow budget next E Henv Hff|];subst.
  cbn [iteration_loop_region check_mapped_program_sequence_ext] in E.
  destruct allow;[|discriminate].
  destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|discriminate].
  destruct (check_mapped_loop_geometry iw facts lower upper step geometry && check_loop_body_with_floats iw facts ffacts induction body geometry) eqn:Echecks;[|discriminate].
  apply Bool.andb_true_iff in Echecks as [Hgeometry Hbody].
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [high [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
      [Hlower [Hlowerbound [Hhigh [Hdelta Hlast]]]]]]]]]]]].
  rewrite Hupper in Eupper;inversion Eupper;subst high;rewrite Hstride in Estep;inversion Estep;subst stride;repeat split;lia.
Qed.

Theorem admitted_void_loop_bound_value : forall iw cfg context shape base lower upper step induction body env stride,
  mapped_control_admitted iw cfg context shape base
    (ThreadRunning ReturnExit [] (iteration_loop_region lower upper step induction body) env FinishThread) ->
  env step=Some (ScalarBinding (Bits Index stride)) ->
  exists actual_upper,env upper=Some (ScalarBinding (Bits Index actual_upper)) /\
    0<=actual_upper /\ 0<stride<scalar_half iw Index /\ actual_upper+stride<=scalar_half iw Index.
Proof.
  intros iw cfg context shape base lower upper step induction body env stride Hcontrol Hstride.
  inversion Hcontrol as [|facts ffacts region local allow budget next E Henv Hff|];subst.
  cbn [iteration_loop_region check_mapped_program_sequence_ext] in E;destruct allow;[|discriminate].
  destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|discriminate].
  destruct (check_mapped_loop_geometry iw facts lower upper step geometry && check_loop_body_with_floats iw facts ffacts induction body geometry) eqn:Echecks;[|discriminate].
  apply Bool.andb_true_iff in Echecks as [Hgeometry Hbody].
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [high [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits
      [Hlower [Hlowerbound [Hhigh [Hdelta Hlast]]]]]]]]]]]].
  exists high;split;[exact Eupper|];rewrite Hstride in Estep;inversion Estep;subst stride;repeat split;lia.
Qed.

Theorem void_loop_step_entry : forall iw cfg context lower upper step induction body env memory index bound stride,
  check_execution_context iw context=Returned tt ->
  env lower=Some (ScalarBinding (Bits Index index)) -> env upper=Some (ScalarBinding (Bits Index bound)) ->
  env step=Some (ScalarBinding (Bits Index stride)) ->
  0<=index<scalar_half iw Index -> 0<=bound<scalar_half iw Index -> 0<stride<scalar_half iw Index ->
  step_thread iw cfg context (ThreadRunning ReturnExit [] (iteration_loop_region lower upper step induction body) env FinishThread) memory=
    bind_execution (enter_loop iw (iteration_parent env) induction [] [] body index bound stride [] FinishThread)
      (fun control=>Returned (control,memory)).
Proof.
  intros iw cfg context lower upper step induction body env memory index bound stride Hcontext Hlower Hupper Hstep Hindex Hbound Hstride.
  unfold step_thread;rewrite Hcontext;cbn [bind_execution iteration_loop_region];unfold lookup_scalar;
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
