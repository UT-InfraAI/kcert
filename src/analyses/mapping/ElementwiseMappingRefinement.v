(** * A serial elementwise source and its grid-stride mapping have exact complete memory effects.
    All premises describe checked structure, physical setup, and actual source execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace FixedViews Progress.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.GlobalMemoryContext base.BoundedEnvironment rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.ConstantPrefixBindings mapping.SerialElementwiseForm execution.IterationControl admission.MappedControlAdmission admission.MappedCollectiveAdmission mapping.MappedIterationSetup correspondence.CanonicalIterationSchedule correspondence.SerialLoopEvaluation base.LaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Theorem elementwise_mapping_complete_memory : forall bound settings capabilities P serial_context region
    (form:checked_serial_elementwise_form bound region) generated mapped_lower mapped_step owner stride contexts initial memory serial_fuel serial_final,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  contexts<>[] -> memory_global_domains memory ->
  Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts ->
  (forall context,In context contexts -> 0<=owner context<stride) ->
  NoDup (map owner contexts) -> (forall value,0<=value<stride -> In value (map owner contexts)) ->
  forallb (fresh_pure_instructionb bound) generated=true -> forallb pure_prefix_instruction generated=true ->
  (forall context,In context contexts -> forall parent,
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (elementwise_prefix (serial_elementwise_data _ _ form)++generated) initial=Returned parent ->
    parent mapped_lower=Some (ScalarBinding (Bits Index (owner context))) /\ parent mapped_step=Some (ScalarBinding (Bits Index stride))) ->
  (forall context,In context contexts ->
    mapped_control_admitted (launch_index_width (settings_limits settings)) (settings_memory settings) context (settings_shape settings) memory
      (initial_thread_control (iteration_prefix_region (elementwise_prefix (serial_elementwise_data _ _ form)++generated)
        mapped_lower (elementwise_upper (serial_elementwise_data _ _ form)) mapped_step (elementwise_induction (serial_elementwise_data _ _ form))
        (elementwise_body (serial_elementwise_data _ _ form))) initial) /\
    control_views P (initial_thread_control (iteration_prefix_region (elementwise_prefix (serial_elementwise_data _ _ form)++generated)
        mapped_lower (elementwise_upper (serial_elementwise_data _ _ form)) mapped_step (elementwise_induction (serial_elementwise_data _ _ form))
        (elementwise_body (serial_elementwise_data _ _ form))) initial) /\
    exists fuel final,eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) ReturnExit []
      (iteration_prefix_region (elementwise_prefix (serial_elementwise_data _ _ form)++generated) mapped_lower
        (elementwise_upper (serial_elementwise_data _ _ form)) mapped_step (elementwise_induction (serial_elementwise_data _ _ form))
        (elementwise_body (serial_elementwise_data _ _ form))) initial memory=Returned ([],final)) ->
  eval_region_in_context serial_fuel (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context ReturnExit []
    region initial memory=Returned ([],serial_final) ->
  exists schedule events final,run_trace schedule
    (initial_launch_state settings capabilities contexts
      (iteration_prefix_region (elementwise_prefix (serial_elementwise_data _ _ form)++generated) mapped_lower
        (elementwise_upper (serial_elementwise_data _ _ form)) mapped_step (elementwise_induction (serial_elementwise_data _ _ form))
        (elementwise_body (serial_elementwise_data _ _ form))) initial memory)=Returned (final,events) /\
    collective_finished final /\ collective_memory final=serial_final.
Proof.
  intros bound settings capabilities P serial_context region form generated mapped_lower mapped_step owner stride contexts initial memory serial_fuel serial_final
    Hserial Hcontexts Hglobal Hchecked Howners Hunique Hcomplete Hfresh Hgenerated Hmapping Hmapped Eserial.
  destruct (checked_serial_elementwise_bounds _ _ form) as [Hprefix [Hids [Hbody [Hzero Hone]]]].
  pose (description:=serial_elementwise_data _ _ form).
  fold description in Hprefix,Hids,Hbody,Hzero,Hone,Hmapping,Hmapped|-*.
  assert (Hpure:forallb pure_prefix_instruction (elementwise_prefix description)=true) by
    (eapply bounded_scalar_prefix_pure;exact Hprefix).
  assert (Hfullpure:forallb pure_prefix_instruction (elementwise_prefix description++generated)=true) by
    (rewrite forallb_app,Hpure,Hgenerated;reflexivity).
  rewrite (serial_elementwise_shape _ _ form) in Eserial;fold description in Eserial.
  destruct (successful_pure_prefix_entry (elementwise_prefix description) serial_fuel (launch_index_width (settings_limits settings))
    (settings_memory settings) serial_context ReturnExit []
    (iteration_loop_region (elementwise_lower description) (elementwise_upper description) (elementwise_step description)
      (elementwise_induction description) (elementwise_body description)) initial memory [] serial_final Hserial Hpure Eserial)
    as [remaining [first [Efirst Eremaining]]].
  assert (Hupperid:(elementwise_upper description<bound)%nat).
  { inversion Hids as [|head tail Hlower Htail];subst;inversion Htail;subst;assumption. }
  assert (Hinduction:(elementwise_induction description<bound)%nat).
  { inversion Hids as [|head tail Hlower Htail];subst;inversion Htail as [|head tail Hupper Htail2];subst;
      inversion Htail2 as [|head tail Hstep Htail3];subst;inversion Htail3;subst;assumption. }
  pose (full:=iteration_prefix_region (elementwise_prefix description++generated) mapped_lower (elementwise_upper description)
    mapped_step (elementwise_induction description) (elementwise_body description)).
  pose proof (mapped_pool_setup bound settings capabilities P first (elementwise_upper description) (elementwise_induction description)
    (elementwise_body description) owner stride contexts full initial memory Hcontexts Hglobal) as Hpool.
  match type of Hpool with ?premise -> _=>assert (Hsetup:premise) end.
  - intros context Hin;destruct (Hmapped context Hin) as [Hadmitted [Hviews [fuel [final Ewhole]]]].
    eapply (mapped_participant_setup bound settings P serial_context context (elementwise_prefix description) generated initial first
      mapped_lower (elementwise_upper description) mapped_step (elementwise_induction description) (elementwise_body description)
      owner stride memory fuel final);try eassumption.
    + apply (proj1 (Forall_forall _ _) Hchecked);exact Hin.
    + apply Howners;exact Hin.
    + apply Hmapping;exact Hin.
  - destruct (Hpool Hsetup) as [high [prefix [prefix_events [state [Ehigh [Hhigh [Hstride [Hlast [Eprefix [Ememory Hfrontier]]]]]]]]]].
    pose proof (checked_prefix_constant_runtime _ _ _ _ _ _ _ Hzero Efirst) as Elower.
    pose proof (checked_prefix_constant_runtime _ _ _ _ _ _ _ Hone Efirst) as Estep.
    rewrite (proj1 (zero_unit_index_bits _)) in Elower;rewrite (proj2 (zero_unit_index_bits _)) in Estep.
    destruct (serial_void_loop_evaluation remaining (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context
      (elementwise_lower description) (elementwise_upper description) (elementwise_step description) (elementwise_induction description)
      (elementwise_body description) first memory high serial_final Hserial Elower Ehigh Estep ltac:(lia) Eremaining)
      as [body_fuel Eloop].
    rewrite <-Ememory in Eloop.
    destruct (serial_loop_canonical_collective body_fuel bound settings P first (elementwise_induction description) (elementwise_body description)
      owner (map owner contexts) high stride serial_context body_fuel 0 state serial_final
      (proj1 Hstride) ltac:(lia) Hlast Hunique Hcomplete Hserial Hinduction Hbody Hfrontier Eloop)
      as [suffix [suffix_events [final [Esuffix [Hfinished Hmemory]]]]].
    exists (prefix++suffix),(prefix_events++suffix_events),final;split;[|auto].
    unfold full in Eprefix.
    rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
Qed.
