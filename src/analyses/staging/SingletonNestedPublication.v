(** Precise output events of the actual framed singleton guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace AccessEvents FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import affine.AffineAccessFootprints execution.IterationFootprints admission.ArgumentAdmission
 prefix.PurePrefix mapping.NestedOwnership mapping.NestedIndexOwnership mapping.NestedAccessEvents mapping.RectangularAccessPlan
 mapping.RectangularIndependence staging.DenseMemberBounds staging.GuardedPublicationFrame scheduling.ThreadFragmentContext.
From Kcert.Analyses.staging Require Import FinitePublicationControl NestedPublicationBody SingleGuardPublicationEvents.
Import ListNotations.
Open Scope Z_scope.
Theorem singleton_nested_publication_event : forall iw cfg context condition common remaining parameters schema values entries facts ids prefix initial setup body
 ro co maximum_rows maximum_columns high count owner_stride current memory event plan,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 derive_parameter_facts iw cfg schema 0 parameters=Some facts->
 private_axis_capacity_check iw facts(nested_row_upper ids)count owner_stride maximum_rows=true->
 check_rectangular_access_plan iw parameters ids prefix setup body=Some plan->
 rectangular_index_capacity_check iw facts(nested_row_upper ids)plan=true->
 forallb pure_prefix_instruction prefix=true->forallb pure_prefix_instruction setup=true->
 0<=ro->0<=co->0<=maximum_rows->0<=maximum_columns->rectangular_plan_pitch plan<=maximum_columns->
 nested_publication_body iw context condition common remaining parameters values ids prefix initial setup body
  ro(maximum_rows+1)co(maximum_columns+1)high current->
 thread_access iw cfg context current memory=Returned(Some event)->
 exists footprint,In footprint(rectangular_plan_element_accesses plan)/\
 0<=ro<=maximum_rows/\0<=co<rectangular_plan_pitch plan/\
 iteration_event_matches values(ro*rectangular_plan_pitch plan+co)(affine_access_slot footprint)event.
Proof.
 intros iw cfg context condition common remaining parameters schema values entries facts ids prefix initial setup body
 ro co maximum_rows maximum_columns high count owner_stride current memory event plan Caller Facts UpperCheck Plan Capacity PrefixPure SetupPure
 Row Column Rows Columns Pitch Inv Access.
 destruct Inv as[captured Header|source Owned Indices Live].
 - unfold nested_publication_source_header,initial_thread_control,nested_top_region,execution.IterationControl.iteration_loop_region in Access.
   cbn[fold_right fragment_control fragment_replace_end thread_access]in Access;discriminate.
 - destruct(fragment_internalb source)eqn:Internal.
   + rewrite(fragment_access _ _ _ _ _ _ Internal)in Access.
     eapply singleton_guard_actual_event with(maximum_rows:=maximum_rows)(maximum_columns:=maximum_columns)
      (count:=count)(owner_stride:=owner_stride)(facts:=facts)(schema:=schema)(entries:=entries);try eassumption.
     eapply nested_access_capacity_from_caller;eassumption.
   + rewrite(framed_publication_boundary_has_no_access(finite_nested_frame condition common remaining)iw cfg context source memory YieldExit[]eq_refl Internal)in Access;discriminate.
Qed.
