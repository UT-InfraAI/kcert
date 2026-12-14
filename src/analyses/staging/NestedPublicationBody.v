(** Bind the finite publication controller to real framed nested guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace AccessEvents.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission publication.NestedCapacity prefix.PurePrefix execution.IterationControl memory.RankOneAccess memory.IndexProvenance
 mapping.NestedOwnership mapping.NestedIndexOwnership mapping.NestedAccessEvents mapping.RectangularIndependence mapping.RectangularAccessPlan
 scheduling.ThreadFragmentContext collective.FragmentInternalProgress
 staging.GuardedPublicationEntry staging.GuardedPublicationFrame staging.ScopedVoidEntry.
From Kcert.Analyses.staging Require Import PublicationBoundary FinitePublicationControl.
Import ListNotations.
Open Scope Z_scope.

Definition finite_nested_frame condition root remaining:thread_fragment_context:={|
 fragment_outer_exit:=YieldExit;fragment_outer_types:=[];fragment_outer_suffix:=RegionEnd YieldExit[];
 fragment_outer_continuation:=ResumeBranch(finite_publication_outer condition root remaining)FinishThread|}.

Lemma nested_owned_noninternal_return : forall iw context parameters values ids prefix initial setup body ro rs co cs control,
 nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control->
 control<>ThreadFinished->fragment_internalb control=false->
 exists local,control=ThreadRunning ReturnExit[](RegionEnd ReturnExit[])local FinishThread.
Proof.
 intros iw context parameters values ids prefix initial setup body ro rs co cs control Owned Live Boundary.
 destruct Owned as[done remaining local Prefix Execute|remaining parent local rr high Suffix Round Bound Parameters Mapping Row|
 parent row_parent suffix local rr high cr column_high Round ColumnRound RowBound ColumnBound Parameters Mapping Suffix Row Element|
 parent local rr high Round Bound Parameters Mapping Row|local|].
 - unfold nested_top_region,iteration_loop_region in Boundary;destruct remaining;discriminate.
 - unfold fragment_internalb in Boundary; destruct (nested_row_region ids remaining body);discriminate.
 - destruct suffix;discriminate.
 - discriminate.
 - exists local;reflexivity.
 - contradiction.
Qed.

Section NestedBody.
Context(iw:index_width)(cfg:byte_memory_config)(context:thread_execution_context).
Context(condition:nat)(root:runtime_environment)(remaining:list finite_publication_slot).
Context(parameters:list(nat*runtime_type))(values:list runtime_binding)(ids:nested_loop_ids).
Context(prefix:list structured_instruction)(initial:runtime_environment)(setup:list structured_instruction)(body:structured_region).
Context(ro rs co cs high:Z).
Let frame:=finite_nested_frame condition root remaining.
Definition nested_publication_header_facts captured:=
 parameter_environment parameters values captured/\nested_mapping_environment ids ro rs co cs captured/\
 nested_prefix_affine_models iw prefix captured/\
 captured(nested_row_upper ids)=Some(ScalarBinding(Bits Index high)).
Definition nested_publication_source_header captured:=
 initial_thread_control(nested_top_region ids[]setup body)captured.
Inductive nested_publication_body:thread_control->Prop:=
 | NestedPublicationHeader:forall captured,nested_publication_header_facts captured->
   nested_publication_body(fragment_control frame(nested_publication_source_header captured))
 | NestedPublicationRunning:forall source,
   nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs source->
   nested_index_owned iw context ids prefix initial setup body source->source<>ThreadFinished->
   nested_publication_body(fragment_control frame source).

Hypothesis ContextValid:check_execution_context iw context=Returned tt.
Hypothesis PrefixPure:forallb pure_prefix_instruction prefix=true.
Hypothesis SetupLeaf:forallb nested_leaf_instructionb setup=true.
Hypothesis BodyLeaf:nested_leaf_regionb body=true.
Hypothesis Parameters:parameter_environment parameters values initial.
Hypothesis RowRange:0<=ro<scalar_half iw Index.
Hypothesis RowStride:0<rs<scalar_half iw Index.
Hypothesis ColumnRange:0<=co<scalar_half iw Index.
Hypothesis ColumnStride:0<cs<scalar_half iw Index.
Hypothesis HighRange:0<=high<scalar_half iw Index.
Hypothesis PrefixMapping:forall environment,eval_pure_prefix iw context prefix initial=Returned environment->
 nested_mapping_environment ids ro rs co cs environment.
Hypothesis ColumnFree:affine_column_freeb(nested_row_affine ids prefix setup)=true.

Theorem nested_publication_body_step : forall current memory next final,
 nested_publication_body current->step_thread iw cfg context current memory=Returned(next,final)->
 nested_publication_body next\/(next=finite_publication_ready condition root remaining/\final=memory).
Proof.
 intros current memory next final Inv Step.
 destruct Inv as[captured[CapturedParameters[Mapping[Affine Upper]]]|source Owned Indices Live].
 - assert(Internal:fragment_internalb(nested_publication_source_header captured)=true)by reflexivity.
   destruct(actual_fragment_step_has_source_step frame iw cfg context _ _ _ _ Internal Step)as[active[Source Equal]].
   assert(Guard:step_thread iw cfg context(initial_thread_control(nested_top_region ids[]setup body)captured)memory=Returned(active,final))by exact Source.
   destruct(actual_publication_guard_enters_nested iw cfg context parameters values ids prefix initial setup body
    ro rs co cs high captured memory active final ContextValid RowRange RowStride HighRange
    CapturedParameters Mapping Affine Upper Guard)as[Same[NextOwned NextIndices]].
   left;rewrite Equal;apply NestedPublicationRunning;[exact NextOwned|exact NextIndices|].
   eapply fragment_internal_step_unfinished;[exact Internal|exact Source].
 - destruct(fragment_internalb source)eqn:Internal.
   + destruct(actual_fragment_step_has_source_step frame iw cfg context source memory next final Internal Step)as[active[Actual Equal]].
     left;rewrite Equal;apply NestedPublicationRunning.
     * eapply nested_control_step_preserves_bounded_owners;eassumption.
     * eapply nested_index_step_preserves;eassumption.
     * eapply fragment_internal_step_unfinished;[exact Internal|exact Actual].
   + destruct(nested_owned_noninternal_return iw context parameters values ids prefix initial setup body ro rs co cs source Owned Live Internal)as[local Equal].
     subst source;cbn[fragment_control fragment_replace_end]in Step.
     unfold frame,finite_nested_frame in Step;cbn[fragment_outer_exit fragment_outer_types fragment_outer_suffix fragment_outer_continuation]in Step.
     unfold finite_publication_outer in Step.
     rewrite(actual_scoped_void_resume iw cfg context ReturnExit[](finite_publication_tail condition remaining)root local FinishThread memory ContextValid)in Step.
     injection Step as <- <-;right;split;reflexivity.
Qed.

Theorem nested_publication_body_event : forall schema entries facts plan current memory event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 derive_parameter_facts iw cfg schema 0 parameters=Some facts->
 check_rectangular_access_plan iw parameters ids prefix setup body=Some plan->
 rectangular_index_capacity_check iw facts(nested_row_upper ids)plan=true->
 nested_publication_body current->
 thread_access iw cfg context current memory=Returned(Some event)->
 rectangular_event_origin values plan ro rs co cs event.
Proof.
 intros schema entries facts plan current memory event Caller Facts Plan Capacity Inv Access.
 destruct Inv as[captured Header|source Owned Indices Live].
 - unfold nested_publication_source_header,initial_thread_control,nested_top_region,iteration_loop_region in Access.
   cbn[fold_right fragment_control fragment_replace_end thread_access]in Access;discriminate.
 - eapply framed_publication_actual_event with(frame:=frame)(source:=source)(schema:=schema)(entries:=entries)
    (parameters:=parameters)(ids:=ids)(prefix:=prefix)(initial:=initial)(setup:=setup)(body:=body);
    try eassumption;try lia.
   + eapply nested_access_capacity_from_caller;eassumption.
   + reflexivity.
Qed.
End NestedBody.

