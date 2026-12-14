(** * Actual guarded publications in their enclosing continuation.
    The frame changes only the virtual root terminator and saved outer
    continuation. Every internal step and access is the real source step. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext prefix.PurePrefix
 mapping.NestedOwnership mapping.NestedIndexOwnership mapping.NestedAccessEvents
 mapping.RectangularAccessPlan execution.IterationFootprints execution.IterationControl memory.IndexProvenance.
Import ListNotations.
Open Scope Z_scope.

Theorem actual_fragment_step_has_source_step : forall frame iw cfg context control memory active final,
 fragment_internalb control=true ->
 step_thread iw cfg context(fragment_control frame control)memory=Returned(active,final)->
 exists source,step_thread iw cfg context control memory=Returned(source,final)/\
 active=fragment_control frame source.
Proof.
 intros frame iw cfg context control memory active final Internal Execute.
 rewrite(fragment_step frame iw cfg context control memory Internal)in Execute.
 destruct(step_thread iw cfg context control memory)as[[source written]|reason| |reason|reason]eqn:Source;
 cbn[bind_execution]in Execute;try discriminate.
 injection Execute as Active Written;subst written.
 exists source;split;[reflexivity|symmetry;exact Active].
Qed.

Definition framed_publication_invariant frame invariant actual:=
 exists source,invariant source/\actual=fragment_control frame source.

Theorem actual_fragment_preserves_invariant : forall frame iw cfg context invariant control memory active final,
 (forall source before next after,invariant source->
  step_thread iw cfg context source before=Returned(next,after)->invariant next)->
 invariant control->fragment_internalb control=true->
 step_thread iw cfg context(fragment_control frame control)memory=Returned(active,final)->
 framed_publication_invariant frame invariant active.
Proof.
 intros frame iw cfg context invariant control memory active final Preserve Owned Internal Execute.
 destruct(actual_fragment_step_has_source_step _ _ _ _ _ _ _ _ Internal Execute)as[source[Step Equal]].
 exists source;split;[eapply Preserve;eassumption|exact Equal].
Qed.

Theorem framed_publication_boundary_has_no_access : forall frame iw cfg context control memory kind values,
 fragment_outer_suffix frame=RegionEnd kind values->fragment_internalb control=false->
 thread_access iw cfg context(fragment_control frame control)memory=Returned None.
Proof.
 intros frame iw cfg context control memory kind values Suffix Boundary.
 destruct control as[expected types body environment rest|];[|reflexivity].
 destruct body as[exit operands|instruction following];[|discriminate].
 destruct rest;try discriminate.
 cbn[fragment_control fragment_replace_end];rewrite Suffix;reflexivity.
Qed.

Theorem framed_publication_actual_event : forall frame iw cfg context parameters schema values entries ids prefix initial setup body
 ro rs co cs source memory event plan kind operands,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 check_rectangular_access_plan iw parameters ids prefix setup body=Some plan->
 forallb pure_prefix_instruction prefix=true->0<=ro->0<rs->0<=co->0<cs->
 nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs source->
 nested_index_owned iw context ids prefix initial setup body source->nested_access_capacity iw plan source->
 fragment_outer_suffix frame=RegionEnd kind operands->
 thread_access iw cfg context(fragment_control frame source)memory=Returned(Some event)->
 rectangular_event_origin values plan ro rs co cs event.
Proof.
 intros frame iw cfg context parameters schema values entries ids prefix initial setup body
  ro rs co cs source memory event plan kind operands Caller Plan Prefix Row RowStride Column ColumnStride
  Owned Indices Capacity Suffix Access.
 destruct(fragment_internalb source)eqn:Internal.
 - rewrite(fragment_access frame iw cfg context source memory Internal)in Access.
   eapply rectangular_actual_event_origin;eassumption.
 - rewrite(framed_publication_boundary_has_no_access _ _ _ _ _ _ _ _ Suffix Internal)in Access.
   discriminate.
Qed.

Theorem framed_nested_publication_step : forall frame iw cfg context parameters values ids prefix initial setup body ro rs co cs
 source memory active final,
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction prefix=true->
 forallb nested_leaf_instructionb setup=true->nested_leaf_regionb body=true->
 parameter_environment parameters values initial->0<=ro<scalar_half iw Index->0<rs<scalar_half iw Index->
 0<=co<scalar_half iw Index->0<cs<scalar_half iw Index->
 (forall environment,eval_pure_prefix iw context prefix initial=Returned environment->
  nested_mapping_environment ids ro rs co cs environment)->
 affine_column_freeb(nested_row_affine ids prefix setup)=true->
 nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs source->
 nested_index_owned iw context ids prefix initial setup body source->fragment_internalb source=true->
 step_thread iw cfg context(fragment_control frame source)memory=Returned(active,final)->
 exists next,active=fragment_control frame next/\
 nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs next/\
 nested_index_owned iw context ids prefix initial setup body next.
Proof.
 intros frame iw cfg context parameters values ids prefix initial setup body ro rs co cs source memory active final
  Context Prefix Setup Body Initial Row RowStride Column ColumnStride Mapping Free Owned Indices Internal Execute.
 destruct(actual_fragment_step_has_source_step _ _ _ _ _ _ _ _ Internal Execute)as[next[Step Equal]].
 exists next;split;[exact Equal|];split.
 - eapply nested_control_step_preserves_bounded_owners;eassumption.
 - eapply nested_index_step_preserves;eassumption.
Qed.
