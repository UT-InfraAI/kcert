(** Assembly: finite actual points form the real deferred source
    sequence, keeping every Store and its complete resulting memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import readonly.ReadonlyFixedViews readonly.ReadonlyPairedCarriedLoops
 readonly.ReadonlySetup staging.DensePointDeferral staging.DenseOutputSource staging.DensePointEvaluation staging.DeferredMemberStores.
From Kcert.Analyses.staging Require Import DensePointEnvironment FinitePointEnumeration.
Import ListNotations.
Lemma deferred_member_cons_is_actual_step{A} : forall(member:@deferred_member A)members memory,
 source_member_sequence(member::members)memory=
 bind_execution(source_member_sequence[member]memory)(fun written=>source_member_sequence members written).
Proof.
 intros;cbn[source_member_sequence].
 destruct(deferred_read member memory)as[value|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct(deferred_store member value memory);reflexivity.
Qed.
Theorem ordered_actual_points_are_deferred_sources : forall points fuel views iw cfg context description root memory final lower upper stride seed,
 check_execution_context iw context=Returned tt->
 root(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 root(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 root(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 root(dense_inner_initial(dense_output_inner description))=Some seed->
 fixed_views_instructionb views(dense_source_dot_instruction(dense_output_inner description))=true->
 source_point_sequence(runtime_arguments_check iw[])
  (fun row column values state=>coordinate_source_point fuel iw cfg context description root(row,column)state)
  points[]memory=Returned([],final)->
 source_member_sequence(map(coordinate_source_member fuel iw cfg context description root)points)memory=Returned final.
Proof.
 induction points as[|[row column]points IH];intros fuel views iw cfg context description root memory final lower upper stride seed
 Context Lower Upper Stride Seed Readonly Source.
 - cbn[source_point_sequence]in Source;injection Source as <-;reflexivity.
 - cbn[source_point_sequence]in Source.
   destruct(check_typed_region_result(runtime_arguments_check iw[])
    (coordinate_source_point fuel iw cfg context description root(row,column)memory))
    as[[values written]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Source;try discriminate.
   destruct(checked_carried_result _ _ _ _ Step)as[Actual Typed].
   destruct values;[|discriminate].
   cbn[map];rewrite deferred_member_cons_is_actual_step.
   rewrite(completed_coordinate_has_actual_deferred_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Lower Upper Stride Seed Readonly Actual).
   cbn[bind_execution];eapply IH;[exact Context|exact Lower|exact Upper|exact Stride|exact Seed|exact Readonly|exact Source].
Qed.
Theorem ordered_actual_points_defer_publication : forall points fuel views iw cfg context description root stored memory final lower upper stride seed,
 check_execution_context iw context=Returned tt->
 root(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 root(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 root(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 root(dense_inner_initial(dense_output_inner description))=Some seed->
 (forall id,In id views->exists binding,root id=Some binding)->
 fixed_views_instructionb views(dense_source_dot_instruction(dense_output_inner description))=true->
 forallb readonly_setup_instructionb(dense_store_prefix(dense_inner_store(dense_output_inner description)))=true->
 lookup_runtime_view root(dense_store_view(dense_inner_store(dense_output_inner description)))=Returned stored->
 fixed_views_store_separateb views root stored=true->
 source_point_sequence(runtime_arguments_check iw[])
  (fun row column values state=>coordinate_source_point fuel iw cfg context description root(row,column)state)
  points[]memory=Returned([],final)->
 exists values,
 read_member_values(map(coordinate_source_member fuel iw cfg context description root)points)memory=Returned values/\
 store_member_values(map(coordinate_source_member fuel iw cfg context description root)points)values memory=Returned final.
Proof.
 intros points fuel views iw cfg context description root stored memory final lower upper stride seed
 Context Lower Upper Stride Seed Known Readonly Prefix Stored Separate Source.
 eapply successful_source_members_defer_stores with(agrees:=readonly_point_agreement views root).
 - apply Forall_forall;intros member Member;apply in_map_iff in Member as[point[<- Point]].
   eapply coordinate_member_replays_actual_inputs;eassumption.
 - apply Forall_forall;intros member Member;apply in_map_iff in Member as[point[<- Point]].
   eapply coordinate_member_preserves_actual_inputs;eassumption.
 - eapply ordered_actual_points_are_deferred_sources;eassumption.
Qed.
