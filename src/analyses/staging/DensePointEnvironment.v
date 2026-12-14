(** Assembly: actual pure row/column bindings name each source point. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix readonly.ReadonlySetup readonly.ReadonlyFixedViews
 execution.IterationFootprints execution.StructuredBindingFrame staging.DenseOutputSource staging.DensePointEvaluation
 staging.DensePointDeferral staging.DeferredMemberStores mapping.SerialRectangularForm.
Import ListNotations.
Theorem actual_pure_setup_equation : forall instructions iw cfg context environment memory,
 forallb pure_prefix_instruction instructions=true->
 eval_readonly_setup iw cfg context instructions environment memory=
 bind_execution(eval_pure_prefix iw context instructions environment)(fun local=>Returned(local,memory)).
Proof.
 induction instructions as[|instruction rest IH];intros;[reflexivity|].
 cbn[forallb]in H;apply Bool.andb_true_iff in H as[Head Tail].
 cbn[eval_readonly_setup eval_pure_prefix];rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head),bind_execution_associative.
 destruct(eval_pure_instruction iw context instruction environment)as[local|reason| |reason|reason];
 cbn[bind_execution];try reflexivity;apply IH;exact Tail.
Qed.
Definition source_point_environment iw context description root row column:=
 let grid:=dense_output_grid description in let source_row:=rectangular_row grid in
 bind_execution(bind_runtime_values root[rectangular_row_induction grid][ScalarBinding(make_bits iw Index row)])
 (fun local=>bind_execution(eval_pure_prefix iw context(rectangular_setup source_row)local)
 (fun setup=>bind_runtime_values setup[rectangular_column_induction source_row][ScalarBinding(make_bits iw Index column)])).
Theorem source_point_environment_preserves_actual_root : forall iw context description root row column environment,
 source_point_environment iw context description root row column=Returned environment->
 existing_bindings_preserved root environment.
Proof.
 intros iw context description root row column environment Execute;unfold source_point_environment in Execute.
 destruct(bind_runtime_values root[rectangular_row_induction(dense_output_grid description)][ScalarBinding(make_bits iw Index row)])
 as[local|reason| |reason|reason]eqn:Row;cbn[bind_execution]in Execute;try discriminate.
 destruct(eval_pure_prefix iw context(rectangular_setup(rectangular_row(dense_output_grid description)))local)
 as[setup|reason| |reason|reason]eqn:Setup;cbn[bind_execution]in Execute;try discriminate.
 intros id value Root;eapply bind_runtime_values_preserves_existing;[exact Execute|].
 eapply pure_prefix_preserves_existing;[exact Setup|].
 eapply bind_runtime_values_preserves_existing;[exact Row|exact Root].
Qed.
Definition coordinate_source_member fuel iw cfg context description root point:deferred_member:=
 {|deferred_read:=fun memory=>bind_execution(source_point_environment iw context description root(fst point)(snd point))
   (fun environment=>dense_point_read fuel iw cfg context(dense_output_inner description)environment memory);
   deferred_store:=fun values memory=>bind_execution(source_point_environment iw context description root(fst point)(snd point))
   (fun environment=>dense_point_store fuel iw cfg context(dense_output_inner description)environment values memory)|}.
Theorem coordinate_member_replays_actual_inputs : forall fuel views iw cfg context description root point,
 (forall id,In id views->exists binding,root id=Some binding)->
 fixed_views_instructionb views(dense_source_dot_instruction(dense_output_inner description))=true->
 deferred_member_read_replay(readonly_point_agreement views root)(coordinate_source_member fuel iw cfg context description root point).
Proof.
 intros fuel views iw cfg context description root point Known Readonly first second value Agree Read.
 unfold coordinate_source_member in Read|-*;cbn[deferred_read]in Read|-*.
 destruct(source_point_environment iw context description root(fst point)(snd point))as[environment|reason| |reason|reason]eqn:Environment;
 cbn[bind_execution]in Read|-*;try discriminate.
 eapply source_point_read_replays_actual_inputs;[eapply source_point_environment_preserves_actual_root;exact Environment|exact Known|exact Readonly|exact Agree|exact Read].
Qed.
Theorem coordinate_member_preserves_actual_inputs : forall fuel views iw cfg context description root point stored,
 check_execution_context iw context=Returned tt->
 forallb readonly_setup_instructionb(dense_store_prefix(dense_inner_store(dense_output_inner description)))=true->
 lookup_runtime_view root(dense_store_view(dense_inner_store(dense_output_inner description)))=Returned stored->
 fixed_views_store_separateb views root stored=true->
 deferred_member_store_frame(readonly_point_agreement views root)(coordinate_source_member fuel iw cfg context description root point).
Proof.
 intros fuel views iw cfg context description root point stored Context Prefix Stored Separate value memory written Store.
 unfold coordinate_source_member in Store;cbn[deferred_store]in Store.
 destruct(source_point_environment iw context description root(fst point)(snd point))as[environment|reason| |reason|reason]eqn:Environment;
 cbn[bind_execution]in Store;try discriminate.
 eapply source_point_store_preserves_actual_inputs;[exact Context|eapply source_point_environment_preserves_actual_root;exact Environment|
 exact Prefix|exact Stored|exact Separate|exact Store].
Qed.
Definition coordinate_source_point fuel iw cfg context description root point memory:=
 bind_execution(source_point_environment iw context description root(fst point)(snd point))
 (fun environment=>eval_region_in_context(S fuel)iw cfg context YieldExit[]
  (described_dense_output_reduction(dense_output_inner description))environment memory).
Theorem completed_coordinate_has_actual_deferred_step : forall fuel views iw cfg context description root point memory final lower upper stride seed,
 check_execution_context iw context=Returned tt->
 root(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 root(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 root(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 root(dense_inner_initial(dense_output_inner description))=Some seed->
 fixed_views_instructionb views(dense_source_dot_instruction(dense_output_inner description))=true->
 coordinate_source_point fuel iw cfg context description root point memory=Returned([],final)->
 source_member_sequence[coordinate_source_member fuel iw cfg context description root point]memory=Returned final.
Proof.
 intros fuel views iw cfg context description root point memory final lower upper stride seed Context Lower Upper Stride Seed Readonly Source.
 unfold coordinate_source_point in Source.
 destruct(source_point_environment iw context description root(fst point)(snd point))as[environment|reason| |reason|reason]eqn:Environment;
 cbn[bind_execution]in Source;try discriminate.
 pose proof(source_point_environment_preserves_actual_root _ _ _ _ _ _ _ Environment)as Frame.
 assert(SeedLookup:lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]).
 { cbn[lookup_bindings];rewrite(Frame _ _ Seed);reflexivity. }
 destruct(completed_source_point_has_actual_read_and_store fuel views iw cfg context(dense_output_inner description)environment memory final
  lower upper stride seed Context(Frame _ _ Lower)(Frame _ _ Upper)(Frame _ _ Stride)SeedLookup Readonly Source)
  as[value[Read[Store Run]]].
 unfold coordinate_source_member;rewrite Environment.
 cbn[source_member_sequence deferred_read deferred_store bind_execution].
 rewrite Read;cbn[bind_execution];rewrite Store;reflexivity.
Qed.
