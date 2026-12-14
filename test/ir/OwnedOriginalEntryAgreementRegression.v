From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeBinding RuntimeMemory RuntimeStructured FloatingCompute.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier
 KernelArguments StaticScratch StaticAttributions AttributedInvocation AccessEvents CompactParticipants.
From Kcert.Spec.profiles.a100_v0 Require Import Barrier.
From Kcert.Analyses Require Import prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport mapping.RectangularPrefixBindings.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
From Kcert.Analyses Require Import correspondence.OwnedOriginalEntryAgreement.
From Kcert.Test.ir Require Import ReadonlyGlobalPrefixContextRegression.
From Kcert.Test.ir Require Import OwnedScratchRegression HalfDotSourceContextTraceRegression PairedOutputFramingRegression.
Import ListNotations.
Open Scope Z_scope.

Definition entry_arguments:list kernel_argument :=
 [{|argument_identity:=5%nat;argument_type:=ScalarType Index;argument_binding:=ScalarBinding(Bits Index 7)|}].
Definition entry_physical:launch_context :=
 {|context_launch:=OwnedScratchRegression.shape;
 context_block_coordinates:=OwnedScratchRegression.dims 1 0 0;
 context_thread_coordinates:=OwnedScratchRegression.dims 1 0 0|}.
Definition entry_parent:runtime_environment := match bind_attributions(argument_environment entry_arguments)
 OwnedScratchRegression.declarations OwnedScratchRegression.instances(physical_access_context entry_physical)with
 | Returned env=>env|_=>argument_environment entry_arguments end.
Definition entry_participant:kernel_participant :=
 {|participant_context:=entry_physical;participant_environment:=entry_parent|}.
Definition entry_observations:=[5%nat;10%nat;12%nat].
Definition entry_generated:=rectangular_generated_prefix 2000.
Definition entry_local:runtime_environment :=match eval_instruction_prefix 8 Index64
 (settings_memory OwnedScratchRegression.settings)(PhysicalContext(settings_limits OwnedScratchRegression.settings)entry_physical)
 entry_generated entry_parent OwnedScratchRegression.entered with
 | Returned(_, (env,_))=>env|_=>entry_parent end.

Example actual_argument_attachment_is_the_original_source_argument_table:
 attach_arguments OwnedScratchRegression.parameters OwnedScratchRegression.values=Returned entry_arguments.
Proof. reflexivity. Qed.
Example actual_owned_attribution_binding_is_derived_without_caller_callbacks:
 bind_attributions(argument_environment entry_arguments)OwnedScratchRegression.declarations OwnedScratchRegression.instances
 (physical_access_context entry_physical)=Returned entry_parent.
Proof. vm_compute;reflexivity. Qed.
Example actual_complete_pool_contains_the_reached_physical_entry:
 match attributed_participants(materialize_participants OwnedScratchRegression.shape CompleteLaunchParticipants)
 entry_arguments OwnedScratchRegression.declarations OwnedScratchRegression.instances with
 | Returned participants=>existsb(fun participant=>owner_eqb(physical_access_context(participant_context participant))(physical_access_context entry_physical))participants
 | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition entry_state:barrier_state:=match OwnedScratchRegression.initial with
 |Returned state=>state|_=>{|collective_settings:=OwnedScratchRegression.settings;
 collective_capabilities:=a100_barrier_capabilities;collective_threads:=[];
 collective_memory:=OwnedScratchRegression.entered;collective_publications:=[]|}end.
Example actual_complete_owned_initialization_is_the_state_under_review:
 OwnedScratchRegression.initial=Returned entry_state.
Proof. vm_compute;reflexivity. Qed.
Example actual_complete_owned_initialization_contains_the_entry_parent:
 In(start_collective(start_thread{|seed_context:=entry_physical;seed_body:=OwnedScratchRegression.returns;
 seed_environment:=entry_parent|}))(collective_threads entry_state).
Proof. vm_compute;auto. Qed.
Example initialized_entry_context_and_absent_results_are_derived_from_actual_initialization:
 check_execution_context Index64(PhysicalContext(settings_limits OwnedScratchRegression.settings)entry_physical)=Returned tt /\
 environments_agree_on entry_observations(argument_environment entry_arguments)entry_parent.
Proof.
 destruct(initialized_attributed_original_entry OwnedScratchRegression.settings a100_barrier_capabilities
 OwnedScratchRegression.returns(materialize_participants OwnedScratchRegression.shape CompleteLaunchParticipants)
 OwnedScratchRegression.parameters OwnedScratchRegression.values OwnedScratchRegression.caller
 OwnedScratchRegression.declarations OwnedScratchRegression.instances entry_state entry_arguments
 (start_collective(start_thread{|seed_context:=entry_physical;seed_body:=OwnedScratchRegression.returns;
 seed_environment:=entry_parent|}))entry_observations actual_argument_attachment_is_the_original_source_argument_table
 actual_complete_owned_initialization_is_the_state_under_review
 actual_complete_owned_initialization_contains_the_entry_parent eq_refl)
 as[participant[Thread[Bound[Context Agree]]]].
 inversion Thread;subst;split.
 - vm_compute;reflexivity.
 - intros id Member;pose proof(Agree id Member);congruence.
Qed.
Example owned_entry_check_accepts_original_values_and_absent_ssa_results:
 owned_original_entry_checkb entry_observations OwnedScratchRegression.declarations entry_generated=true.
Proof. reflexivity. Qed.
Example owned_entry_check_rejects_original_result_collision_with_scratch:
 owned_original_entry_checkb[5%nat;1000%nat]OwnedScratchRegression.declarations entry_generated=false.
Proof. reflexivity. Qed.
Example owned_entry_check_rejects_original_result_collision_with_gpu_query:
 owned_original_entry_checkb[5%nat;2002%nat]OwnedScratchRegression.declarations entry_generated=false.
Proof. reflexivity. Qed.
Example actual_gpu_queries_preserve_the_source_values_and_absent_results:
 environments_agree_on entry_observations(argument_environment entry_arguments)entry_local.
Proof.
 eapply actual_owned_generated_entry_agreement with(iw:=Index64)(cfg:=settings_memory OwnedScratchRegression.settings)
 (context:=PhysicalContext(settings_limits OwnedScratchRegression.settings)entry_physical)
 (declarations:=OwnedScratchRegression.declarations)(instances:=OwnedScratchRegression.instances)
 (parent:=entry_parent)(generated:=entry_generated)(fuel:=8%nat)(remaining:=4%nat)
 (memory:=OwnedScratchRegression.entered)(final:=OwnedScratchRegression.entered).
 - exact actual_owned_attribution_binding_is_derived_without_caller_callbacks.
 - exact owned_entry_check_accepts_original_values_and_absent_ssa_results.
 - vm_compute;reflexivity.
Qed.
Example original_pending_result_remains_unbound:
 entry_local 12%nat=None.
Proof. vm_compute;reflexivity. Qed.
Example actual_partial_descriptor_is_retained_exactly:
 entry_local 1000%nat=entry_parent 1000%nat.
Proof.
 eapply actual_prefix_outside_results with(instructions:=entry_generated)(fuel:=8%nat)(iw:=Index64)
 (cfg:=settings_memory OwnedScratchRegression.settings)
 (context:=PhysicalContext(settings_limits OwnedScratchRegression.settings)entry_physical)
 (memory:=OwnedScratchRegression.entered)(remaining:=4%nat)(final:=OwnedScratchRegression.entered).
 - vm_compute;reflexivity.
 - vm_compute;intuition congruence.
Qed.
Example actual_thread_query_is_the_physical_linear_tid:
 entry_local 2002%nat=Some(ScalarBinding(Bits Index(Z.of_N(Kcert.Spec.machine.ByteMemory.context_thread(physical_access_context entry_physical))))).
Proof. vm_compute;reflexivity. Qed.
Example typed_index_range_does_not_determine_physical_tid:
 ScalarBinding(Bits Index 0)<>ScalarBinding(Bits Index(Z.of_N(Kcert.Spec.machine.ByteMemory.context_thread(physical_access_context entry_physical)))).
Proof. vm_compute;discriminate. Qed.

Definition two_dimensional_entry:launch_context :=
 {|context_launch:={|launch_grid:=OwnedScratchRegression.dims 1 1 1;launch_block:=OwnedScratchRegression.dims 2 2 1|};
 context_block_coordinates:=OwnedScratchRegression.dims 0 0 0;
 context_thread_coordinates:=OwnedScratchRegression.dims 1 1 0|}.
Example multidimensional_thread_x_is_not_the_linear_physical_tid:
 gpu_identity_value two_dimensional_entry GpuThreadId AxisX<>
 Z.of_N(Kcert.Spec.machine.ByteMemory.context_thread(physical_access_context two_dimensional_entry)).
Proof. vm_compute;discriminate. Qed.
Example current_entry_is_one_dimensional_and_checked:
 check_execution_context Index64(PhysicalContext(settings_limits OwnedScratchRegression.settings)entry_physical)=Returned tt /\
 dim_y(launch_block(context_launch entry_physical))=1 /\dim_z(launch_block(context_launch entry_physical))=1.
Proof. vm_compute;auto. Qed.

Example existing_contract_and_read_provenance_determine_actual_event_domain:forall value event,
 traced_runtime_memref_load Index64 paired_cfg(execution_access_context transport_context)paired_memory
 (FloatingMemrefBinding Binary16 (paired_view 1))[Bits Index 0]=Returned(value,event)->
 event_domain event=GlobalDomain.
Proof.
 intros value event Load.
 eapply checked_original_parameter_read_global_event with(parameters:=paired_parameters)(schema:=paired_schema)
 (values:=paired_values)(entries:=paired_entries)(env:=paired_env)(prefix:=paired_prefix)(id:=10%nat);
 try eassumption.
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - cbn;auto.
 - reflexivity.
Qed.
Example real_nonfinite_operand_load_still_has_global_event_domain:forall value event,
 traced_runtime_memref_load Index64 context_cfg(execution_access_context transport_context)
 (transport_memory[1;124;0;192;1;0])(FloatingMemrefBinding Binary16 context_view)[Bits Index 0]=Returned(value,event)->
 event_domain event=GlobalDomain.
Proof.
 intros value event Load;destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)
 as[view[container[Layout[Recorded Converted]]]].
 inversion Layout;subst view;eapply global_view_successful_load_event with(view:=context_view);[reflexivity|exact Recorded].
Qed.
