(** Actual nested prefixes initialize one memory frame and distinct owner queues. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace MemoryEquivalence Interleaving.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail execution.PendingWriteFrame scheduling.PendingOwnerQueue.
From Kcert.Test.ir Require Import ReadonlyFusionRegression ScopedFusionPublicationRegression InferredPrefixCursorRegression
 PendingReleaseFrameRegression BarrierCutAdmissionRegression.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module U:=ScopedFusionPublicationRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module A:=BarrierCutAdmissionRegression.
Definition initialization_entry(block:bool):prefix_initialization_entry:={|
 prefix_execution_context:=PhysicalContext R.release_settings.(settings_limits)(R.release_context(if block then 1 else 0));
 prefix_initial_control:=ThreadRunning YieldExit[]C.cursor_root(A.cut_environment block)FinishThread;
 prefix_terminal_control:=ThreadRunning YieldExit[](RegionEnd YieldExit[])(A.cut_environment block)FinishThread|}.
Definition prefix_memory(fallback:byte_memory)(result:execution_outcome(thread_control*byte_memory)):=match result with Returned(_,memory)=>memory|_=>fallback end.
Definition first_initialization_run:=run_thread_steps 67 Index64 F.fusion_config(prefix_execution_context(initialization_entry false))
 (prefix_initial_control(initialization_entry false))A.cut_memory.
Definition first_initialization_memory:=prefix_memory A.cut_memory first_initialization_run.
Definition second_initialization_run:=run_thread_steps 67 Index64 F.fusion_config(prefix_execution_context(initialization_entry true))
 (prefix_initial_control(initialization_entry true))first_initialization_memory.
Definition initialization_final_memory:=prefix_memory first_initialization_memory second_initialization_run.
Example both_nested_physical_prefixes_complete_serially:
 first_initialization_run=Returned(prefix_terminal_control(initialization_entry false),first_initialization_memory)/\
 second_initialization_run=Returned(prefix_terminal_control(initialization_entry true),initialization_final_memory).
Proof. vm_compute;auto. Qed.
Lemma actual_prefixes_supply_the_initialization_paths:exists trails,
 observed_prefix_initialization Index64 F.fusion_config[initialization_entry false;initialization_entry true]
 A.cut_memory initialization_final_memory trails.
Proof.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _
  (run_thread_steps_execution _ _ _ _ _ _ _ _(proj1 both_nested_physical_prefixes_complete_serially)))as[first First].
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _
  (run_thread_steps_execution _ _ _ _ _ _ _ _(proj2 both_nested_physical_prefixes_complete_serially)))as[second Second].
 exists[first;second];econstructor;[exact First|econstructor;[exact Second|constructor]].
Qed.
Example physical_prefix_owners_are_distinct:NoDup(map prefix_entry_owner[initialization_entry false;initialization_entry true]).
Proof.
 change(NoDup[{|context_block:=0;context_thread:=0|};{|context_block:=1;context_thread:=0|}]).
 constructor;[intros[Equal|[]];discriminate|constructor;[intros[]|constructor]].
Qed.
Example actual_nested_prefixes_initialize_the_delayed_store_memory_frame:exists trails,
 observed_prefix_initialization Index64 F.fusion_config[initialization_entry false;initialization_entry true]
 A.cut_memory initialization_final_memory trails/\
 pending_write_frame Index64 F.fusion_config(initial_pending_publications trails)A.cut_memory initialization_final_memory.
Proof.
 destruct actual_prefixes_supply_the_initialization_paths as[trails Initialized].
 exists trails;split;[exact Initialized|eapply prefix_initialization_pending_frame;exact Initialized].
Qed.
Example actual_nested_prefixes_initialize_each_owners_exact_store_queue:exists trails,
 observed_prefix_initialization Index64 F.fusion_config[initialization_entry false;initialization_entry true]
 A.cut_memory initialization_final_memory trails/\
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)(initial_pending_publications trails)=write_trail events)
 [initialization_entry false;initialization_entry true]trails.
Proof.
 destruct actual_prefixes_supply_the_initialization_paths as[trails Initialized].
 exists trails;split;[exact Initialized|eapply distinct_prefix_initialization_queues;[exact Initialized|exact physical_prefix_owners_are_distinct]].
Qed.
Example duplicate_owners_fail_the_queue_initialization_premise:
 ~NoDup(map prefix_entry_owner[initialization_entry false;initialization_entry false]).
Proof. intro Distinct;inversion Distinct as[|head tail Absent Other];apply Absent;left;reflexivity. Qed.
Example an_empty_pool_has_no_delayed_publications:
 initial_pending_publications[]=[]/\pending_write_frame Index64 F.fusion_config[]A.cut_memory A.cut_memory.
Proof. split;[reflexivity|apply pending_write_frame_refl]. Qed.

From Kcert.Analyses Require Import prefix.InferredPrefixCursor readonly.ReadonlyFixedViews.
From Kcert.Test.ir Require Import InferredReadWriteFramesRegression.
Module I:=InferredReadWriteFramesRegression.
Definition inferred_entry:prefix_initialization_entry:={|
 prefix_execution_context:=F.fusion_context;prefix_initial_control:=C.cursor_start;prefix_terminal_control:=C.cursor_end|}.
Example checked_initialization_supplies_memory_trails_and_queues_together:exists events,
 pending_write_frame Index64 F.fusion_config(initial_pending_publications[events])I.io_owned_memory C.cursor_finish_memory/\
 Forall2(fun entry trail=>inferred_prefix_trail I.io_parameters I.io_values[1]%nat C.cursor_root C.cursor_origin
  Index64 F.fusion_config(prefix_execution_context entry)I.io_owned_memory(prefix_terminal_control entry)trail(prefix_initial_control entry))
 [inferred_entry][events]/\
 Forall2(fun entry trail=>pending_owner_queue(prefix_entry_owner entry)(initial_pending_publications[events])=write_trail trail)[inferred_entry][events]/\
 inferred_prefix_memory C.cursor_root C.cursor_origin I.io_owned_memory C.cursor_finish_memory.
Proof.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ C.cursor_actual_prefix)as[events Path].
 assert(Initialized:observed_prefix_initialization Index64 F.fusion_config[inferred_entry]I.io_owned_memory C.cursor_finish_memory[events]).
 { econstructor;[exact Path|constructor]. }
 exists events;eapply inferred_complete_prefix_initialization with(schema:=I.io_schema)(entries:=I.io_entries).
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - exact(proj1 C.cursor_finite_checks).
 - exact(proj1(proj2 C.cursor_finite_checks)).
 - exact(proj2(proj2 C.cursor_finite_checks)).
 - exact I.io_owned_caller_allocations_present.
 - exact C.cursor_initial_environment.
 - exact Initialized.
 - constructor;[reflexivity|constructor].
 - constructor;[intros[]|constructor].
 - split;[apply MemoryTotality.memory_initialized_extension_refl|apply fixed_views_memory_agree_refl].
Qed.
