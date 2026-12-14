(** Participant-specific environments share one immutable caller-input origin. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PendingPrefixInitialization prefix.InferredPrefixTrail prefix.InferredPrefixCursor execution.PendingWriteFrame scheduling.PendingOwnerQueue readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.StructuredControlFrame execution.IterationControl.
Import ListNotations.

Theorem framed_prefix_initialization_trails:forall parameters schema values entries owned root origin iw cfg initial plans memory final trails,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 observed_prefix_initialization iw cfg plans memory final trails->
 Forall(fun entry=>structured_control_frame root(inferred_write_environment parameters values owned)(prefix_initial_control entry))plans->
 inferred_prefix_memory root origin initial memory->
 Forall2(initialized_entry_trail parameters values owned root origin iw cfg initial)plans trails/\inferred_prefix_memory root origin initial final.
Proof.
 intros parameters schema values entries owned root origin iw cfg initial plans memory final trails
 Contract Parameters Direct Separate Origin Caller Initialized;induction Initialized;intros Frames Memory;[split;[constructor|exact Memory]|].
 inversion Frames as[|entry0 rest Frame RestFrames];subst entry0 rest.
 assert(Trail:initialized_entry_trail parameters values owned root origin iw cfg initial entry events).
 { unfold initialized_entry_trail;econstructor;[exact Memory|exact Frame|exact H]. }
 destruct(thread_execution_finite_steps _ _ _ _ _ _ _(observed_thread_path_execution _ _ _ _ _ _ _ _ H))as[count Run].
 assert(Cursor:inferred_prefix_cursor parameters values owned root origin iw cfg(prefix_execution_context entry)initial
  (prefix_terminal_control entry)(count+0)(prefix_initial_control entry)).
 { rewrite Nat.add_0_r;econstructor;[exact Memory|exact Frame|exact Run]. }
 pose proof(proj2(inferred_prefix_cursor_follows_actual_prefix parameters schema values entries owned root origin iw cfg
  (prefix_execution_context entry)initial(prefix_terminal_control entry)Contract Parameters Direct Separate Origin Caller
  count 0(prefix_initial_control entry)memory(prefix_terminal_control entry)middle Cursor Memory Run))as Middle.
 destruct(IHInitialized RestFrames Middle)as[Later Last];split;[constructor;assumption|exact Last].
Qed.
Theorem framed_complete_prefix_initialization:forall parameters schema values entries owned root origin iw cfg initial plans memory final trails,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 observed_prefix_initialization iw cfg plans memory final trails->
 Forall(fun entry=>structured_control_frame root(inferred_write_environment parameters values owned)(prefix_initial_control entry))plans->
 NoDup(map prefix_entry_owner plans)->inferred_prefix_memory root origin initial memory->
 pending_write_frame iw cfg(initial_pending_publications trails)memory final/\
 Forall2(initialized_entry_trail parameters values owned root origin iw cfg initial)plans trails/\
 Forall2(fun entry events=>pending_owner_queue(prefix_entry_owner entry)(initial_pending_publications trails)=write_trail events)plans trails/\
 inferred_prefix_memory root origin initial final.
Proof.
 intros parameters schema values entries owned root origin iw cfg initial plans memory final trails
 Contract Parameters Direct Separate Origin Caller Paths Frames Distinct Memory.
 destruct(framed_prefix_initialization_trails parameters schema values entries owned root origin iw cfg initial plans memory final trails
  Contract Parameters Direct Separate Origin Caller Paths Frames Memory)as[Trails Final].
 split;[eapply prefix_initialization_pending_frame;exact Paths|];split;[exact Trails|];split;
 [eapply distinct_prefix_initialization_queues;[exact Paths|exact Distinct]|exact Final].
Qed.
