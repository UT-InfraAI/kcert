(** A successful pure setup establishes a persistent environment property.
    Actual control history covers the prefix before that property is available. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixControlHistory execution.StructuredControlFrame.
From Kcert.Domains.halfdot Require Import DeferredIndexWriterControl.
Import ListNotations.
Definition deferred_environment_frame iw context setup following origin P control:=
 actual_pure_prefix_history iw context setup following origin control \/
 structured_control_frame following P control.
Theorem deferred_environment_frame_initial:forall iw context setup following origin P,
 forallb pure_prefix_instruction setup=true->
 deferred_environment_frame iw context setup following origin P
 (initial_thread_control(fold_right RegionDo following setup)origin).
Proof. intros;left;exists [],setup,origin;cbn;auto. Qed.
Theorem deferred_environment_frame_step:forall iw cfg context setup following origin P control memory active final,
 environment_frame_property P->check_execution_context iw context=Returned tt->
 (forall env,eval_pure_prefix iw context setup origin=Returned env->P env)->
 deferred_environment_frame iw context setup following origin P control->
 step_thread iw cfg context control memory=Returned(active,final)->
 deferred_environment_frame iw context setup following origin P active.
Proof.
 intros iw cfg context setup following origin P control memory active final Stable Context Boundary Cap Step.
 destruct Cap as[History|Frame].
 - destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _ History)as[[env Ready]|NotReady].
   + subst control;right;eapply structured_control_step_frame;[exact Stable|exact Context| |exact Step].
     apply structured_initial_control_frame;apply Boundary;eapply actual_pure_prefix_history_boundary;exact History.
   + left;exact(proj2(actual_pure_prefix_history_step _ _ _ _ _ _ _ _ _ _ Context History NotReady Step)).
 - right;eapply structured_control_step_frame;eassumption.
Qed.
Theorem deferred_environment_frame_at_barrier:forall iw context setup following origin P expected types operation operands after env rest,
 (forall op args tail,following<>RegionDo(BarrierInstruction op args)tail)->
 deferred_environment_frame iw context setup following origin P
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)after)env rest)->P env.
Proof.
 intros iw context setup following origin P expected types operation operands after env rest Following[History|Frame].
 - exfalso;eapply pure_pending_prefix_cannot_have_barrier_head;eassumption.
 - exact(proj1(proj2 Frame)).
Qed.
Theorem deferred_environment_frame_barrier_release:forall iw context setup following origin P expected types operation operands after env rest,
 (forall op args tail,following<>RegionDo(BarrierInstruction op args)tail)->
 deferred_environment_frame iw context setup following origin P
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)after)env rest)->
 deferred_environment_frame iw context setup following origin P(ThreadRunning expected types after env rest).
Proof.
 intros iw context setup following origin P expected types operation operands after env rest Following[History|Frame].
 - exfalso;eapply pure_pending_prefix_cannot_have_barrier_head;eassumption.
 - right;destruct Frame as[Part[Values Parents]];split;[eapply structured_region_part_next;exact Part|];split;assumption.
Qed.
