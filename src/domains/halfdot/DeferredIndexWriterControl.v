(** The output writer starts after a checked pure parent prefix. Before that
    boundary, actual prefix history supplies the state. After the boundary,
    exact SSA writer provenance survives ordinary steps and barrier release. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredControlFrame.
From Kcert.Analyses Require Import prefix.PurePrefixControlHistory.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
Import ListNotations.
Definition deferred_index_writer_control iw context setup following origin index left right a b root control:=
 actual_pure_prefix_history iw context setup following origin control \/
 index_writer_control_frame iw index left right a b root control.
Theorem deferred_index_writer_initial:forall iw context setup following origin index left right a b root,
 forallb pure_prefix_instruction setup=true->
 deferred_index_writer_control iw context setup following origin index left right a b root
 (initial_thread_control(fold_right RegionDo following setup)origin).
Proof. intros;left;exists [],setup,origin;cbn;auto. Qed.
Theorem deferred_index_writer_step:forall iw cfg context setup following origin index left right a b root control memory active final,
 left<>right->index_writer_regionb index(checked_index_add_writer index left right)root=true->
 check_execution_context iw context=Returned tt->
 (forall env,eval_pure_prefix iw context setup origin=Returned env->index_writer_control_frame iw index left right a b root(initial_thread_control following env))->
 deferred_index_writer_control iw context setup following origin index left right a b root control->
 step_thread iw cfg context control memory=Returned(active,final)->
 deferred_index_writer_control iw context setup following origin index left right a b root active.
Proof.
 intros iw cfg context setup following origin index left right a b root control memory active final Different Checked Context Boundary Cap Step.
 destruct Cap as[History|Writer].
 - destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _ History)as[[env Ready]|NotReady].
   + subst control;right;eapply checked_index_writer_control_step;[exact Different|exact Checked|exact Context| |exact Step].
     apply Boundary;eapply actual_pure_prefix_history_boundary;exact History.
   + left;exact(proj2(actual_pure_prefix_history_step _ _ _ _ _ _ _ _ _ _ Context History NotReady Step)).
 - right;eapply checked_index_writer_control_step;eassumption.
Qed.
Theorem deferred_index_writer_memory_event:forall iw cfg context setup following origin index left right a b root control memory event,
 (forall env,thread_access iw cfg context(initial_thread_control following env)memory=Returned None)->
 deferred_index_writer_control iw context setup following origin index left right a b root control->
 thread_access iw cfg context control memory=Returned(Some event)->
 index_writer_control_frame iw index left right a b root control.
Proof.
 intros iw cfg context setup following origin index left right a b root control memory event Boundary Cap Access.
 destruct Cap as[History|Writer];[|exact Writer].
 destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _ History)as[[env Ready]|NotReady].
 - subst control;pose proof(Boundary env)as Silent;unfold initial_thread_control in Silent;rewrite Silent in Access;discriminate.
 - rewrite(actual_pure_prefix_history_nonboundary_is_silent _ _ _ _ _ _ _ _ History NotReady)in Access;discriminate.
Qed.
Theorem pure_pending_prefix_cannot_have_barrier_head:forall iw context setup following origin expected types operation operands after env rest,
 (forall op args tail,following<>RegionDo(BarrierInstruction op args)tail)->
 ~actual_pure_prefix_history iw context setup following origin
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)after)env rest).
Proof.
 intros iw context setup following origin expected types operation operands after env rest Following
 (done&remaining&local&Syntax&Pure&Execute&Shape).
 destruct remaining as[|instruction remaining].
 - cbn[fold_right]in Shape;injection Shape as Expected Types Region Environment Rest.
   apply(Following operation operands after);exact(eq_sym Region).
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Head Tail].
   cbn[fold_right]in Shape;injection Shape as Expected Types Instruction Region Environment Rest.
   subst instruction;discriminate.
Qed.
Theorem deferred_index_writer_barrier_release:forall iw context setup following origin index left right a b root expected types operation operands after env rest,
 (forall op args tail,following<>RegionDo(BarrierInstruction op args)tail)->
 deferred_index_writer_control iw context setup following origin index left right a b root
 (ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)after)env rest)->
 deferred_index_writer_control iw context setup following origin index left right a b root(ThreadRunning expected types after env rest).
Proof.
 intros iw context setup following origin index left right a b root expected types operation operands after env rest Following[History|Writer].
 - exfalso;eapply pure_pending_prefix_cannot_have_barrier_head;eassumption.
 - right;eapply index_writer_barrier_release;exact Writer.
Qed.
