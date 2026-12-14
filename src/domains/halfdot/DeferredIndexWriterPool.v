(** Actual collective advances and exact barrier releases preserve a deferred
    source-index writer. Its setup boundary is discharged by the finite source
    parent factory, while pool transport needs no memory equivalence premise. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredControlFrame collective.SingleBarrierCollective collective.SingleBarrierWaitingControl admission.MappedCollectiveAdmission.
From Kcert.Domains.halfdot Require Import DeferredIndexWriterControl.
From Kcert.Analyses Require Import boolean.CheckedBooleanCollectiveControl.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
Import ListNotations.
Section Pool.
Variable settings:interleaving_settings.
Local Notation iw:=(launch_index_width(settings_limits settings)).
Local Notation cfg:=(settings_memory settings).
Local Notation limits:=(settings_limits settings).
Variable setup:list structured_instruction.
Variable following:structured_region.
Variable origin:launch_context->runtime_environment.
Variable index left right:nat.
Variable pitch:Z.
Variable root:structured_region.
Definition deferred_writer_for physical control:=deferred_index_writer_control iw(PhysicalContext limits physical)setup following(origin physical)index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root control.
Definition deferred_writer_boundary_for physical:=forall env,
 eval_pure_prefix iw(PhysicalContext limits physical)setup(origin physical)=Returned env->
 index_writer_control_frame iw index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root(initial_thread_control following env).
Definition deferred_writer_pool state:=Forall(fun thread=>deferred_writer_for(thread_context(collective_thread thread))(thread_state(collective_thread thread)))(collective_threads state).
Hypothesis Different:left<>right.
Hypothesis Checked:index_writer_regionb index(checked_index_add_writer index left right)root=true.
Hypothesis NotBarrier:forall operation operands rest,following<>RegionDo(BarrierInstruction operation operands)rest.
Theorem deferred_writer_pool_advance:forall state selected next events,
 collective_settings state=settings->
 Forall(fun thread=>check_bound_launch_context limits(settings_shape settings)(thread_context(collective_thread thread))=Returned tt /\
 deferred_writer_boundary_for(thread_context(collective_thread thread)))(collective_threads state)->
 deferred_writer_pool state->traced_action(AdvanceThread selected)state=Returned(next,events)->deferred_writer_pool next.
Proof.
 intros state selected next events Settings Boundaries Pool Step.
 destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
 pose proof(proj1(Forall_forall _ _)Boundaries thread(nth_error_In _ _ At))as[Bound Boundary].
 pose proof(proj1(Forall_forall _ _)Pool thread(nth_error_In _ _ At))as Cap.
 assert(Physical:thread_context(collective_thread after)=thread_context(collective_thread thread))by(eapply step_collective_context;exact Local).
 subst next;cbn[deferred_writer_pool with_collective collective_threads];eapply single_barrier_replace_Forall;[exact Pool|].
 rewrite Physical;rewrite Settings in Local.
 destruct(actual_collective_step_arrival_or_thread_step _ _ _ _ _ _ Local)as[[Same Memory]|Actual].
 - rewrite Same;exact Cap.
 - eapply deferred_index_writer_step;[exact Different|exact Checked|exact(bound_context_execution _ _ _ Bound)|exact Boundary|exact Cap|exact Actual].
Qed.
Theorem deferred_writer_pool_release:forall state selected next events operation after,
 single_barrier_wait_pool operation after state->
 deferred_writer_pool state->traced_action(ReleaseBlock selected)state=Returned(next,events)->deferred_writer_pool next.
Proof.
 intros state selected next events operation after Waits Pool Step.
 destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
 subst next;cbn[deferred_writer_pool released_state with_collective collective_threads];apply Forall_map;apply Forall_forall;intros peer Member.
 pose proof(proj1(Forall_forall _ _)Pool peer Member)as Cap.
 unfold release_thread;destruct(N.eqb _ _)eqn:Same;[|exact Cap].
 destruct(collective_wait peer)as[waiting|]eqn:Waiting;[|exact Cap].
 destruct(proj1(Forall_forall _ _)Waits peer Member waiting Waiting)as[env[Control Resume]].
 cbn[collective_thread thread_context thread_state];rewrite Resume.
 unfold deferred_writer_for in Cap|-*;rewrite Control in Cap;eapply deferred_index_writer_barrier_release;[exact NotBarrier|exact Cap].
Qed.
End Pool.
