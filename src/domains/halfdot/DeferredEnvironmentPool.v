(** Actual advances and barrier releases retain setup-derived bindings. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredControlFrame collective.SingleBarrierCollective collective.SingleBarrierWaitingControl admission.MappedCollectiveAdmission.
From Kcert.Domains.halfdot Require Import DeferredEnvironmentFrame.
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
Variable P:launch_context->runtime_environment->Prop.
Definition deferred_environment_for physical control:=deferred_environment_frame iw(PhysicalContext limits physical)setup following(origin physical)(P physical)control.
Definition deferred_environment_boundary_for physical:=forall env,
 eval_pure_prefix iw(PhysicalContext limits physical)setup(origin physical)=Returned env->
 P physical env.
Definition deferred_environment_pool state:=Forall(fun thread=>deferred_environment_for(thread_context(collective_thread thread))(thread_state(collective_thread thread)))(collective_threads state).
Hypothesis Stable:forall physical,environment_frame_property(P physical).
Hypothesis NotBarrier:forall operation operands rest,following<>RegionDo(BarrierInstruction operation operands)rest.
Theorem deferred_environment_pool_advance:forall state selected next events,
 collective_settings state=settings->
 Forall(fun thread=>check_bound_launch_context limits(settings_shape settings)(thread_context(collective_thread thread))=Returned tt /\
 deferred_environment_boundary_for(thread_context(collective_thread thread)))(collective_threads state)->
 deferred_environment_pool state->traced_action(AdvanceThread selected)state=Returned(next,events)->deferred_environment_pool next.
Proof.
 intros state selected next events Settings Boundaries Pool Step.
 destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
 pose proof(proj1(Forall_forall _ _)Boundaries thread(nth_error_In _ _ At))as[Bound Boundary].
 pose proof(proj1(Forall_forall _ _)Pool thread(nth_error_In _ _ At))as Cap.
 assert(Physical:thread_context(collective_thread after)=thread_context(collective_thread thread))by(eapply step_collective_context;exact Local).
 subst next;cbn[deferred_environment_pool with_collective collective_threads];eapply single_barrier_replace_Forall;[exact Pool|].
 rewrite Physical;rewrite Settings in Local.
 destruct(actual_collective_step_arrival_or_thread_step _ _ _ _ _ _ Local)as[[Same Memory]|Actual].
 - rewrite Same;exact Cap.
 - eapply deferred_environment_frame_step;[apply Stable|exact(bound_context_execution _ _ _ Bound)|exact Boundary|exact Cap|exact Actual].
Qed.
Theorem deferred_environment_pool_release:forall state selected next events operation after,
 single_barrier_wait_pool operation after state->
 deferred_environment_pool state->traced_action(ReleaseBlock selected)state=Returned(next,events)->deferred_environment_pool next.
Proof.
 intros state selected next events operation after Waits Pool Step.
 destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
 subst next;cbn[deferred_environment_pool released_state with_collective collective_threads];apply Forall_map;apply Forall_forall;intros peer Member.
 pose proof(proj1(Forall_forall _ _)Pool peer Member)as Cap.
 unfold release_thread;destruct(N.eqb _ _)eqn:Same;[|exact Cap].
 destruct(collective_wait peer)as[waiting|]eqn:Waiting;[|exact Cap].
 destruct(proj1(Forall_forall _ _)Waits peer Member waiting Waiting)as[env[Control Resume]].
 cbn[collective_thread thread_context thread_state];rewrite Resume.
 unfold deferred_environment_for in Cap|-*;rewrite Control in Cap;eapply deferred_environment_frame_barrier_release;[exact NotBarrier|exact Cap].
Qed.
End Pool.
