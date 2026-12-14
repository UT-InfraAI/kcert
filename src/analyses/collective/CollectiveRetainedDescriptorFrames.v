(** Descriptor predicates follow actual collective steps, arrivals, and releases. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace Progress PhaseAdmission FixedViews
 OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import boolean.RetainedDescriptorFrames.
Import ListNotations.
Definition retained_thread_descriptor_frame P thread:=
 retained_control_views P(thread_state(collective_thread thread))/\
 match collective_wait thread with None=>True|Some wait=>retained_control_views P(wait_resume wait)end.
Definition retained_collective_descriptor_frame P state:=Forall(retained_thread_descriptor_frame P)(collective_threads state).
Theorem retained_collective_step_descriptor_frame:forall P settings capabilities thread memory next final,
 retained_thread_descriptor_frame P thread->step_collective_thread settings capabilities thread memory=Returned(next,final)->
 retained_thread_descriptor_frame P next.
Proof.
 intros P settings capabilities[[context control]generation wait]memory next final[Control Resume]Step.
 unfold step_collective_thread in Step;cbn[collective_thread thread_context collective_wait thread_state]in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct wait as[wait|];[discriminate|].
 destruct control as[expected types region env continuation|].
 - destruct region as[kind ids|instruction following].
   + destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Step;try discriminate.
     inversion Step;subst;split;[eapply retained_step_thread_views;[exact Control|exact Run]|exact I].
   + destruct instruction.
     all:try(destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Step;try discriminate;
       inversion Step;subst;split;[eapply retained_step_thread_views;[exact Control|exact Run]|exact I]).
     destruct(_&&_);[|discriminate];destruct operands;[|discriminate];injection Step as <- <-.
     split;[exact Control|];destruct Control as[Checked[Environment Rest]];
     split;[exact Checked|split;assumption].
 - destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Step;try discriminate.
   inversion Step;subst;split;[eapply retained_step_thread_views;[exact Control|exact Run]|exact I].
Qed.
Theorem retained_release_thread_descriptor_frame:forall P block thread,
 retained_thread_descriptor_frame P thread->retained_thread_descriptor_frame P(release_thread block thread).
Proof.
 intros P block thread[Control Resume];unfold release_thread.
 destruct(N.eqb _ _);[|split;assumption];destruct(collective_wait thread)as[wait|]eqn:Wait.
 - split;[exact Resume|exact I].
 - split;[exact Control|rewrite Wait;exact I].
Qed.
Theorem retained_collective_action_descriptor_frame:forall P state action next events,
 retained_collective_descriptor_frame P state->traced_action action state=Returned(next,events)->retained_collective_descriptor_frame P next.
Proof.
 intros P state[index|index]next events All Action.
 - destruct(traced_advance_origin _ _ _ _ Action)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   assert(One:retained_thread_descriptor_frame P thread)by(apply(proj1(Forall_forall _ _)All);eapply nth_error_In;exact At).
   subst next;cbn[retained_collective_descriptor_frame with_collective collective_threads].
   apply replace_collective_Forall;[exact All|eapply retained_collective_step_descriptor_frame;eassumption].
 - destruct(traced_release_origin _ _ _ _ Action)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
   subst next;cbn[retained_collective_descriptor_frame released_state with_collective collective_threads];apply Forall_map.
   apply Forall_forall;intros peer Member;apply retained_release_thread_descriptor_frame;apply(proj1(Forall_forall _ _)All);exact Member.
Qed.
Theorem retained_collective_reachable_descriptor_frame:forall P initial state,
 retained_collective_descriptor_frame P initial->reachable_collective initial state->retained_collective_descriptor_frame P state.
Proof.
 intros P initial state Initial Reach;induction Reach;[exact Initial|eapply retained_collective_action_descriptor_frame;eassumption].
Qed.
Theorem retained_collective_frame_layouts:forall state,
 retained_collective_descriptor_frame descriptor_injective state->state_layouts_valid state.
Proof.
 intros state All;apply Forall_forall;intros thread Member;apply(proj1(Forall_forall _ _)All)in Member;destruct Member as[Control Resume].
 unfold thread_layouts_valid;destruct(thread_state(collective_thread thread))as[expected types body env rest|];[|exact I].
 destruct Control as[Checked[Environment Continuation]];intros id descriptor Known;exact(Environment id(MemrefBinding descriptor)Known).
Qed.
Theorem retained_collective_reachable_layouts:forall initial state,
 retained_collective_descriptor_frame descriptor_injective initial->reachable_collective initial state->state_layouts_valid state.
Proof.
 intros initial state Initial Reach;apply retained_collective_frame_layouts;eapply retained_collective_reachable_descriptor_frame;eassumption.
Qed.
Theorem retained_initial_control_descriptor_frame:forall P root environment,
 retained_fixed_views_region root=true->environment_views P environment->
 retained_control_views P(initial_thread_control root environment).
Proof. intros;split;[assumption|split;[assumption|exact I]]. Qed.
