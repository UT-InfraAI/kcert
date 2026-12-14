(** Local transformation facts survive collective scheduling and barrier release. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep Interleaving Barrier Trace Progress AttributedInvocation KernelArguments LaunchCoverage.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax rewrite.PureRewriteCollective rewrite.PureRewriteInitialization rewrite.RewriteFactFlow.
Import ListNotations.
Section Collective.
Context {rule}(systems:forall iw,rewrite_fact_system rule iw).
Definition rewrite_thread_flow settings thread:=
 rewrite_control_flow(systems(launch_index_width(settings_limits settings)))(thread_state(collective_thread thread))/\
 match collective_wait thread with None=>True|Some wait=>
 rewrite_control_flow(systems(launch_index_width(settings_limits settings)))(wait_resume wait)end.
Definition rewrite_state_flow state:=Forall(rewrite_thread_flow(collective_settings state))(collective_threads state).
Lemma rewrite_barrier_resume_flow:forall iw expected types operation operands next env rest,
 rewrite_control_flow(systems iw)(ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)next)env rest)->
 rewrite_control_flow(systems iw)(ThreadRunning expected types next env rest).
Proof.
 intros iw expected types operation operands next env rest[facts[Checked[Models Rest]]].
 cbn[rewrite_flow_check]in Checked;apply andb_true_iff in Checked as[Local Following].
 rewrite(rewrite_barrier_update _ _ _ _ _ _)in Following;exists facts;auto.
Qed.
Theorem rewrite_collective_thread_flow:forall settings capabilities thread memory next final,
 rewrite_thread_flow settings thread->step_collective_thread settings capabilities thread memory=Returned(next,final)->
 rewrite_thread_flow settings next.
Proof.
 intros settings capabilities[[context control]generation wait]memory next final[Current Waiting]Execute.
 unfold step_collective_thread in Execute;cbn[collective_thread thread_context collective_wait]in Execute.
 destruct(check_bound_launch_context _ _ _)as[[]|r| |r|r];cbn[bind_execution]in Execute;try discriminate.
 destruct wait;[discriminate|].
 destruct control as[expected types[kind ids|instruction following]env rest|];
 try destruct instruction;
 cbn[thread_state collective_thread]in Execute.
 all:try(destruct(step_thread _ _ _ _ _)as[[active after]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate;
 inversion Execute;subst;split;[eapply rewrite_flow_step;[exact Current|exact Step]|exact I]).
 destruct(_&&_);[|discriminate];destruct operands;[|discriminate];inversion Execute;subst;split;[exact Current|].
 eapply rewrite_barrier_resume_flow;exact Current.
Qed.
Lemma rewrite_replace_flow:forall settings threads index next,
 Forall(rewrite_thread_flow settings)threads->rewrite_thread_flow settings next->
 Forall(rewrite_thread_flow settings)(replace_collective index next threads).
Proof.
 intros settings threads;induction threads as[|thread threads IH];intros[|index]next All Next;cbn.
 - constructor.
 - constructor.
 - inversion All;subst;constructor;[exact Next|assumption].
 - inversion All;subst;constructor;[assumption|apply IH;assumption].
Qed.
Lemma rewrite_release_flow:forall settings block thread,
 rewrite_thread_flow settings thread->rewrite_thread_flow settings(release_thread block thread).
Proof.
 intros settings block thread Flow;destruct Flow as[Current Waiting].
 unfold release_thread;destruct(N.eqb _ _);[|split;assumption].
 destruct(collective_wait thread)as[wait|]eqn:Wait.
 - split;[exact Waiting|exact I].
 - split;[exact Current|rewrite Wait;exact I].
Qed.
Theorem rewrite_collective_action_flow:forall action state next,
 rewrite_state_flow state->collective_action action state=Returned next->rewrite_state_flow next.
Proof.
 intros[index|index]state next Flow Execute.
 - unfold collective_action,advance_collective in Execute;destruct(nth_error _ _)as[thread|]eqn:Member;[|discriminate].
   destruct(step_collective_thread _ _ _ _)as[[active memory]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate;
   inversion Execute;subst;apply rewrite_replace_flow;[exact Flow|].
   eapply rewrite_collective_thread_flow;[|exact Step];apply(proj1(Forall_forall _ _)Flow);eapply nth_error_In;exact Member.
 - unfold collective_action,release_block in Execute;destruct(nth_error _ _)as[thread|];[|discriminate];destruct(collective_wait _);[|discriminate];
   destruct(_&&_);[|discriminate];destruct(forallb _ _);[|discriminate];inversion Execute;subst.
   unfold rewrite_state_flow in *;cbn[collective_settings collective_threads with_collective];apply Forall_map;
   eapply Forall_impl;[|exact Flow];intros;apply rewrite_release_flow;assumption.
Qed.
Theorem rewrite_reachable_flow:forall initial state,
 rewrite_state_flow initial->reachable_collective initial state->rewrite_state_flow state.
Proof.
 intros initial state Initial Reach;induction Reach;[exact Initial|].
 eapply rewrite_collective_action_flow;[exact IHReach|].
 pose proof(traced_action_erasure action s)as Erase;rewrite H in Erase;exact(eq_sym Erase).
Qed.
Theorem rewrite_state_head_laws:forall state,rewrite_state_flow state->pure_state_laws rule state.
Proof.
 intros state Flow thread Member;pose proof(proj1(Forall_forall _ _)Flow thread Member)as[Current Waiting].
 apply(rewrite_flow_head_law(systems(launch_index_width(settings_limits(collective_settings state)))));exact Current.
Qed.
Theorem rewrite_reachable_head_laws:forall initial,rewrite_state_flow initial->
 forall state,reachable_collective initial state->pure_state_laws rule state.
Proof. intros;eapply rewrite_state_head_laws;eapply rewrite_reachable_flow;eassumption. Qed.
Theorem rewrite_attributed_initial_flow:forall settings capabilities body contexts parameters values caller declarations instances initial,
 rewrite_flow_check(systems(launch_index_width(settings_limits settings)))
  (rewrite_empty _ _ (systems(launch_index_width(settings_limits settings))))body=true->
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial->
 rewrite_state_flow initial.
Proof.
 intros settings capabilities body contexts parameters values caller declarations instances initial Checked Init.
 unfold initialize_attributed_invocation in Init.
 destruct(_&&_&&_&&_);[|discriminate];destruct(attach_arguments _ _)as[arguments|r| |r|r];
 cbn[bind_execution]in Init;try discriminate;destruct(check_arguments _ _ _ _);[|discriminate].
 destruct(attributed_participants _ _ _ _)as[participants|r| |r|r];cbn[bind_execution]in Init;try discriminate.
 apply initialize_full_launch_origin in Init as[Init _];apply pure_initial_barrier_record in Init;subst initial.
 unfold rewrite_state_flow;cbn[collective_settings collective_threads];apply Forall_map;apply Forall_forall.
 intros participant Member;split;[apply rewrite_initial_flow;exact Checked|exact I].
Qed.
End Collective.
