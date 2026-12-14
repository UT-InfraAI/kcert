(** Exact collective transitions preserve memory and access/publication traces. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax rewrite.PureRewriteThread.
Import ListNotations.
Lemma pure_forallb_map:forall A B(f:B->bool)(g:A->B)xs,
 forallb f(map g xs)=forallb(fun x=>f(g x))xs.
Proof. intros;induction xs;cbn;congruence. Qed.
Lemma pure_forallb_ext:forall A(f g:A->bool)xs,
 (forall x,f x=g x)->forallb f xs=forallb g xs.
Proof. intros A f g xs Equal;induction xs;cbn;[reflexivity|rewrite Equal,IHxs;reflexivity]. Qed.
Section Transport.
Variable rule:pure_rewrite_map.
Definition pure_thread_law settings thread memory:=pure_head_law rule
 (launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)(thread_context(collective_thread thread)))
 (thread_state(collective_thread thread))memory.
Definition pure_state_laws state:=forall thread,In thread(collective_threads state)->
 pure_thread_law(collective_settings state)thread(collective_memory state).
Lemma pure_block:forall thread,block_of_thread(pure_thread rule thread)=block_of_thread thread.
Proof. reflexivity. Qed.
Lemma pure_owners:forall threads,collective_owners(map(pure_thread rule)threads)=collective_owners threads.
Proof. intros;unfold collective_owners,pool_owners;rewrite !map_map;reflexivity. Qed.
Lemma pure_block_participants:forall block threads,
 block_participants block(map(pure_thread rule)threads)=map(pure_thread rule)(block_participants block threads).
Proof. intros block threads;unfold block_participants;induction threads;cbn[filter map];[reflexivity|];
 rewrite pure_block;destruct(N.eqb _ _);cbn[map];rewrite IHthreads;reflexivity. Qed.
Lemma pure_waiting_matches:forall occurrence thread,
 waiting_matches occurrence(pure_thread rule thread)=waiting_matches occurrence thread.
Proof. intros occurrence [[] generation [wait|]];reflexivity. Qed.
Lemma pure_release_thread:forall block thread,
 release_thread block(pure_thread rule thread)=pure_thread rule(release_thread block thread).
Proof. intros block [[] generation wait];unfold release_thread;rewrite pure_block;
 destruct(N.eqb _ _);[destruct wait|];reflexivity. Qed.
Lemma pure_replace:forall index next threads,
 replace_collective index(pure_thread rule next)(map(pure_thread rule)threads)=map(pure_thread rule)(replace_collective index next threads).
Proof. intros index next threads;revert index;induction threads;intros [];cbn;congruence. Qed.
Lemma pure_with_collective:forall state threads memory publications,
 with_collective(pure_state rule state)(map(pure_thread rule)threads)memory publications=
 pure_state rule(with_collective state threads memory publications).
Proof. reflexivity. Qed.
Theorem contextual_step_collective_thread:forall settings capabilities thread memory,
 pure_thread_law settings thread memory->
 step_collective_thread settings capabilities(pure_thread rule thread)memory=
 pure_outcome(fun '(next,memory)=>(pure_thread rule next,memory))(step_collective_thread settings capabilities thread memory).
Proof.
 intros settings capabilities [[context control]generation wait] memory Law.
 pose proof(contextual_step_thread rule(launch_index_width(settings_limits settings))(settings_memory settings)
  (PhysicalContext(settings_limits settings)context)control memory Law)as Step.
 unfold step_collective_thread;cbn[pure_thread pure_physical collective_thread thread_context collective_wait].
 destruct(check_bound_launch_context _ _ _)as[[]|r| |r|r];try reflexivity;cbn[bind_execution].
 destruct wait;[reflexivity|];cbn[option_map].
 destruct control as[expected types [kind values|instruction following] env continuation|].
 3:cbn -[step_thread pure_outcome pure_region pure_continuation] in Step|-*;rewrite Step at 1;match type of Step with | _ = pure_outcome _ ?original=>destruct original as[[next after]|r| |r|r]end;reflexivity.
 1:cbn -[step_thread pure_outcome pure_continuation] in Step|-*;rewrite Step at 1;match type of Step with | _ = pure_outcome _ ?original=>destruct original as[[next after]|r| |r|r]end;reflexivity.
 destruct instruction;cbn -[step_thread pure_outcome pure_continuation]in Step|-*;
 try (destruct(pure_scalar_rule rule following result operation operands)eqn:Scalar);
 try (destruct(pure_float_rule rule following result operation operands)eqn:Float).
 all:try(cbn -[step_thread pure_outcome pure_continuation] in Step|-*;rewrite Step at 1;match type of Step with | _ = pure_outcome _ ?original=>destruct original as[[next after]|r| |r|r]end;reflexivity).
 cbn[pure_control pure_region pure_instruction];destruct(_&&_);[|reflexivity];destruct operands;[|reflexivity].
 rewrite pure_active_indices;reflexivity.
Qed.
Theorem contextual_advance_collective:forall index state,
 pure_state_laws state->
 advance_collective index(pure_state rule state)=pure_outcome(pure_state rule)(advance_collective index state).
Proof.
 intros index state Laws;unfold advance_collective;cbn[pure_state collective_threads collective_settings collective_capabilities collective_memory collective_publications].
 rewrite nth_error_map;destruct(nth_error _ _)as[thread|]eqn:Member;[|reflexivity];cbn[option_map].
 rewrite(contextual_step_collective_thread _ _ _ _(Laws thread(nth_error_In _ _ Member)));destruct(step_collective_thread _ _ _ _)as[[next memory]|r| |r|r];try reflexivity;
 cbn[pure_outcome bind_execution];rewrite pure_replace;reflexivity.
Qed.
Theorem pure_release_block:forall index state,
 release_block index(pure_state rule state)=pure_outcome(pure_state rule)(release_block index state).
Proof.
 intros;unfold release_block;cbn[pure_state collective_threads collective_settings collective_capabilities collective_memory collective_publications].
 rewrite nth_error_map;destruct(nth_error _ _)as[thread|];[|reflexivity];cbn[option_map].
 change(collective_wait(pure_thread rule thread))with(option_map(pure_wait rule)(collective_wait thread)).
 destruct(collective_wait thread)as[wait|];[|reflexivity];cbn[option_map pure_wait wait_occurrence].
 rewrite pure_block,pure_owners,pure_block_participants.
 rewrite pure_forallb_map;assert(Matches:forallb(fun x=>waiting_matches(wait_occurrence wait)(pure_thread rule x))
  (block_participants(block_of_thread thread)(collective_threads state))=
 forallb(waiting_matches(wait_occurrence wait))(block_participants(block_of_thread thread)(collective_threads state))).
 { apply pure_forallb_ext;apply pure_waiting_matches. }
 rewrite Matches;clear Matches;destruct(_&&_);[|reflexivity];destruct(forallb _ _);[|reflexivity];cbn[pure_outcome bind_execution].
 assert(Release:map(release_thread(block_of_thread thread))(map(pure_thread rule)(collective_threads state))=
  map(pure_thread rule)(map(release_thread(block_of_thread thread))(collective_threads state))).
 { rewrite !map_map;apply map_ext;apply pure_release_thread. }
 rewrite Release,pure_owners;reflexivity.
Qed.
Theorem contextual_collective_action:forall action state,
 pure_state_laws state->
 collective_action action(pure_state rule state)=pure_outcome(pure_state rule)(collective_action action state).
Proof. intros [] state Laws;[apply contextual_advance_collective;exact Laws|apply pure_release_block]. Qed.
Theorem pure_action_events:forall action state next,
 action_events action(pure_state rule state)(pure_state rule next)=action_events action state next.
Proof.
 intros [] state next;[|reflexivity];unfold action_events;cbn[pure_state collective_threads collective_settings collective_memory];
 rewrite nth_error_map;destruct(nth_error _ _);[|reflexivity];cbn[option_map pure_thread pure_physical collective_thread thread_context thread_state];
 rewrite pure_thread_access;reflexivity.
Qed.
Theorem contextual_traced_action:forall action state,
 pure_state_laws state->
 traced_action action(pure_state rule state)=
 pure_outcome(fun '(next,events)=>(pure_state rule next,events))(traced_action action state).
Proof.
 intros action state Laws;unfold traced_action;rewrite(contextual_collective_action _ _ Laws);destruct(collective_action _ _)as[next|r| |r|r];try reflexivity;
 cbn[pure_outcome bind_execution];rewrite pure_action_events;destruct(action_events _ _ _);reflexivity.
Qed.
End Transport.

Lemma closed_pure_state_laws:forall(rule:pure_rewrite)state,pure_state_laws rule state.
Proof. intros rule state thread Member;apply closed_pure_head_law. Qed.
Theorem pure_step_collective_thread:forall(rule:pure_rewrite)settings capabilities thread memory,
 step_collective_thread settings capabilities(pure_thread rule thread)memory=
 pure_outcome(fun '(next,memory)=>(pure_thread rule next,memory))(step_collective_thread settings capabilities thread memory).
Proof. intros;apply contextual_step_collective_thread;apply closed_pure_head_law. Qed.
Theorem pure_advance_collective:forall(rule:pure_rewrite)index state,
 advance_collective index(pure_state rule state)=pure_outcome(pure_state rule)(advance_collective index state).
Proof. intros;apply contextual_advance_collective;apply closed_pure_state_laws. Qed.
Theorem pure_collective_action:forall(rule:pure_rewrite)action state,
 collective_action action(pure_state rule state)=pure_outcome(pure_state rule)(collective_action action state).
Proof. intros;apply contextual_collective_action;apply closed_pure_state_laws. Qed.
Theorem pure_traced_action:forall(rule:pure_rewrite)action state,
 traced_action action(pure_state rule state)=pure_outcome(fun '(next,events)=>(pure_state rule next,events))(traced_action action state).
Proof. intros;apply contextual_traced_action;apply closed_pure_state_laws. Qed.
Theorem pure_run_trace:forall(rule:pure_rewrite)schedule state,
 run_trace schedule(pure_state rule state)=
 pure_outcome(fun '(next,events)=>(pure_state rule next,events))(run_trace schedule state).
Proof.
 intros rule;induction schedule as[|action rest IH];intros;[reflexivity|];cbn[run_trace];rewrite pure_traced_action;
 destruct(traced_action _ _)as[[next events]|r| |r|r];try reflexivity;cbn[pure_outcome bind_execution];rewrite IH;
 destruct(run_trace _ _)as[[final tail]|r| |r|r];reflexivity.
Qed.
