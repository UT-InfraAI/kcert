(** Global-write coverage composes over arbitrary successful collective traces. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import Barrier Trace Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
Import ListNotations.
Theorem actual_collective_run_output_coverage:forall slots initial,
 (forall state,reachable_collective initial state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 global_write_output_coverage slots event)->
 forall schedule state final events,reachable_collective initial state->run_trace schedule state=Returned(final,events)->
 Forall(machine_event_output_coverage slots)events.
Proof.
 intros slots initial Covered schedule;induction schedule as[|action rest IH];intros state final events Reach Run.
 - cbn[run_trace]in Run;inversion Run;constructor.
 - cbn[run_trace]in Run.
   destruct(traced_action action state)as[[middle first]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[last later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst last events;apply Forall_app;split.
   + apply Forall_forall;intros event Member;destruct event as[access|publication];[|exact I].
     destruct action as[selected|selected].
     * exact(Covered state Reach selected middle first access Step Member).
     * destruct(traced_release_origin _ _ _ _ Step)as[thread[wait[At[Wait[Guards[AllWait[Next Events]]]]]]].
       rewrite Events in Member;cbn in Member;destruct Member as[Same|Empty];[discriminate|contradiction].
   + eapply IH;[eapply ReachAction;[exact Reach|exact Step]|exact Tail].
Qed.
