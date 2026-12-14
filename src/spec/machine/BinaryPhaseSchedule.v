(** * Binary completion bounds for the existing phase scheduler.
    Chunks stop at completion and keep counters in binary. No unary expansion
    of the full index-range bound is needed by extracted execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import Interleaving Barrier Trace CollectiveRank PhaseSchedule.
Import ListNotations.

Definition phase_chunk_join
  (first:execution_outcome (list barrier_action*(barrier_state*list machine_event)))
  (next:barrier_state->execution_outcome (list barrier_action*(barrier_state*list machine_event))) :=
  bind_execution first (fun '(front,(middle,events))=>
    bind_execution (next middle) (fun '(back,(final,later))=>
      Returned (front++back,(final,events++later)))).
Definition phase_chunk_step state := match phase_choice state with
  | None=>Returned ([],(state,[]))
  | Some action=>bind_execution (traced_action action state)
      (fun '(next,events)=>Returned ([action],(next,events))) end.
Fixpoint phase_chunk_nat fuel state := match fuel with
  | O=>Returned ([],(state,[]))
  | S rest=>phase_chunk_join (phase_chunk_step state) (phase_chunk_nat rest) end.
Lemma phase_chunk_nat_finished : forall fuel state,
  phase_choice state=None -> phase_chunk_nat fuel state=Returned ([],(state,[])).
Proof.
  induction fuel;intros state E;[reflexivity|].
  cbn [phase_chunk_nat];unfold phase_chunk_join,phase_chunk_step;rewrite E;cbn [bind_execution].
  rewrite IHfuel by exact E;reflexivity.
Qed.
Lemma phase_chunk_nat_add : forall first second state,
  phase_chunk_nat (first+second) state=
    phase_chunk_join (phase_chunk_nat first state) (phase_chunk_nat second).
Proof.
  induction first;intros second state.
  - cbn [Nat.add phase_chunk_nat];unfold phase_chunk_join;cbn [bind_execution].
    destruct (phase_chunk_nat second state) as [[schedule [final events]]|r| |r|r];reflexivity.
  - cbn [Nat.add phase_chunk_nat];unfold phase_chunk_join,phase_chunk_step.
  destruct (phase_choice state) as [action|] eqn:Ec.
    + destruct (traced_action action state) as [[middle events]|r| |r|r] eqn:E;
      cbn [bind_execution];try reflexivity.
    rewrite IHfirst;unfold phase_chunk_join.
    destruct (phase_chunk_nat first middle) as [[front [after earlier]]|r| |r|r];
      cbn [bind_execution];try reflexivity.
    destruct (phase_chunk_nat second after) as [[back [final later]]|r| |r|r];
      cbn [bind_execution];try reflexivity.
    rewrite !app_assoc;reflexivity.
    + cbn [bind_execution].
    rewrite !phase_chunk_nat_finished by exact Ec;cbn [bind_execution].
    rewrite phase_chunk_nat_finished by exact Ec;reflexivity.
Qed.

Fixpoint phase_chunk_binary (fuel:positive) state := match phase_choice state with
  | None=>Returned ([],(state,[]))
  | Some _=>match fuel with
    | xH=>phase_chunk_step state
    | xO half=>phase_chunk_join (phase_chunk_binary half state) (phase_chunk_binary half)
    | xI half=>phase_chunk_join (phase_chunk_step state) (fun middle=>
        phase_chunk_join (phase_chunk_binary half middle) (phase_chunk_binary half)) end end.
Theorem phase_chunk_binary_equation : forall fuel state,
  phase_chunk_binary fuel state=phase_chunk_nat (Pos.to_nat fuel) state.
Proof.
  induction fuel as [half IH|half IH|];intros state.
  all: cbn [phase_chunk_binary];destruct (phase_choice state) as [action|] eqn:Ec.
  all: try (rewrite phase_chunk_nat_finished by exact Ec;reflexivity).
  - rewrite Pos2Nat.inj_xI.
    replace (S (2*Pos.to_nat half)) with (S (Pos.to_nat half+Pos.to_nat half)) by lia.
    cbn [phase_chunk_nat];unfold phase_chunk_join,phase_chunk_step;rewrite Ec.
    destruct (traced_action action state) as [[middle events]|r| |r|r];cbn [bind_execution];try reflexivity.
    rewrite phase_chunk_nat_add;unfold phase_chunk_join;rewrite IH.
    destruct (phase_chunk_nat (Pos.to_nat half) middle) as [[front [after earlier]]|r| |r|r];
      cbn [bind_execution];try reflexivity.
    rewrite IH;reflexivity.
  - rewrite Pos2Nat.inj_xO.
    replace (2*Pos.to_nat half)%nat with (Pos.to_nat half+Pos.to_nat half)%nat by lia.
    rewrite phase_chunk_nat_add;unfold phase_chunk_join;rewrite IH.
    destruct (phase_chunk_nat (Pos.to_nat half) state) as [[front [after earlier]]|r| |r|r];
      cbn [bind_execution];try reflexivity.
    rewrite IH;reflexivity.
  - change (phase_chunk_step state=phase_chunk_join (phase_chunk_step state) (phase_chunk_nat 0)).
    unfold phase_chunk_join;destruct (phase_chunk_step state) as [[front [after events]]|r| |r|r];
      cbn [phase_chunk_nat bind_execution];try reflexivity.
    rewrite !app_nil_r;reflexivity.
Qed.

Lemma successful_phase_schedule_chunk : forall fuel state schedule final events,
  run_phase_schedule fuel state=Returned (schedule,(final,events)) ->
  phase_chunk_nat fuel state=Returned (schedule,(final,events)) /\ phase_choice final=None.
Proof.
  induction fuel;intros state schedule final events E;cbn [run_phase_schedule] in E.
  - destruct (phase_choice state) eqn:Ec;[discriminate|].
    inversion E;subst;split;[reflexivity|exact Ec].
  - destruct (phase_choice state) as [action|] eqn:Ec.
    + destruct (traced_action action state) as [[middle earlier]|r| |r|r] eqn:Et;
        cbn [bind_execution] in E;try discriminate.
      destruct (run_phase_schedule fuel middle) as [[back [after later]]|r| |r|r] eqn:Er;
        cbn [bind_execution] in E;try discriminate.
      inversion E;subst;destruct (IHfuel _ _ _ _ Er) as [Echunk Efinished].
      split;[|exact Efinished].
      cbn [phase_chunk_nat];unfold phase_chunk_join,phase_chunk_step;rewrite Ec,Et;cbn [bind_execution].
      rewrite Echunk;reflexivity.
    + inversion E;subst;split;[apply phase_chunk_nat_finished;exact Ec|exact Ec].
Qed.
Lemma finished_phase_chunk_schedule : forall fuel state schedule final events,
  phase_chunk_nat fuel state=Returned (schedule,(final,events)) -> phase_choice final=None ->
  run_phase_schedule fuel state=Returned (schedule,(final,events)).
Proof.
  induction fuel;intros state schedule final events E Ef.
  - cbn [phase_chunk_nat] in E;inversion E;subst;cbn [run_phase_schedule];rewrite Ef;reflexivity.
  - cbn [phase_chunk_nat] in E;unfold phase_chunk_join,phase_chunk_step in E.
    destruct (phase_choice state) as [action|] eqn:Ec.
    + destruct (traced_action action state) as [[middle earlier]|r| |r|r] eqn:Et;
        cbn [bind_execution] in E;try discriminate.
      destruct (phase_chunk_nat fuel middle) as [[back [after later]]|r| |r|r] eqn:Er;
        cbn [bind_execution] in E;try discriminate.
      inversion E;subst;cbn [run_phase_schedule];rewrite Ec,Et;cbn [bind_execution].
      rewrite (IHfuel _ _ _ _ Er Ef);reflexivity.
    + cbn [bind_execution] in E;rewrite phase_chunk_nat_finished in E by exact Ec.
      inversion E;subst;cbn [run_phase_schedule];rewrite Ec;reflexivity.
Qed.
Definition run_binary_phase_schedule fuel state :=
  let chunk:=match fuel with N0=>Returned ([],(state,[])) | Npos positive=>phase_chunk_binary positive state end in
  bind_execution chunk (fun '(schedule,(final,events))=>match phase_choice final with
    | None=>Returned (schedule,(final,events)) | Some _=>Exhausted end).
Theorem successful_binary_phase_schedule : forall fuel state schedule final events,
  run_binary_phase_schedule fuel state=Returned (schedule,(final,events)) <->
  run_phase_schedule (N.to_nat fuel) state=Returned (schedule,(final,events)).
Proof.
  intros fuel state schedule final events;unfold run_binary_phase_schedule.
  assert (Echunk:(match fuel with N0=>Returned ([],(state,[])) | Npos p=>phase_chunk_binary p state end)=
    phase_chunk_nat (N.to_nat fuel) state) by (destruct fuel;[reflexivity|apply phase_chunk_binary_equation]).
  rewrite Echunk;split.
  - destruct (phase_chunk_nat _ _) as [[front [after earlier]]|r| |r|r] eqn:Er;
      cbn [bind_execution];try discriminate.
    destruct (phase_choice after) eqn:Ef;[discriminate|];intros E;inversion E;subst.
    eapply finished_phase_chunk_schedule;[exact Er|exact Ef].
  - intros E;destruct (successful_phase_schedule_chunk _ _ _ _ _ E) as [Er Ef].
    rewrite Er;cbn [bind_execution];rewrite Ef;reflexivity.
Qed.
