(** * Schedules of a launch over the epoch monitor (KCert #1697)

    Split out of PtxEpochBridge.v (#1703) so that PtxMbarPhases.v can use the schedules without the premise. The
    definitions are unchanged; PtxEpochBridge.v re-exports this file. Definitions only: no hardware hypothesis. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
Import ListNotations.

(** The role whose program contains the action; barriers and TMA completions belong to no single role. *)
Definition act_role (a : epoch_action) : option role_id :=
  match a with
  | ActGenericWrite r _ | ActGenericRead r _ | ActScalarRegRead r _ | ActScalarRegWrite r _
  | ActCpAsyncIssue r _ | ActCpAsyncCommit r | ActCpAsyncWait r _ | ActFenceProxyAsync r _
  | ActWgmmaFence r | ActWgmmaIssue r _ _ | ActWgmmaCommit r | ActWgmmaWait r _
  | ActBulkStoreIssue r _ | ActBulkCommit r | ActBulkWait r _ | ActMbarInit r _ _ | ActFenceMbarInit r
  | ActMbarExpectTx r _ _ _ | ActMbarTmaIssue r _ _ | ActMbarArrive r _ _ _ | ActMbarTryWait r _ _ _
  | ActVoteStore r _ _ _ _ | ActVoteRead r _ _ _ | ActMbarArriveWarps r _ => Some r
  | ActBarSync _ _ _ | ActMbarTmaComplete _ | ActClusterSync _ _ => None
  end.

(** ** Schedules of a launch *)
Definition role_progs := role_id -> list epoch_action.
Definition set_prog (p : role_progs) (r : role_id) (l : list epoch_action) : role_progs :=
  fun r' => if Nat.eqb r' r then l else p r'.
Definition pass_barrier (p : role_progs) (ps : list role_id) : role_progs :=
  fun r => if nat_in_list r ps then tl (p r) else p r.

(** [bridge_ready st p a p']: [a] can be the next action. A role does its next action; a barrier is passed when every
    participant is at it; a TMA completes while one is outstanding. *)
Inductive bridge_ready (st : epoch_state) (p : role_progs) : epoch_action -> role_progs -> Prop :=
| ReadyRole : forall r a rest, p r = a :: rest -> act_role a = Some r -> bridge_ready st p a (set_prog p r rest)
| ReadyBar : forall b ps n, ps <> [] -> (forall r, In r ps -> exists rest, p r = ActBarSync b ps n :: rest) ->
    bridge_ready st p (ActBarSync b ps n) (pass_barrier p ps)
(* #1702 Part 2: the cluster barrier is passed when every role is at it. *)
| ReadyCluster : forall ps n, ps <> [] -> (forall r, In r ps -> exists rest, p r = ActClusterSync ps n :: rest) ->
    bridge_ready st p (ActClusterSync ps n) (pass_barrier p ps)
| ReadyTma : forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb ->
    bridge_ready st p (ActMbarTmaComplete m) p.

Inductive bridge_sched : epoch_state -> role_progs -> list epoch_action -> epoch_state -> role_progs -> Prop :=
| SchedNil : forall st p, bridge_sched st p [] st p
| SchedCons : forall st p a st1 p1 acts st2 p2,
    bridge_ready st p a p1 -> epoch_step st a = Some st1 -> bridge_sched st1 p1 acts st2 p2 ->
    bridge_sched st p (a :: acts) st2 p2.

(** The monitor accepts every schedule: no reachable next action is an error (a [try_wait] may block). *)
Definition bridge_safe (st0 : epoch_state) (p0 : role_progs) : Prop :=
  forall acts st p a p', bridge_sched st0 p0 acts st p -> bridge_ready st p a p' ->
  epoch_step_outcome st a <> StepErr.
