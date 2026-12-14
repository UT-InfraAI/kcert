(** * Proxy fences before a TMA refill: examples of the check (KCert #1702 Part 2, Option A)

    A TMA write into a shared-memory slot races with every generic access of that slot that the TMA issue is not
    ordered after across proxies. The generic reader or writer must run a full [fence.proxy.async] after its access
    and before the release (the arrive) that the TMA issuer waits on. The examples below fix the rule at both levels.

    - The role machine ([epoch_step]) keeps the unfenced generic reads in [es_unfenced] and refuses a TMA into a slot
      with an entry ([slot_reads_fenced]); it refuses a TMA into a slot whose last write is a generic store of a role
      not fenced since ([slot_store_fenced]).
    - The thread machine ([thread_phased], through [search]) also asks the issuing thread to know a fence of each
      reader taken after that read ([kn_rf]) and of the last generic writer ([knows_store_fence]). A fence the issuer
      learned from an earlier iteration does not count.

    Roles: 0 is the producer (its elected thread expects and issues), 1 the consumer. Slot 0 is the TMA box,
    mbarrier 0 is full (count 1, with tx), mbarrier 1 is empty (count 128: every consumer thread arrives). *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import MbarPhaseSound MbarPhaseExamples.
Import ListNotations.

(** ** The role machine, on one interleaving *)
Fixpoint run (st : epoch_state) (l : list epoch_action) : option epoch_state :=
  match l with
  | [] => Some st
  | a :: l' => match epoch_step st a with Some st' => run st' l' | None => None end
  end.
Definition role_ok (roles slots : nat) (l : list epoch_action) : bool :=
  match run (init_epoch_state roles slots (fun _ => 128)) l with Some _ => true | None => false end.

Definition pinit : list epoch_action := [ActMbarInit 0 0 1; ActMbarInit 0 1 128; ActFenceMbarInit 0; bar 0 [0; 1]].
Definition issue : list epoch_action := [ActMbarExpectTx 0 0 1 true; ActMbarTmaIssue 0 0 [0]].
Definition land (ph : bool) : list epoch_action := [ActMbarTmaComplete 0; ActMbarTryWait 1 0 ph false].
Definition refill (ph : bool) : list epoch_action := ActMbarTryWait 0 1 ph true :: issue.
Definition release : epoch_action := ActMbarArrive 1 1 1 false.
Definition fence : epoch_action := ActFenceProxyAsync 1 false.

(** The consumer reads the box, releases it and the producer refills it. [body] is what the consumer does between its
    read and the refill. *)
Definition read_refill (body : list epoch_action) : list epoch_action :=
  pinit ++ issue ++ land false ++ [ActGenericRead 1 0] ++ body ++ refill false.

Example role_read_unfenced_refused : role_ok 2 1 (read_refill [release]) = false.
Proof. vm_compute. reflexivity. Qed.
(** The elected thread's fence clears nothing. *)
Example role_read_elected_fence_refused : role_ok 2 1 (read_refill [ActFenceProxyAsync 1 true; release]) = false.
Proof. vm_compute. reflexivity. Qed.
(** Accepted: read, full fence, then release. *)
Example role_read_fence_accepted : role_ok 2 1 (read_refill [fence; release]) = true.
Proof. vm_compute. reflexivity. Qed.
(** Stale: the first round fences, the second read does not; the second refill is refused. *)
Example role_read_stale_refused :
  role_ok 2 1 (read_refill [fence; release] ++ land true ++ [ActGenericRead 1 0; release] ++ refill true) = false.
Proof. vm_compute. reflexivity. Qed.
Example role_read_twice_fenced_accepted :
  role_ok 2 1 (read_refill [fence; release] ++ land true ++ [ActGenericRead 1 0; fence; release] ++ refill true) = true.
Proof. vm_compute. reflexivity. Qed.

(** A generic store into the slot, then a TMA overwrite: the store needs a full fence of its role too. *)
Definition store_refill (body : list epoch_action) : list epoch_action :=
  pinit ++ issue ++ land false ++ body ++ refill false.
Example role_store_unfenced_refused : role_ok 2 1 (store_refill [ActGenericWrite 1 0; release]) = false.
Proof. vm_compute. reflexivity. Qed.
Example role_store_fence_accepted : role_ok 2 1 (store_refill [ActGenericWrite 1 0; fence; release]) = true.
Proof. vm_compute. reflexivity. Qed.
(** Stale: a store after the fence is not covered by it. *)
Example role_store_after_fence_refused :
  role_ok 2 1 (store_refill [ActGenericWrite 1 0; fence; ActGenericWrite 1 0; release]) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** The thread machine, over every schedule *)
Definition prod_prog (rounds : nat) : list epoch_action :=
  pinit ++ issue ++ flat_map (fun g => refill (Nat.odd g)) (seq 0 rounds).
Definition cons_prog (rounds : list (list epoch_action)) : list epoch_action :=
  bar 0 [0; 1] :: flat_map (fun '(g, body) => ActMbarTryWait 1 0 (Nat.odd g) false :: ActGenericRead 1 0 :: body)
                    (combine (seq 0 (length rounds)) rounds).

(** Accepted: read, full fence, release, in two rounds. *)
Example phased_fence_then_release_accepted :
  phased_any 1 [prod_prog 2; cons_prog [[fence; release]; [fence; release]]] = true.
Proof. vm_compute. reflexivity. Qed.
(** Refused: the release goes before the fence. The role machine takes the schedules that put the fence before the
    refill, but the issuing thread learned the consumer's state at the release, before its fence. *)
Example phased_one_round_accepted : phased_any 1 [prod_prog 1; cons_prog [[fence; release]]] = true.
Proof. vm_compute. reflexivity. Qed.
Example phased_release_then_fence_refused :
  phased_any 1 [prod_prog 1; cons_prog [[release; fence]]] = false.
Proof. vm_compute. reflexivity. Qed.
(** Stale: the first round fences before its release, the second fences after. The fence the issuer knows of is the
    first round's, from before the second read; the second refill is refused. *)
Example phased_stale_fence_refused :
  phased_any 1 [prod_prog 2; cons_prog [[fence; release]; [release; fence]]] = false.
Proof. vm_compute. reflexivity. Qed.

(** The review's schedule (hole 1): the consumer's threads arrive on mbarrier 1 and then fence; a third role's elected
    thread waits on 1 and arrives on mbarrier 2 (count 1); the producer's elected thread waits on 2 and refills. *)
Definition hop_prod : list epoch_action :=
  [ActMbarInit 0 0 1; ActMbarInit 0 1 128; ActMbarInit 0 2 1; ActFenceMbarInit 0; bar 0 [0; 1; 2]] ++ issue ++
  [ActMbarTryWait 0 2 false true] ++ issue.
Definition hop_fwd : list epoch_action := [bar 0 [0; 1; 2]; ActMbarTryWait 2 1 false true; ActMbarArrive 2 2 1 true].
Definition hop_cons (body : list epoch_action) : list epoch_action :=
  [bar 0 [0; 1; 2]; ActMbarTryWait 1 0 false false; ActGenericRead 1 0] ++ body.
Example phased_hop_release_then_fence_refused :
  phased_any 1 [hop_prod; hop_cons [release; fence]; hop_fwd] = false.
Proof. vm_compute. reflexivity. Qed.
Example phased_hop_fence_then_release_accepted :
  phased_any 1 [hop_prod; hop_cons [fence; release]; hop_fwd] = true.
Proof. vm_compute. reflexivity. Qed.
