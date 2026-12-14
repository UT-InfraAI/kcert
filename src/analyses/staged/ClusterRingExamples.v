(** * #1702 Part 2: what the prototype ring settles (KCert #1702)

    1. Early landing (fable-plan finding 1) is confirmed: the correct ring is not [bridge_safe].  A producer's peer
       leg lands on the other CTA's full mbarrier before that CTA's [expect_tx], and [ActMbarTmaComplete] with
       [mb_pending_tx = 0] is [StepErr] (EpochStep.v, the [ActMbarTmaComplete] arm).  Proved by a replayed trace.
    2. Under [cluster_ready] (Q2 option a) the same ring has no reachable [StepErr], no reachable dead state, and every
       terminal state is quiet (every leg landed) for the trip counts below.  Computed evidence ([xsearch]), not a
       theorem: see the header of ClusterRingProto.v.
    3. Under [cluster_ready] the hazards of STATUS goal 4 that are about counts are still refused, by proofs:
       [expect_tx] that counts only the CTA's own legs; an empty mbarrier that counts only local arrivals.  A register
       write between [wgmma.fence] and a register-A [wgmma] is refused by the existing register rule.  Option A: a
       consumer fence that is the elected thread's only leaves the reads unfenced, and the refill is refused.
    Examples only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia PArith.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched.
From Kcert.Analyses.staged Require Import MbarPhaseSound ClusterRingProto.
Import ListNotations.

Definition trace_of (x : xres) : list nat := match x with XErr tr _ _ _ => tr | _ => [] end.
Definition bad_of (x : xres) : option epoch_action := match x with XErr _ _ a _ => Some a | _ => None end.
Definition search_b (ST : nat) (a : bool) (n : nat) := xsearch false (2 * nM ST) 65536%positive (launch2 ST) (ring2 ST a n).
Definition search_c (ST : nat) (ls : list (list epoch_action)) := xsearch true (2 * nM ST) 65536%positive (launch2 ST) ls.

(** ** 1. Early landing: the correct ring is not [bridge_safe] *)
Theorem ring_not_bridge_safe : ~ bridge_safe (launch2 1) (progs_of_lists (ring2 1 true 1)).
Proof. apply (refute_sound _ _ (trace_of (search_b 1 true 1))). vm_compute. reflexivity. Qed.
Theorem ring_not_bridge_safe_2 : ~ bridge_safe (launch2 2) (progs_of_lists (ring2 2 true 2)).
Proof. apply (refute_sound _ _ (trace_of (search_b 2 true 2))). vm_compute. reflexivity. Qed.
(** The faulting move is CTA 1's full mbarrier landing with no token expected: CTA 0's producer has issued its peer
    leg and CTA 1's producer has not run its [expect_tx]. *)
Definition fault_view (ST : nat) (a : bool) (n : nat) : option (epoch_action * nat * nat * nat) :=
  match replay (launch2 ST) (ring2 ST a n) (trace_of (search_b ST a n)), bad_of (search_b ST a n) with
  | Some (st, _), Some (ActMbarTmaComplete m) =>
      match es_mbars st m with
      | Some mb => Some (ActMbarTmaComplete m, mb_pending_tx mb, mb_issued_tmas mb, mb_completed_tmas mb)
      | None => None
      end
  | _, _ => None
  end.
Example early_landing_fault : fault_view 1 true 1 = Some (ActMbarTmaComplete (full 1 1 0), 0, 1, 0).
Proof. vm_compute. reflexivity. Qed.

(** ** 2. Under [cluster_ready]: states explored, terminal states (all quiet), dead states.  (Since Option A the
    state key includes the unfenced generic reads, so more states are told apart; the terminal and dead counts are
    unchanged.) *)
Example ring_cluster_evidence :
  map (fun c => search_c (fst (fst c)) (ring2 (fst (fst c)) (snd (fst c)) (snd c)))
    [(1, false, 1); (1, false, 2); (1, true, 1); (1, true, 2); (2, false, 1); (2, true, 1)] =
  [XDone 293 4 0; XDone 1417 16 0; XDone 671 4 0; XDone 3323 16 0; XDone 313 4 0; XDone 691 4 0].
Proof. vm_compute. reflexivity. Qed.

(** ** 3. Count hazards under [cluster_ready] *)
Definition tweak (g : epoch_action -> epoch_action) (ls : list (list epoch_action)) := map (map g) ls.
(** [expect_tx] counts only the CTA's own two legs (A and its own B half), not the peer's B half. *)
Definition own_tx (a : epoch_action) : epoch_action :=
  match a with ActMbarExpectTx r m 3 e => ActMbarExpectTx r m 2 e | _ => a end.
Theorem own_half_tx_refused : ~ cluster_safe (launch2 1) (progs_of_lists (tweak own_tx (ring2 1 true 2))).
Proof. apply (crefute_sound _ _ (trace_of (search_c 1 (tweak own_tx (ring2 1 true 2))))). vm_compute. reflexivity. Qed.
(** The fault: the phase completes on the own legs and the consumer reads the peer's half before it lands. *)
Example own_half_tx_fault : bad_of (search_c 1 (tweak own_tx (ring2 1 true 2))) = Some (ActGenericRead 1 (slotB 1 0 1 0)).
Proof. vm_compute. reflexivity. Qed.
(** The empty mbarrier counts the 128 local arrivals only (no remote warps). *)
Definition local_cnt (a : epoch_action) : epoch_action :=
  match a with ActMbarInit r m 132 => ActMbarInit r m 128 | _ => a end.
Theorem local_count_refused : ~ cluster_safe (launch2 1) (progs_of_lists (tweak local_cnt (ring2 1 true 2))).
Proof. apply (crefute_sound _ _ (trace_of (search_c 1 (tweak local_cnt (ring2 1 true 2))))). vm_compute. reflexivity. Qed.
(** The fault: CTA 1's producer refills CTA 0's copy of its B half while CTA 0's consumer has not released it. *)
Example local_count_fault : bad_of (search_c 1 (tweak local_cnt (ring2 1 true 2))) = Some (ActMbarTmaIssue 2 (full 1 0 0) [slotB 1 0 1 0]).
Proof. vm_compute. reflexivity. Qed.

(** Option A in the cluster ring (#1702 Part 2): when the consumer's fence is done by the elected thread only, it
    clears none of the role's generic reads, and the producer's refill of a slot they read is refused. *)
Definition no_fence (a : epoch_action) : epoch_action :=
  match a with ActFenceProxyAsync r false => ActFenceProxyAsync r true | _ => a end.
Theorem unfenced_refill_refused : ~ cluster_safe (launch2 1) (progs_of_lists (tweak no_fence (ring2 1 true 2))).
Proof. apply (crefute_sound _ _ (trace_of (search_c 1 (tweak no_fence (ring2 1 true 2))))). vm_compute. reflexivity. Qed.
Example unfenced_refill_fault : bad_of (search_c 1 (tweak no_fence (ring2 1 true 2))) = Some (ActMbarTmaIssue 0 0 [0]).
Proof. vm_compute. reflexivity. Qed.

(** A register write between [wgmma.fence] and a register-A [wgmma] reading it: refused by the existing rule
    ([rs_wgmma_touched_regs]).  The order write, fence, issue is accepted.  The register-A op itself (D6) is not in the
    machine yet; register-A reads are written here as the [regs] of [ActWgmmaIssue]. *)
Definition rs_launch : epoch_state := init_epoch_state 1 1 (fun _ => 128).
Definition rs_bad : list (list epoch_action) := [[ActWgmmaFence 0; ActScalarRegWrite 0 5; ActWgmmaIssue 0 [] [5]]].
Definition rs_good : list (list epoch_action) := [[ActScalarRegWrite 0 5; ActWgmmaFence 0; ActWgmmaIssue 0 [] [5]]].
Theorem rs_write_after_fence_refused : ~ cluster_safe rs_launch (progs_of_lists rs_bad).
Proof. apply (crefute_sound _ _ [0; 0]). vm_compute. reflexivity. Qed.
Example rs_write_before_fence_ok : xsearch true 1 64%positive rs_launch rs_good = XDone 4 1 0.
Proof. vm_compute. reflexivity. Qed.
