(** * Mbarrier phases: examples of the check (KCert #1697)

    The Hopper loops [thread_settled] refuses and [thread_phased] accepts, for one trip count each, and the faults both
    refuse. Each accepted example gives [thread_phased] for its launch through [search_phased]
    ([examples_phased]). *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import MbarPhaseSound.
Import ListNotations.

(** ** Examples. [phased_any] backtracks over every order of the moves, [phased_greedy] takes the first move that passes. *)
Definition launch (slots : nat) (ls : list (list epoch_action)) : epoch_state := init_epoch_state (length ls) slots (fun _ => 128).
Definition phased_any (slots : nat) (ls : list (list epoch_action)) : bool := search true 60 (launch slots ls) kstate0 ls.
Definition phased_greedy (slots : nat) (ls : list (list epoch_action)) : bool := search false 400 (launch slots ls) kstate0 ls.
Definition settled_all (ls : list (list epoch_action)) : bool :=
  forallb (fun l => match settle_run thread_sync0 l with Some _ => true | None => false end) ls.
Definition bar (b : bar_id) (ps : list role_id) : epoch_action := ActBarSync b ps (128 * length ps).

(** 1. The TF32 [tma] form: one role, one mbarrier of count 1. Slot 0 is the raw buffer, slots 1 and 2 the converted
    ones. The elected thread issues the next box, the role runs a [wgmma] and then all its threads wait. *)
Definition tf32_half (g : nat) : list epoch_action :=
  [ActMbarExpectTx 0 0 1 true; ActMbarTmaIssue 0 0 [0]] ++
  (if g =? 0 then [] else [ActWgmmaFence 0; ActWgmmaIssue 0 [1 + S g mod 2] [0]; ActWgmmaCommit 0]) ++
  [ActMbarTryWait 0 0 (Nat.odd g) false; ActGenericRead 0 0] ++ (if g =? 0 then [] else [ActWgmmaWait 0 1]) ++
  [bar 0 [0]; ActGenericWrite 0 (1 + g mod 2); ActFenceProxyAsync 0 false; bar 0 [0]].
Definition tf32_tma (halves : nat) : list epoch_action :=
  [ActMbarInit 0 0 1; ActFenceMbarInit 0; bar 0 [0]] ++ flat_map tf32_half (seq 0 halves) ++ [ActWgmmaWait 0 0].
Example tf32_tma_checked : phased_greedy 3 [tf32_tma 9] = true /\ settled_all [tf32_tma 9] = false.
Proof. vm_compute. split; reflexivity. Qed.

(** 2. The ring of Presplit, RnaDirect and Conv: role 0's elected thread waits on empty [R+s], expects and issues on full
    [s]; roles 1 and 2 wait on full, run a [wgmma] on the stage and free the stage before, with no [bar.sync]. The stage
    is read by the [wgmma] alone (the async proxy): the printers' SS rings do no generic read of it, and one would need a
    full [fence.proxy.async] of the reading role before its arrive (KCert #1702 Part 2). *)
Definition ring_prod (R g : nat) : list epoch_action :=
  let s := g mod R in [ActMbarTryWait 0 (R + s) (negb (Nat.odd (g / R))) true; ActMbarExpectTx 0 s 1 true; ActMbarTmaIssue 0 s [s]].
Definition ring_cons (R r g : nat) : list epoch_action :=
  let s := g mod R in
  [ActMbarTryWait r s (Nat.odd (g / R)) false; ActWgmmaFence r; ActWgmmaIssue r [s] [0]; ActWgmmaCommit r; ActWgmmaWait r 1] ++
  (if g =? 0 then [] else [ActMbarArrive r (R + (g - 1) mod R) 1 false]).
Definition ring_init (R : nat) : list epoch_action :=
  flat_map (fun s => [ActMbarInit 0 s 1; ActMbarInit 0 (R + s) 256]) (seq 0 R) ++ [ActFenceMbarInit 0; bar 0 [0; 1; 2]].
Definition ring_consumer (R r n : nat) : list epoch_action :=
  bar 0 [0; 1; 2] :: flat_map (ring_cons R r) (seq 0 n) ++ [ActWgmmaWait r 0; ActMbarArrive r (R + (n - 1) mod R) 1 false].
Definition ring (R n : nat) : list (list epoch_action) :=
  [ring_init R ++ flat_map (ring_prod R) (seq 0 n); ring_consumer R 1 n; ring_consumer R 2 n].
(** Three stages, 12 chunks (Presplit); ring 4, 18 chunks (Conv p4). *)
Example ring_checked : phased_greedy 3 (ring 3 12) = true /\ phased_greedy 4 (ring 4 18) = true /\ settled_all (ring 3 12) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** 3. The in-kernel converter: role 0's elected thread waits on empty, expects and issues on raw; all of role 0 waits on
    raw, writes the staged words, fences and arrives on full; then, with no barrier, the elected thread goes on to a later
    chunk. Raw stage [s] is slot [s] and the staged words are slot [3+s]. *)
Definition conv_issue (g : nat) : list epoch_action :=
  let s := g mod 3 in
  [ActMbarTryWait 0 (3 + s) (negb (Nat.odd (g / 3))) true; ActMbarExpectTx 0 (6 + s) 1 true; ActMbarTmaIssue 0 (6 + s) [s]].
Definition conv_chunk (n g : nat) : list epoch_action :=
  let s := g mod 3 in
  [ActMbarTryWait 0 (6 + s) (Nat.odd (g / 3)) false; ActGenericRead 0 s; ActGenericWrite 0 (3 + s); ActFenceProxyAsync 0 false;
   ActMbarArrive 0 s 1 false] ++ (if g + 2 <? n then conv_issue (g + 2) else []).
Definition conv_cons (g : nat) : list epoch_action :=
  let s := g mod 3 in
  [ActMbarTryWait 1 s (Nat.odd (g / 3)) false; ActWgmmaFence 1; ActWgmmaIssue 1 [3 + s] [0]; ActWgmmaCommit 1; ActWgmmaWait 1 0;
   ActMbarArrive 1 (3 + s) 1 false].
Definition converter (n : nat) : list (list epoch_action) :=
  [flat_map (fun s => [ActMbarInit 0 s 128; ActMbarInit 0 (3 + s) 128; ActMbarInit 0 (6 + s) 1]) (seq 0 3) ++
     [ActFenceMbarInit 0; bar 0 [0; 1]] ++ conv_issue 0 ++ conv_issue 1 ++ flat_map (conv_chunk n) (seq 0 n);
   bar 0 [0; 1] :: flat_map conv_cons (seq 0 n)].
Example converter_checked : phased_greedy 6 (converter 10) = true /\ settled_all (converter 10) = false.
Proof. vm_compute. split; reflexivity. Qed.
(** The same with the split in place, as the printer does it: the read and the write of one slot are not ordered between
    the role's threads. Not a phase fault: the slots would have to be one per thread. *)
Example converter_in_place_refused :
  phased_any 1 [[ActMbarInit 0 0 1; ActFenceMbarInit 0; bar 0 [0]; ActMbarExpectTx 0 0 1 true; ActMbarTmaIssue 0 0 [0];
               ActMbarTryWait 0 0 false false; ActGenericRead 0 0; ActGenericWrite 0 0]] = false.
Proof. vm_compute. reflexivity. Qed.

(** Refused: P1, the double arrival; P6, the old parity, with elected and with role-wide arrivals. *)
Example double_arrival_refused :
  phased_any 1 [double_arrival; [bar_duo; ActMbarTryWait 1 0 false false; ActGenericRead 1 0]] = false.
Proof. vm_compute. reflexivity. Qed.
Example old_parity_refused : forallb (fun el => negb (phased_any 1 [old_parity el; old_parity_peer el])) [true; false] = true.
Proof. vm_compute. reflexivity. Qed.
(** The old parity with each role's wait for phase 1 added, so that the only fault left is the last wait; with the wait for
    phase 2 it is sound and accepted. It can still hang: if role 1 completes phase 3 first, role 0 never sees phase 2's
    parity. The check, like the monitor, is about values and not about progress. *)
Definition old_parity_paced (el own_wait : bool) : list (list epoch_action) :=
  [duo_init (if el then 2 else 256) ++ [ActMbarArrive 0 0 1 el; ActMbarTryWait 0 0 false false; bar_duo; bar_duo; ActMbarArrive 0 0 1 el] ++
     (if own_wait then [ActMbarTryWait 0 0 true false] else []) ++ [ActMbarTryWait 0 0 false false; ActGenericRead 0 0];
   [bar_duo; ActMbarArrive 1 0 1 el; ActMbarTryWait 1 0 false false; bar_duo; ActMbarArrive 1 0 1 el; bar_duo;
    ActMbarTryWait 1 0 true false; ActGenericWrite 1 0; ActBarSync 1 [1] 128; ActMbarArrive 1 0 2 el]].
Example old_parity_paced_checked : map (fun x => phased_any 1 (old_parity_paced (fst x) (snd x)))
  [(true, false); (false, false); (true, true)] = [false; false; true].
Proof. vm_compute. reflexivity. Qed.

(** Refused: the elected report, as it stands and with the waits for phase 1 added. Accepted once all of role 0 waits for
    phase 2 before the elected thread reports it. *)
Definition report (w1 w2 : bool) : list (list epoch_action) :=
  [[ActMbarInit 0 0 128; ActMbarInit 0 1 1; ActFenceMbarInit 0; bar_duo; ActMbarArrive 0 0 1 false] ++
     (if w1 then [ActMbarTryWait 0 0 false false] else []) ++ [bar_duo; ActMbarArrive 0 0 1 false] ++
     (if w2 then [ActMbarTryWait 0 0 true false] else []) ++
     [ActMbarArrive 0 1 1 true] ++ (if w2 then [] else [ActMbarTryWait 0 0 true false]) ++
     [ActBarSync 1 [0] 128; ActGenericWrite 0 0; ActMbarArrive 0 0 1 false];
   [bar_duo; bar_duo; ActMbarTryWait 1 1 false false; ActMbarTryWait 1 0 false false; ActGenericRead 1 0]].
Example elected_report_refused :
  phased_any 1 [elected_report; [bar_duo; bar_duo; ActMbarTryWait 1 1 false false; ActMbarTryWait 1 0 false false;
    ActGenericRead 1 0]] = false /\
  map (fun x => phased_any 1 (report (fst x) (snd x))) [(false, false); (true, false); (true, true)] = [false; false; true].
Proof. vm_compute. split; reflexivity. Qed.

(** A wait by the elected thread alone does not let the other threads read; a wait of the whole role does. *)
Definition lead_wait_launch (el : bool) : list (list epoch_action) :=
  [duo_init 128 ++ [ActGenericWrite 0 0; ActMbarArrive 0 0 1 false]; [bar_duo; ActMbarTryWait 1 0 false el; ActGenericRead 1 0]].
Example lead_wait_checked : phased_any 1 (lead_wait_launch false) = true /\ phased_any 1 (lead_wait_launch true) = false.
Proof. vm_compute. split; reflexivity. Qed.

Lemma greedy_phased : forall slots ls, phased_greedy slots ls = true -> thread_phased (launch slots ls) (progs_of_lists ls).
Proof. intros slots ls H. exact (search_phased false 400 _ _ H). Qed.

(** What the examples give: the premise's new half, for the trip counts checked. *)
Corollary examples_phased :
  thread_phased (launch 3 [tf32_tma 9]) (progs_of_lists [tf32_tma 9]) /\
  thread_phased (launch 3 (ring 3 12)) (progs_of_lists (ring 3 12)) /\
  thread_phased (launch 4 (ring 4 18)) (progs_of_lists (ring 4 18)) /\
  thread_phased (launch 6 (converter 10)) (progs_of_lists (converter 10)).
Proof.
  split; [|split; [|split]]; apply greedy_phased;
    [exact (proj1 tf32_tma_checked)|exact (proj1 ring_checked)|exact (proj1 (proj2 ring_checked))|exact (proj1 converter_checked)].
Qed.

(** Bulk stores ([bulk_round], PtxEpochBridge.v): the check asks for what [thread_settled] asks for. The bulk store is
    held to what all threads know (their stores and their proxy fence, through a [bar.sync]); the slots a bulk wait
    retires are read until all threads learn of the wait at a [bar.sync]. An elected fence teaches nothing. *)
Example bulk_round_checked :
  map (fun x => phased_any 1 [bulk_round (fst x) (snd x)]) [(true, true); (false, true); (true, false)] = [true; false; false] /\
  phased_any 1 [elected_fence_bulk] = false.
Proof. vm_compute. split; reflexivity. Qed.
