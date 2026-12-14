(** * #1702 Part 2: [cluster_wf] on the prototype ring, and one refused program per check (KCert #1702)

    The ring is [ring2] of ClusterRingProto.v (2 roles per CTA, Wide-style, multicast B halves).  Each negative example
    changes the ring in one place; [checks] lists the five checks in the order local, bracketed, paired, ro_release,
    tma_only_writer, so each example shows WHICH check refuses it (and that the others still pass).
    Definitions and examples only; no hardware hypothesis, no axiom. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxClusterWf.
From Kcert.Analyses.staged Require Import ClusterRingProto.
Import ListNotations.

Definition L (ST : nat) : clayout := mk_clayout 2 (nS ST) (nM ST) 1 512.
Definition checks (ST : nat) (ls : list (list epoch_action)) : list bool :=
  [cluster_localb (L ST) ls; cluster_bracketedb (L ST) ls; mc_pairedb (L ST) ls; ro_releaseb (L ST) ls;
   tma_only_writerb (L ST) ls].

(** [ClusterRingProto.all_roles] and [csync] are the layout's. *)
Example csync_matches : PtxClusterWf.csync (L 2) = ClusterRingProto.csync. Proof. reflexivity. Qed.

(** The ring passes, for one and two stages, with and without the A tile. *)
Example ring_wf : forallb (fun c => cluster_wfb (L (fst c)) (ring2 (fst c) (snd c) 3)) [(1, true); (1, false); (2, true); (2, false)] = true.
Proof. vm_compute. reflexivity. Qed.
Corollary ring_wf_prop : cluster_wf (L 2) (ring2 2 true 3).
Proof. apply cluster_wf_reflect. vm_compute. reflexivity. Qed.

(** A layout with zero slots, mbarriers or [bar.sync] ids per CTA is refused, whatever the lists. *)
Example degenerate_layout_refused : forall ls,
  ~ cluster_wf (mk_clayout 2 0 1 1 512) ls /\ ~ cluster_wf (mk_clayout 2 1 0 1 512) ls /\
  ~ cluster_wf (mk_clayout 2 1 1 0 512) ls.
Proof. intros ls. unfold cluster_wf. cbn [cl_S cl_M cl_B]. repeat split; intros H; lia. Qed.

(** Edit role [r]'s list. *)
Definition edit (r : nat) (f : list epoch_action -> list epoch_action) (ls : list (list epoch_action)) : list (list epoch_action) :=
  map (fun i => if i =? r then f (nth i ls []) else nth i ls []) (seq 0 (length ls)).
(** Replace every [a] satisfying [sel] by [g a]. *)
Definition subst_act (sel : epoch_action -> bool) (g : epoch_action -> list epoch_action) (l : list epoch_action) :=
  flat_map (fun a => if sel a then g a else [a]) l.
Definition is_rarrive (a : epoch_action) : bool := match a with ActMbarArriveWarps _ _ => true | _ => false end.
Definition ring := ring2 2 true 2.

(** 1. cluster_local: consumer 0 reads CTA 1's copy of a B half. *)
Definition neg_local := edit 1 (fun l => removelast l ++ [ActGenericRead 1 (slotB 2 1 0 0); ClusterRingProto.csync]) ring.
Example neg_local_refused : checks 2 neg_local = [false; true; true; true; true]. Proof. vm_compute. reflexivity. Qed.
(** STATUS goal 4: lane-0 remote arrive without [bar.warp.sync].  It lowers to one elected arrive of the 4 warps' count
    on the peer mbarrier, which is not a cross-CTA form. *)
Definition neg_lane0 := edit 1 (subst_act is_rarrive (fun a => match a with
  | ActMbarArriveWarps r m => [ActMbarArrive r m 4 true] | _ => [a] end)) ring.
Example neg_lane0_refused : checks 2 neg_lane0 = [false; true; true; true; true]. Proof. vm_compute. reflexivity. Qed.

(** 2. cluster_bracketed. STATUS goal 4: a remote arrive before the cluster barrier that follows the inits. *)
Definition neg_early_remote := edit 1 (fun l => ActMbarArriveWarps 1 (empty 2 1 0) :: l) ring.
Example neg_early_remote_refused : checks 2 neg_early_remote = [true; false; true; true; true]. Proof. vm_compute. reflexivity. Qed.
(** STATUS goal 4: the final cluster barrier is missing (producer 1 exits without it). *)
Definition neg_no_exit := edit 2 (@removelast _) ring.
Example neg_no_exit_refused : checks 2 neg_no_exit = [true; false; true; true; true]. Proof. vm_compute. reflexivity. Qed.
(** An mbarrier init after the opening cluster barrier. *)
Definition neg_late_init := edit 0 (fun l => removelast l ++ [ActMbarInit 0 3 1; ClusterRingProto.csync]) ring.
Example neg_late_init_refused : checks 2 neg_late_init = [true; false; true; true; true]. Proof. vm_compute. reflexivity. Qed.

(** 3. mc_paired: producer 0 issues the peer leg before its own leg. *)
Definition own_b_leg (a : epoch_action) : bool :=
  match a with ActMbarTmaIssue 0 m [x] => (m / nM 2 =? 0) && (x / nS 2 =? 0) && (2 <=? x) | _ => false end.
Definition peer_b_leg (a : epoch_action) : bool :=
  match a with ActMbarTmaIssue 0 m [x] => (m / nM 2 =? 1) | _ => false end.
Definition swap_legs (l : list epoch_action) : list epoch_action :=
  subst_act peer_b_leg (fun a => match a with
    | ActMbarTmaIssue r m [x] => [a; ActMbarTmaIssue r (m - nM 2) [x - nS 2]] | _ => [a] end)
    (subst_act own_b_leg (fun _ => []) l).
Definition neg_unpaired := edit 0 swap_legs ring.
Example neg_unpaired_refused : checks 2 neg_unpaired = [true; true; false; true; true]. Proof. vm_compute. reflexivity. Qed.

(** 4. ro_release: consumer 0 writes its own A slot after the read and remote-arrives before its local arrive.  With
    the local arrive first (the printed RnaDirect order) the same write passes [ro_release]. *)
Definition with_write (local_first : bool) (l : list epoch_action) : list epoch_action :=
  let fix go l := match l with
    | ActFenceProxyAsync r e :: (ActMbarArrive _ m _ _ as la) :: (ActMbarArriveWarps _ m' as ra) :: rest =>
        ActFenceProxyAsync r e :: ActGenericWrite r (slotA 2 0 (m mod nM 2 - 2)) ::
          (if local_first then [la; ra] else [ra; la]) ++ go rest
    | a :: rest => a :: go rest
    | [] => [] end in go l.
Definition neg_ro := edit 1 (with_write false) ring.
Example neg_ro_refused : checks 2 neg_ro = [true; true; true; false; true]. Proof. vm_compute. reflexivity. Qed.
Example pos_ro_local_first : checks 2 (edit 1 (with_write true) ring) = [true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

(** 5. tma_only_writer: consumer 1 stores into its copy of half 0 of B, a target of producer 0's peer leg. *)
Definition neg_tma_writer := edit 3 (fun l => removelast l ++ [ActGenericWrite 3 (slotB 2 1 0 0); ClusterRingProto.csync]) ring.
Example neg_tma_writer_refused : checks 2 neg_tma_writer = [true; true; true; true; false]. Proof. vm_compute. reflexivity. Qed.

(** Each refused program fails [cluster_wf] as a proposition. *)
Corollary negatives_not_wf : forall ls, In ls [neg_local; neg_lane0; neg_early_remote; neg_no_exit; neg_late_init;
  neg_unpaired; neg_ro; neg_tma_writer] -> ~ cluster_wf (L 2) ls.
Proof.
  intros ls I W. apply cluster_wf_reflect in W. revert W.
  repeat (destruct I as [<-|I]; [vm_compute; discriminate|]). destruct I.
Qed.
