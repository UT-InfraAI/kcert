(** * Zero-TCB Internal Consistency Validation: Per-CTA Fine-to-Coarse Reduction
    and Necessity Counterexamples (Layer 1 — NOT in TCB)

    Lives strictly in [src/analyses/collective/] (0 lines added to [src/spec/]).
    Mechanically checks that the local obligations enforced by our static
    protocol checker ([gpu_settled], per-CTA [CAsyncDrain], [ScopeSys], and
    collective exit bracketing) are both sufficient for trace simulation against
    an abstract [W x B] multi-CTA machine and necessary (each omitted obligation
    yields a concrete fine-grained failure counterexample).

    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
Import ListNotations.

(** ** 1. Relocated Abstract [W x B] Fine-Grained Machine (Layer 1 Only) *)

Definition bool_upd3 (f : nat -> nat -> nat -> bool) (k1 k2 k3 : nat) (v : bool)
    : nat -> nat -> nat -> bool :=
  fun x1 x2 x3 => if (x1 =? k1) && (x2 =? k2) && (x3 =? k3) then v else f x1 x2 x3.

Definition bool_upd4 (f : nat -> nat -> nat -> nat -> bool) (k1 k2 k3 k4 : nat) (v : bool)
    : nat -> nat -> nat -> nat -> bool :=
  fun x1 x2 x3 x4 => if (x1 =? k1) && (x2 =? k2) && (x3 =? k3) && (x4 =? k4) then v else f x1 x2 x3 x4.

Definition pending_upd2 (f : nat -> nat -> list (nat * nat)) (g b : nat) (l : list (nat * nat))
    : nat -> nat -> list (nat * nat) :=
  fun g' b' => if (g' =? g) && (b' =? b) then l else f g' b'.

Fixpoint apply_pending_writes (S g : nat) (ws : list (nat * nat)) (m : nat -> nat) : nat -> nat :=
  match ws with
  | [] => m
  | (off, val) :: rest => apply_pending_writes S g rest (mem_upd m (sym_addr S g off) val)
  end.

Record fine_state : Type := mk_fine_state {
  fs_mem : nat -> nat;
  fs_pending_async : nat -> nat -> list (nat * nat);
  fs_cta_done : nat -> nat -> nat -> nat -> bool;
  fs_settled : nat -> nat -> nat -> bool;
  fs_sig : nat -> nat -> nat;
  fs_sig_scope : nat -> nat -> sync_scope;
  fs_acq : nat -> nat -> nat -> nat;
  fs_exited : nat -> bool;
  fs_fault : bool
}.

Definition fine_init (m0 : nat -> nat) : fine_state :=
  mk_fine_state m0 (fun _ _ => []) (fun _ _ _ _ => false) (fun _ _ _ => false)
                (fun _ _ => 0) (fun _ _ => ScopeCta) (fun _ _ _ => 0) (fun _ => false) false.

Inductive fine_act : Type :=
| FineCtaWrite (g b off val : nat) (is_async : bool)
| FineCtaFinish (g b ch ep : nat)
| FineAsyncDrain (g b : nat)
| FineGpuSettle (g ch ep : nat)
| FineSysRelease (g ch ep : nat) (sc : sync_scope)
| FineSysAcquire (g peer ch ep : nat) (sc : sync_scope)
| FineRemoteCopy (g b peer peer_off dst_off : nat)
| FineRemoteAdd (g b peer peer_off local_off dst_off : nat)
| FineExit (g : nat).

Inductive fine_step (W B S : nat) : fine_state -> fine_act -> fine_state -> Prop :=
| FStepCtaWriteSync : forall st g b off val,
    g < W -> b < B -> off < S -> fs_exited st g = false ->
    fine_step W B S st (FineCtaWrite g b off val false)
      (mk_fine_state (mem_upd (fs_mem st) (sym_addr S g off) val)
                     (fs_pending_async st) (fs_cta_done st) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st) (fs_exited st) (fs_fault st))
| FStepCtaWriteAsync : forall st g b off val,
    g < W -> b < B -> off < S -> fs_exited st g = false ->
    fine_step W B S st (FineCtaWrite g b off val true)
      (mk_fine_state (fs_mem st)
                     (pending_upd2 (fs_pending_async st) g b ((off, val) :: fs_pending_async st g b))
                     (fs_cta_done st) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st) (fs_exited st) (fs_fault st))
| FStepCtaFinish : forall st g b ch ep,
    g < W -> b < B -> fs_exited st g = false ->
    fine_step W B S st (FineCtaFinish g b ch ep)
      (mk_fine_state (fs_mem st) (fs_pending_async st)
                     (bool_upd4 (fs_cta_done st) g b ch ep true) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st) (fs_exited st) (fs_fault st))
| FStepAsyncDrain : forall st g b,
    g < W -> b < B -> fs_exited st g = false ->
    fine_step W B S st (FineAsyncDrain g b)
      (mk_fine_state (apply_pending_writes S g (rev (fs_pending_async st g b)) (fs_mem st))
                     (pending_upd2 (fs_pending_async st) g b [])
                     (fs_cta_done st) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st) (fs_exited st) (fs_fault st))
| FStepGpuSettle : forall st g ch ep,
    g < W -> fs_exited st g = false ->
    (forall b, b < B -> fs_cta_done st g b ch ep = true) ->
    fine_step W B S st (FineGpuSettle g ch ep)
      (mk_fine_state (fs_mem st) (fs_pending_async st) (fs_cta_done st)
                     (bool_upd3 (fs_settled st) g ch ep true)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st) (fs_exited st) (fs_fault st))
| FStepSysRelease : forall st g ch ep sc,
    g < W -> fs_exited st g = false ->
    fine_step W B S st (FineSysRelease g ch ep sc)
      (mk_fine_state (fs_mem st) (fs_pending_async st) (fs_cta_done st) (fs_settled st)
                     (nat_upd2 (fs_sig st) g ch (Nat.max (fs_sig st g ch) ep))
                     (scope_upd2 (fs_sig_scope st) g ch sc)
                     (fs_acq st) (fs_exited st) (fs_fault st))
| FStepSysAcquire : forall st g peer ch ep sc,
    g < W -> peer < W -> fs_exited st g = false ->
    ep <= fs_sig st peer ch ->
    morally_strong (fs_sig_scope st peer ch) sc (gpu_agent peer 0 0) (gpu_agent g 0 0) ->
    fine_step W B S st (FineSysAcquire g peer ch ep sc)
      (mk_fine_state (fs_mem st) (fs_pending_async st) (fs_cta_done st) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st)
                     (nat_upd3 (fs_acq st) g peer ch (Nat.max (fs_acq st g peer ch) ep))
                     (fs_exited st) (fs_fault st))
| FStepRemoteCopy : forall st g b peer peer_off dst_off,
    g < W -> b < B -> peer < W -> peer_off < S -> dst_off < S -> fs_exited st g = false ->
    fine_step W B S st (FineRemoteCopy g b peer peer_off dst_off)
      (mk_fine_state (mem_upd (fs_mem st) (sym_addr S g dst_off) (fs_mem st (sym_addr S peer peer_off)))
                     (fs_pending_async st) (fs_cta_done st) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st) (fs_exited st)
                     (fs_fault st || fs_exited st peer))
| FStepRemoteAdd : forall st g b peer peer_off local_off dst_off,
    g < W -> b < B -> peer < W -> peer_off < S -> local_off < S -> dst_off < S -> fs_exited st g = false ->
    fine_step W B S st (FineRemoteAdd g b peer peer_off local_off dst_off)
      (mk_fine_state (mem_upd (fs_mem st) (sym_addr S g dst_off)
                              (fs_mem st (sym_addr S g local_off) + fs_mem st (sym_addr S peer peer_off)))
                     (fs_pending_async st) (fs_cta_done st) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st) (fs_exited st)
                     (fs_fault st || fs_exited st peer))
| FStepExit : forall st g,
    g < W -> fs_exited st g = false ->
    fine_step W B S st (FineExit g)
      (mk_fine_state (fs_mem st) (fs_pending_async st) (fs_cta_done st) (fs_settled st)
                     (fs_sig st) (fs_sig_scope st) (fs_acq st)
                     (bool_upd1 (fs_exited st) g true) (fs_fault st)).

Inductive fine_steps (W B S : nat) : fine_state -> list fine_act -> fine_state -> Prop :=
| FStepsNil : forall st, fine_steps W B S st [] st
| FStepsCons : forall st0 act st1 tr st2,
    fine_step W B S st0 act st1 ->
    fine_steps W B S st1 tr st2 ->
    fine_steps W B S st0 (act :: tr) st2.

(** ** 2. Per-CTA Fine-to-Coarse Simulation Theorem *)

Lemma mem_upd_eq : forall m a v, mem_upd m a v a = v.
Proof. intros. unfold mem_upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma mem_upd_neq : forall m a b v, b <> a -> mem_upd m a v b = m b.
Proof. intros m a b v H. unfold mem_upd. destruct (Nat.eqb_spec b a); [congruence | reflexivity]. Qed.

Lemma mem_upd_comm : forall m a1 v1 a2 v2 x,
  a1 <> a2 ->
  mem_upd (mem_upd m a1 v1) a2 v2 x = mem_upd (mem_upd m a2 v2) a1 v1 x.
Proof.
  intros m a1 v1 a2 v2 x Hneq. unfold mem_upd.
  destruct (Nat.eqb_spec x a2); destruct (Nat.eqb_spec x a1); subst; try congruence; reflexivity.
Qed.

Lemma apply_pending_writes_app : forall S g l1 l2 m,
  apply_pending_writes S g (l1 ++ l2) m =
  apply_pending_writes S g l2 (apply_pending_writes S g l1 m).
Proof.
  intros S g l1. induction l1 as [|[off val] rest IH]; intros l2 m; cbn; [reflexivity | apply IH].
Qed.

Lemma apply_pending_writes_ext : forall S g l m1 m2,
  (forall a, m1 a = m2 a) ->
  forall a, apply_pending_writes S g l m1 a = apply_pending_writes S g l m2 a.
Proof.
  intros S g l. induction l as [|[off val] rest IH]; intros m1 m2 Hext a; cbn; [apply Hext |].
  apply IH. intro x. unfold mem_upd. destruct (x =? sym_addr S g off); [reflexivity | apply Hext].
Qed.

Lemma apply_pending_writes_other_gpu : forall S g l m g' off',
  Forall (fun p => fst p < S) l ->
  off' < S -> g' <> g ->
  apply_pending_writes S g l m (sym_addr S g' off') = m (sym_addr S g' off').
Proof.
  intros S g l. induction l as [|[off val] rest IH]; intros m g' off' Hwf Hoff' Hneq; cbn; [reflexivity |].
  inversion Hwf as [| ? ? Ho Hrest]; subst; cbn in Ho.
  rewrite IH by assumption.
  apply mem_upd_neq. intro Heq.
  apply sym_addr_injective in Heq; [destruct Heq; congruence | assumption | assumption].
Qed.

Lemma apply_pending_writes_comm_upd : forall S g l m g' off' v',
  Forall (fun p => fst p < S) l ->
  off' < S -> g' <> g ->
  forall a,
    apply_pending_writes S g l (mem_upd m (sym_addr S g' off') v') a =
    mem_upd (apply_pending_writes S g l m) (sym_addr S g' off') v' a.
Proof.
  intros S g l. induction l as [|[off val] rest IH]; intros m g' off' v' Hwf Hoff' Hneq a; cbn; [reflexivity |].
  inversion Hwf as [| ? ? Ho Hrest]; subst; cbn in Ho.
  rewrite <- IH by assumption.
  apply apply_pending_writes_ext. intro x.
  apply mem_upd_comm. intro Heq.
  apply sym_addr_injective in Heq; [destruct Heq; congruence | assumption | assumption].
Qed.

Lemma apply_pending_writes_comm_gpus : forall S g1 l1 g2 l2 m,
  Forall (fun p => fst p < S) l1 ->
  Forall (fun p => fst p < S) l2 ->
  g1 <> g2 ->
  forall a,
    apply_pending_writes S g1 l1 (apply_pending_writes S g2 l2 m) a =
    apply_pending_writes S g2 l2 (apply_pending_writes S g1 l1 m) a.
Proof.
  intros S g1 l1. induction l1 as [|[off val] rest IH]; intros g2 l2 m H1 H2 Hneq a; cbn; [reflexivity |].
  inversion H1 as [| ? ? Ho Hrest]; subst; cbn in Ho.
  rewrite <- IH by assumption.
  apply apply_pending_writes_ext. intro x.
  symmetry. apply apply_pending_writes_comm_upd; assumption.
Qed.

Lemma apply_pending_writes_disjoint_comm_same_gpu : forall S g l1 l2 m,
  Forall (fun p => fst p < S) l1 ->
  Forall (fun p => fst p < S) l2 ->
  (forall p1 p2, In p1 l1 -> In p2 l2 -> fst p1 <> fst p2) ->
  forall a,
    apply_pending_writes S g l1 (apply_pending_writes S g l2 m) a =
    apply_pending_writes S g l2 (apply_pending_writes S g l1 m) a.
Proof.
  intros S g l1. induction l1 as [|[o1 v1] r1 IH]; intros l2 m H1 H2 Hdisj a; cbn; [reflexivity |].
  inversion H1 as [| ? ? Ho1 Hr1]; subst; cbn in Ho1.
  rewrite <- IH; [| exact Hr1 | exact H2 | intros p1 p2 Hp1 Hp2; apply Hdisj; [right; exact Hp1 | exact Hp2]].
  apply apply_pending_writes_ext. intro x.
  clear IH Hr1 H1. revert m x.
  induction l2 as [|[o2 v2] r2 IH2]; intros m x; cbn; [reflexivity |].
  inversion H2 as [| ? ? Ho2 Hr2]; subst; cbn in Ho2.
  assert (Hneq : o1 <> o2) by (apply (Hdisj (o1, v1) (o2, v2)); left; reflexivity).
  rewrite IH2; [| exact Hr2 | intros p1 p2 Hp1 Hp2; apply Hdisj; [exact Hp1 | right; exact Hp2]].
  apply apply_pending_writes_ext. intro y.
  apply mem_upd_comm. intro Heq.
  apply sym_addr_injective in Heq; [destruct Heq; congruence | exact Ho2 | exact Ho1].
Qed.

Lemma Forall_rev_iff : forall A (P : A -> Prop) l,
  Forall P l -> Forall P (rev l).
Proof.
  intros A P l H. induction H; cbn; [constructor | apply Forall_app; split; auto].
Qed.

Fixpoint flush_ctas (c S g : nat) (pend : nat -> nat -> list (nat * nat)) (m : nat -> nat) : nat -> nat :=
  match c with
  | 0 => m
  | S c' => apply_pending_writes S g (rev (pend g c')) (flush_ctas c' S g pend m)
  end.

Fixpoint flush_all (k B S : nat) (pend : nat -> nat -> list (nat * nat)) (m : nat -> nat) : nat -> nat :=
  match k with
  | 0 => m
  | S k' => flush_ctas B S k' pend (flush_all k' B S pend m)
  end.

Definition pending2_wf (W B S : nat) (pend : nat -> nat -> list (nat * nat)) : Prop :=
  (forall g b, g < W -> b < B -> Forall (fun p => fst p < S) (pend g b)) /\
  (forall g b1 b2 p1 p2, g < W -> b1 < B -> b2 < B -> b1 <> b2 ->
     In p1 (pend g b1) -> In p2 (pend g b2) -> fst p1 <> fst p2).

Lemma flush_ctas_ext : forall c S g p1 p2 m1 m2,
  (forall b, b < c -> p1 g b = p2 g b) ->
  (forall a, m1 a = m2 a) ->
  forall a, flush_ctas c S g p1 m1 a = flush_ctas c S g p2 m2 a.
Proof.
  intros c. induction c as [|c IH]; intros S g p1 p2 m1 m2 Hp Hm a; cbn; [apply Hm |].
  rewrite Hp by lia. apply apply_pending_writes_ext.
  apply IH; [intros b Hb; apply Hp; lia | exact Hm].
Qed.

Lemma flush_ctas_empty : forall c S g pend m,
  (forall b, b < c -> pend g b = []) ->
  forall a, flush_ctas c S g pend m a = m a.
Proof.
  intros c. induction c as [|c IH]; intros S g pend m Hemp a; cbn; [reflexivity |].
  rewrite Hemp by lia. cbn. apply IH. intros b Hb. apply Hemp. lia.
Qed.

Lemma flush_all_ext : forall k B S p1 p2 m1 m2,
  (forall g b, g < k -> b < B -> p1 g b = p2 g b) ->
  (forall a, m1 a = m2 a) ->
  forall a, flush_all k B S p1 m1 a = flush_all k B S p2 m2 a.
Proof.
  intros k. induction k as [|k IH]; intros B S p1 p2 m1 m2 Hp Hm a; cbn; [apply Hm |].
  apply flush_ctas_ext; [intros b Hb; apply Hp; lia |].
  apply IH; [intros g b Hg Hb; apply Hp; lia | exact Hm].
Qed.

Lemma flush_all_empty : forall k B S pend m,
  (forall g b, g < k -> b < B -> pend g b = []) ->
  forall a, flush_all k B S pend m a = m a.
Proof.
  intros k. induction k as [|k IH]; intros B S pend m Hemp a; cbn; [reflexivity |].
  rewrite flush_ctas_empty by (intros b Hb; apply Hemp; lia).
  apply IH. intros g b Hg Hb. apply Hemp; lia.
Qed.

Lemma flush_ctas_other_gpu : forall c S g pend m g' off',
  (forall b, b < c -> Forall (fun p => fst p < S) (pend g b)) ->
  off' < S -> g' <> g ->
  flush_ctas c S g pend m (sym_addr S g' off') = m (sym_addr S g' off').
Proof.
  intros c. induction c as [|c IH]; intros S g pend m g' off' Hwf Hoff' Hneq; cbn; [reflexivity |].
  rewrite apply_pending_writes_other_gpu; [| apply Forall_rev_iff, Hwf; lia | exact Hoff' | exact Hneq].
  apply IH; [intros b Hb; apply Hwf; lia | exact Hoff' | exact Hneq].
Qed.

Lemma flush_ctas_comm_upd_other : forall c S g pend m g' off' v',
  (forall b, b < c -> Forall (fun p => fst p < S) (pend g b)) ->
  off' < S -> g' <> g ->
  forall a,
    flush_ctas c S g pend (mem_upd m (sym_addr S g' off') v') a =
    mem_upd (flush_ctas c S g pend m) (sym_addr S g' off') v' a.
Proof.
  intros c. induction c as [|c IH]; intros S g pend m g' off' v' Hwf Hoff' Hneq a; cbn; [reflexivity |].
  rewrite apply_pending_writes_ext with (m2 := mem_upd (flush_ctas c S g pend m) (sym_addr S g' off') v').
  - apply apply_pending_writes_comm_upd; [apply Forall_rev_iff, Hwf; lia | exact Hoff' | exact Hneq].
  - intro x. apply IH; [intros b Hb; apply Hwf; lia | exact Hoff' | exact Hneq].
Qed.

Lemma flush_ctas_comm_apw_other : forall c S g pend m g' l',
  (forall b, b < c -> Forall (fun p => fst p < S) (pend g b)) ->
  Forall (fun p => fst p < S) l' ->
  g' <> g ->
  forall a,
    flush_ctas c S g pend (apply_pending_writes S g' l' m) a =
    apply_pending_writes S g' l' (flush_ctas c S g pend m) a.
Proof.
  intros c. induction c as [|c IH]; intros S g pend m g' l' Hwf Hl' Hneq a; cbn; [reflexivity |].
  rewrite apply_pending_writes_ext with (m2 := apply_pending_writes S g' l' (flush_ctas c S g pend m)).
  - apply apply_pending_writes_comm_gpus; [apply Forall_rev_iff, Hwf; lia | exact Hl' | apply not_eq_sym; exact Hneq].
  - intro x. apply IH; [intros b Hb; apply Hwf; lia | exact Hl' | exact Hneq].
Qed.

Lemma flush_all_comm_upd : forall k B S pend m g off v,
  pending2_wf k B S pend ->
  off < S ->
  (g < k -> forall b, b < B -> pend g b = []) ->
  forall a,
    flush_all k B S pend (mem_upd m (sym_addr S g off) v) a =
    mem_upd (flush_all k B S pend m) (sym_addr S g off) v a.
Proof.
  intros k. induction k as [|k IH]; intros B S pend m g off v [Hwf Hdisj] Hoff Hclean a; cbn; [reflexivity |].
  assert (Hwf' : pending2_wf k B S pend).
  { split; [intros g0 b0 H0 Hb; apply Hwf; lia | intros g0 b1 b2 p1 p2 H0; apply Hdisj; lia]. }
  destruct (Nat.eq_dec k g) as [-> | Hneq].
  - rewrite flush_ctas_empty by (intros b Hb; apply Hclean; lia).
    rewrite IH; [| exact Hwf' | exact Hoff | intros Hlt; lia].
    unfold mem_upd. destruct (Nat.eqb_spec a (sym_addr S g off)); [reflexivity |].
    symmetry. apply flush_ctas_empty. intros b Hb. apply Hclean; lia.
  - rewrite flush_ctas_ext with (p2 := pend) (m2 := mem_upd (flush_all k B S pend m) (sym_addr S g off) v).
    + apply flush_ctas_comm_upd_other; [intros b Hb; apply Hwf; lia | exact Hoff | apply not_eq_sym; exact Hneq].
    + intros; reflexivity.
    + intro x. apply IH; [exact Hwf' | exact Hoff | intros Hlt; apply Hclean; lia].
Qed.

Lemma flush_ctas_push_async : forall c S g pend m b off val,
  (forall b0, b0 < c -> Forall (fun p => fst p < S) (pend g b0)) ->
  (forall b1 b2 p1 p2, b1 < c -> b2 < c -> b1 <> b2 ->
     In p1 (pend g b1) -> In p2 (pend g b2) -> fst p1 <> fst p2) ->
  (forall b0 p0, b0 < c -> b0 <> b -> In p0 (pend g b0) -> fst p0 <> off) ->
  b < c -> off < S ->
  forall a,
    flush_ctas c S g (pending_upd2 pend g b ((off, val) :: pend g b)) m a =
    mem_upd (flush_ctas c S g pend m) (sym_addr S g off) val a.
Proof.
  intros c. induction c as [|c IH]; intros S g pend m b off val Hwf Hdisj Hno_alias Hb Hoff a; [lia |].
  cbn [flush_ctas].
  destruct (Nat.eq_dec c b) as [-> | Hneq].
  - unfold pending_upd2 at 1. rewrite !Nat.eqb_refl. cbn [andb rev].
    rewrite apply_pending_writes_app. cbn [apply_pending_writes].
    assert (Heq : forall x,
      flush_ctas b S g (pending_upd2 pend g b ((off, val) :: pend g b)) m x =
      flush_ctas b S g pend m x).
    { apply flush_ctas_ext; [| intro; reflexivity].
      intros b0 Hb0. unfold pending_upd2. destruct (Nat.eqb_spec b0 b); [lia | rewrite Bool.andb_false_r; reflexivity]. }
    unfold mem_upd. destruct (Nat.eqb_spec a (sym_addr S g off)) as [-> | _]; [reflexivity |].
    apply apply_pending_writes_ext. exact Heq.
  - unfold pending_upd2 at 1. destruct (Nat.eqb_spec c b); [congruence |].
    rewrite Bool.andb_false_r.
    rewrite apply_pending_writes_ext with (m2 := mem_upd (flush_ctas c S g pend m) (sym_addr S g off) val).
    + assert (Hdisj_c : Forall (fun p => fst p < S /\ fst p <> off) (rev (pend g c))).
      { apply Forall_rev_iff, Forall_forall. intros p Hp. split.
        - exact (proj1 (Forall_forall _ _) (Hwf c ltac:(lia)) p Hp).
        - apply (Hno_alias c p); [lia | exact Hneq | exact Hp]. }
      clear -Hdisj_c Hoff. revert a.
      generalize (flush_ctas c S g pend m) as m0.
      induction (rev (pend g c)) as [|[o0 v0] r IHr]; intros m0 a; cbn; [reflexivity |].
      inversion Hdisj_c as [| ? ? [Ho0 Hno0] Hrest]; subst; cbn in Ho0, Hno0.
      rewrite <- IHr by exact Hrest. apply apply_pending_writes_ext. intro x.
      apply mem_upd_comm. intro Heq.
      apply sym_addr_injective in Heq; [destruct Heq; congruence | exact Hoff | exact Ho0].
    + intro x. apply IH; try lia.
      * intros b0 Hb0. apply Hwf; lia.
      * intros b1 b2 p1 p2 H1 H2. apply Hdisj; lia.
      * intros b0 p0 Hb0. apply Hno_alias; lia.
Qed.

Lemma flush_all_push_async : forall k B S pend m g b off val,
  pending2_wf k B S pend ->
  (forall b0 p0, b0 < B -> b0 <> b -> In p0 (pend g b0) -> fst p0 <> off) ->
  g < k -> b < B -> off < S ->
  forall a,
    flush_all k B S (pending_upd2 pend g b ((off, val) :: pend g b)) m a =
    mem_upd (flush_all k B S pend m) (sym_addr S g off) val a.
Proof.
  intros k. induction k as [|k IH]; intros B S pend m g b off val [Hwf Hdisj] Hno_alias Hg Hb Hoff a; [lia |].
  assert (Hwf' : pending2_wf k B S pend).
  { split; [intros g0 b0 H0 Hb0; apply Hwf; lia | intros g0 b1 b2 p1 p2 H0; apply Hdisj; lia]. }
  cbn [flush_all].
  destruct (Nat.eq_dec k g) as [-> | Hneq].
  - rewrite flush_ctas_ext with
      (p2 := pending_upd2 pend g b ((off, val) :: pend g b))
      (m2 := flush_all g B S pend m).
    + apply flush_ctas_push_async; try assumption.
      * intros b0 Hb0. apply Hwf; lia.
      * intros b1 b2 p1 p2 H1 H2. apply Hdisj; lia.
    + intros; reflexivity.
    + intro x. apply flush_all_ext; [| intro; reflexivity].
      intros g0 b0 Hg0 _. unfold pending_upd2. destruct (Nat.eqb_spec g0 g); [lia | reflexivity].
  - rewrite flush_ctas_ext with (p2 := pend) (m2 := mem_upd (flush_all k B S pend m) (sym_addr S g off) val).
    + apply flush_ctas_comm_upd_other; [intros b0 Hb0; apply Hwf; lia | exact Hoff | apply not_eq_sym; exact Hneq].
    + intros b0 _. unfold pending_upd2. destruct (Nat.eqb_spec k g); [congruence | reflexivity].
    + intro x. apply IH; [exact Hwf' | exact Hno_alias | lia | exact Hb | exact Hoff].
Qed.

Lemma flush_ctas_flush_one : forall c S g pend m b,
  (forall b0, b0 < c -> Forall (fun p => fst p < S) (pend g b0)) ->
  (forall b1 b2 p1 p2, b1 < c -> b2 < c -> b1 <> b2 ->
     In p1 (pend g b1) -> In p2 (pend g b2) -> fst p1 <> fst p2) ->
  b < c ->
  forall a,
    flush_ctas c S g (pending_upd2 pend g b [])
      (apply_pending_writes S g (rev (pend g b)) m) a =
    flush_ctas c S g pend m a.
Proof.
  intros c. induction c as [|c IH]; intros S g pend m b Hwf Hdisj Hb a; [lia |].
  cbn [flush_ctas].
  destruct (Nat.eq_dec c b) as [-> | Hneq].
  - unfold pending_upd2 at 1. rewrite !Nat.eqb_refl. cbn.
    rewrite flush_ctas_ext with (p2 := pend) (m2 := apply_pending_writes S g (rev (pend g b)) m).
    + assert (Hout : forall j m0, j <= b ->
        forall x,
          flush_ctas j S g pend (apply_pending_writes S g (rev (pend g b)) m0) x =
          apply_pending_writes S g (rev (pend g b)) (flush_ctas j S g pend m0) x).
      { induction j as [|j IHj]; intros m0 Hj x; cbn; [reflexivity |].
        rewrite apply_pending_writes_ext with (m2 := apply_pending_writes S g (rev (pend g b)) (flush_ctas j S g pend m0)).
        - apply apply_pending_writes_disjoint_comm_same_gpu;
            [apply Forall_rev_iff, Hwf; lia | apply Forall_rev_iff, Hwf; lia |].
          intros p1 p2 Hp1 Hp2. rewrite <- in_rev in Hp1, Hp2.
          apply (Hdisj j b p1 p2); lia || assumption.
        - intro y. apply IHj; lia. }
      apply Hout; lia.
    + intros b0 Hb0. unfold pending_upd2. destruct (Nat.eqb_spec b0 b); [lia | rewrite Bool.andb_false_r; reflexivity].
    + intro; reflexivity.
  - unfold pending_upd2 at 1. destruct (Nat.eqb_spec c b); [congruence |].
    rewrite Bool.andb_false_r.
    apply apply_pending_writes_ext. intro x. apply IH; try lia.
    + intros b0 Hb0. apply Hwf; lia.
    + intros b1 b2 p1 p2 H1 H2. apply Hdisj; lia.
Qed.

Lemma flush_all_flush_one : forall k B S pend m g b,
  pending2_wf k B S pend ->
  g < k -> b < B ->
  forall a,
    flush_all k B S (pending_upd2 pend g b [])
      (apply_pending_writes S g (rev (pend g b)) m) a =
    flush_all k B S pend m a.
Proof.
  intros k. induction k as [|k IH]; intros B S pend m g b [Hwf Hdisj] Hg Hb a; [lia |].
  assert (Hwf' : pending2_wf k B S pend).
  { split; [intros g0 b0 H0 Hb0; apply Hwf; lia | intros g0 b1 b2 p1 p2 H0; apply Hdisj; lia]. }
  cbn [flush_all].
  destruct (Nat.eq_dec k g) as [-> | Hneq].
  - assert (Hout : forall j m0, j <= g ->
      forall x,
        flush_all j B S (pending_upd2 pend g b []) (apply_pending_writes S g (rev (pend g b)) m0) x =
        apply_pending_writes S g (rev (pend g b)) (flush_all j B S pend m0) x).
    { induction j as [|j IHj]; intros m0 Hj x; cbn; [reflexivity |].
      rewrite flush_ctas_ext with (p2 := pend) (m2 := apply_pending_writes S g (rev (pend g b)) (flush_all j B S pend m0)).
      - apply flush_ctas_comm_apw_other;
          [intros b0 Hb0; apply Hwf; lia | apply Forall_rev_iff, Hwf; lia | lia].
      - intros b0 _. unfold pending_upd2. destruct (Nat.eqb_spec j g); [lia | reflexivity].
      - intro y. apply IHj; lia. }
    rewrite flush_ctas_ext with
      (p2 := pending_upd2 pend g b [])
      (m2 := apply_pending_writes S g (rev (pend g b)) (flush_all g B S pend m));
      [| intros; reflexivity | intro x; apply Hout; lia].
    apply flush_ctas_flush_one; [intros b0 Hb0; apply Hwf; lia | intros b1 b2 p1 p2 H1 H2; apply Hdisj; lia | exact Hb].
  - rewrite flush_ctas_ext with (p2 := pend) (m2 := flush_all k B S pend m).
    + reflexivity.
    + intros b0 _. unfold pending_upd2. destruct (Nat.eqb_spec k g); [congruence | reflexivity].
    + intro x. apply IH; [exact Hwf' | lia | exact Hb].
Qed.

Lemma flush_all_read_clean_gpu : forall k B S pend m g off,
  pending2_wf k B S pend ->
  g < k -> off < S ->
  (forall b, b < B -> pend g b = []) ->
  flush_all k B S pend m (sym_addr S g off) = m (sym_addr S g off).
Proof.
  intros k. induction k as [|k IH]; intros B S pend m g off [Hwf Hdisj] Hg Hoff Hclean; [lia |].
  assert (Hwf' : pending2_wf k B S pend).
  { split; [intros g0 b0 H0 Hb0; apply Hwf; lia | intros g0 b1 b2 p1 p2 H0; apply Hdisj; lia]. }
  cbn [flush_all].
  destruct (Nat.eq_dec k g) as [-> | Hneq].
  - rewrite flush_ctas_empty by exact Hclean.
    assert (Hrem : forall j, j <= g -> flush_all j B S pend m (sym_addr S g off) = m (sym_addr S g off)).
    { induction j as [|j IHj]; intros Hj; cbn; [reflexivity |].
      rewrite flush_ctas_other_gpu; [| intros b0 Hb0; apply Hwf; lia | exact Hoff | lia].
      apply IHj; lia. }
    apply Hrem; lia.
  - rewrite flush_ctas_other_gpu; [| intros b0 Hb0; apply Hwf; lia | exact Hoff | lia].
    apply IH; [exact Hwf' | lia | exact Hoff | exact Hclean].
Qed.

Definition fine_sim_coarse (W B S : nat) (fs : fine_state) (cs : coarse_state) : Prop :=
  pending2_wf W B S (fs_pending_async fs) /\
  (forall a, flush_all W B S (fs_pending_async fs) (fs_mem fs) a = cs_mem cs a) /\
  fs_sig fs = cs_sig cs /\
  fs_sig_scope fs = cs_sig_scope cs /\
  fs_acq fs = cs_acq cs /\
  fs_exited fs = cs_exited cs /\
  fs_fault fs = cs_fault cs.

Inductive fine_steps_proxy_disciplined (W B S : nat)
  : fine_state -> list fine_act -> fine_state -> Prop :=
| FPDNil : forall st, fine_steps_proxy_disciplined W B S st [] st
| FPDCons : forall st0 act st1 tr st2,
    fine_step W B S st0 act st1 ->
    (match act with
     | FineCtaWrite g _ _ _ false => forall b0, b0 < B -> fs_pending_async st0 g b0 = []
     | FineCtaWrite g b off _ true =>
         forall b0 p0, b0 < B -> b0 <> b -> In p0 (fs_pending_async st0 g b0) -> fst p0 <> off
     | FineRemoteCopy g _ peer _ _ =>
         (forall b0, b0 < B -> fs_pending_async st0 g b0 = []) /\
         (forall b0, b0 < B -> fs_pending_async st0 peer b0 = [])
     | FineRemoteAdd g _ peer _ _ _ =>
         (forall b0, b0 < B -> fs_pending_async st0 g b0 = []) /\
         (forall b0, b0 < B -> fs_pending_async st0 peer b0 = [])
     | _ => True
     end) ->
    fine_steps_proxy_disciplined W B S st1 tr st2 ->
    fine_steps_proxy_disciplined W B S st0 (act :: tr) st2.

Lemma fine_step_simulates_coarse : forall W B S fs0 act fs1 cs0,
  fine_sim_coarse W B S fs0 cs0 ->
  fine_step W B S fs0 act fs1 ->
  (match act with
   | FineCtaWrite g _ _ _ false => forall b0, b0 < B -> fs_pending_async fs0 g b0 = []
   | FineCtaWrite g b off _ true =>
       forall b0 p0, b0 < B -> b0 <> b -> In p0 (fs_pending_async fs0 g b0) -> fst p0 <> off
   | FineRemoteCopy g _ peer _ _ =>
       (forall b0, b0 < B -> fs_pending_async fs0 g b0 = []) /\
       (forall b0, b0 < B -> fs_pending_async fs0 peer b0 = [])
   | FineRemoteAdd g _ peer _ _ _ =>
       (forall b0, b0 < B -> fs_pending_async fs0 g b0 = []) /\
       (forall b0, b0 < B -> fs_pending_async fs0 peer b0 = [])
   | _ => True
   end) ->
  exists ctr cs1,
    coarse_steps W S cs0 ctr cs1 /\
    fine_sim_coarse W B S fs1 cs1.
Proof.
  intros W B S fs0 act fs1 cs0 [Hwf [Hmem [Hsig [Hsc [Hacq [Hex Hflt]]]]]] Hstep Hdisc.
  inversion Hstep; subst.
  - eexists [(g, CWriteLocal off val false)], _. split.
    + eapply CStepsCons; [apply CStepLocalPhase; try assumption; [rewrite <- Hex; assumption | constructor | constructor; [assumption | constructor]] | apply CStepsNil].
    + repeat split; cbn; try apply Hwf; try assumption.
      intro a. rewrite flush_all_comm_upd; [| exact Hwf | exact H1 | intros _; exact Hdisc].
      unfold mem_upd. destruct (a =? sym_addr S g off); [reflexivity | apply Hmem].
  - eexists [(g, CWriteLocal off val true)], _. split.
    + eapply CStepsCons; [apply CStepLocalPhase; try assumption; [rewrite <- Hex; assumption | constructor | constructor; [assumption | constructor]] | apply CStepsNil].
    + repeat split; cbn; try assumption.
      * intros g0 b0 Hg0 Hb0. unfold pending_upd2.
        destruct (Nat.eqb_spec g0 g); destruct (Nat.eqb_spec b0 b); subst; cbn;
          [constructor; [cbn; exact H1 | apply (proj1 Hwf); assumption]
          | apply (proj1 Hwf); assumption | apply (proj1 Hwf); assumption | apply (proj1 Hwf); assumption].
      * intros g0 b1 b2 p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2. unfold pending_upd2 in Hp1, Hp2.
        destruct (Nat.eqb_spec g0 g) as [-> | _]; cbn in Hp1, Hp2;
          [| exact (proj2 Hwf g0 b1 b2 p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2)].
        destruct (Nat.eqb_spec b1 b) as [-> | H1b]; destruct (Nat.eqb_spec b2 b) as [-> | H2b];
          try congruence.
        -- destruct Hp1 as [<- | Hp1]; [cbn; apply not_eq_sym, (Hdisc b2 p2); assumption
                                       | exact (proj2 Hwf g b b2 p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2)].
        -- destruct Hp2 as [<- | Hp2]; [cbn; apply (Hdisc b1 p1); assumption
                                       | exact (proj2 Hwf g b1 b p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2)].
        -- exact (proj2 Hwf g b1 b2 p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2).
      * intro a. rewrite flush_all_push_async; [| exact Hwf | exact Hdisc | exact H | exact H0 | exact H1].
        unfold mem_upd. destruct (a =? sym_addr S g off); [reflexivity | apply Hmem].
  - exists [], cs0. split; [apply CStepsNil | repeat split; try apply Hwf; assumption].
  - eexists [(g, CAsyncDrain)], cs0. split.
    + eapply CStepsCons; [apply CStepAsyncDrain; try assumption; rewrite <- Hex; assumption | apply CStepsNil].
    + repeat split; cbn; try assumption.
      * intros g0 b0 Hg0 Hb0. unfold pending_upd2.
        destruct (Nat.eqb_spec g0 g); destruct (Nat.eqb_spec b0 b); cbn; [constructor | ..];
          apply (proj1 Hwf); assumption.
      * intros g0 b1 b2 p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2. unfold pending_upd2 in Hp1, Hp2.
        destruct (Nat.eqb_spec g0 g) as [-> | _]; cbn in Hp1, Hp2;
          [| exact (proj2 Hwf g0 b1 b2 p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2)].
        destruct (Nat.eqb_spec b1 b); [inversion Hp1 |].
        destruct (Nat.eqb_spec b2 b); [inversion Hp2 |].
        exact (proj2 Hwf g b1 b2 p1 p2 Hg0 Hb1 Hb2 Hneq Hp1 Hp2).
      * intro a. rewrite flush_all_flush_one; [apply Hmem | exact Hwf | exact H | exact H0].
  - eexists [(g, CGpuSettle SettleGrid ch ep)], cs0. split.
    + eapply CStepsCons; [apply CStepGpuSettle; try assumption; rewrite <- Hex; assumption | apply CStepsNil].
    + repeat split; cbn; try apply Hwf; assumption.
  - eexists [(g, CSysRelease sc ch ep)], _. split.
    + eapply CStepsCons; [apply CStepSysRelease; try assumption; rewrite <- Hex; assumption | apply CStepsNil].
    + repeat split; cbn; try apply Hwf; try assumption; congruence.
  - eexists [(g, CSysAcquire sc peer ch ep)], _. split.
    + eapply CStepsCons; [apply CStepSysAcquire; try assumption;
        try (rewrite <- Hex; assumption); try (rewrite <- Hsig; assumption);
        try (rewrite <- Hsc; assumption) | apply CStepsNil].
    + repeat split; cbn; try apply Hwf; try assumption; congruence.
  - destruct Hdisc as [Hcg Hcp].
    eexists [(g, CRemoteCopy peer peer_off dst_off)], _. split.
    + eapply CStepsCons; [apply CStepRemoteCopy; try assumption; rewrite <- Hex; assumption | apply CStepsNil].
    + repeat split; cbn; try apply Hwf; try assumption; try congruence.
      intro a. rewrite flush_all_comm_upd; [| exact Hwf | exact H3 | intros _; exact Hcg].
      unfold mem_upd. destruct (Nat.eqb_spec a (sym_addr S g dst_off)).
      * rewrite <- Hmem. symmetry. apply flush_all_read_clean_gpu; assumption.
      * apply Hmem.
  - destruct Hdisc as [Hcg Hcp].
    eexists [(g, CRemoteAdd peer peer_off local_off dst_off)], _. split.
    + eapply CStepsCons; [apply CStepRemoteAdd; try assumption; rewrite <- Hex; assumption | apply CStepsNil].
    + repeat split; cbn; try apply Hwf; try assumption; try congruence.
      intro a. rewrite flush_all_comm_upd; [| exact Hwf | exact H4 | intros _; exact Hcg].
      unfold mem_upd. destruct (Nat.eqb_spec a (sym_addr S g dst_off)).
      * rewrite <- !Hmem.
        rewrite flush_all_read_clean_gpu with (g := g) (off := local_off) by assumption.
        rewrite flush_all_read_clean_gpu with (g := peer) (off := peer_off) by assumption.
        reflexivity.
      * apply Hmem.
  - eexists [(g, CExit)], _. split.
    + eapply CStepsCons; [apply CStepExit; try assumption; rewrite <- Hex; assumption | apply CStepsNil].
    + repeat split; cbn; try apply Hwf; try assumption; congruence.
Qed.

Lemma coarse_steps_app : forall W S st0 tr1 st1 tr2 st2,
  coarse_steps W S st0 tr1 st1 ->
  coarse_steps W S st1 tr2 st2 ->
  coarse_steps W S st0 (tr1 ++ tr2) st2.
Proof.
  intros W S st0 tr1 st1 tr2 st2 H1 H2.
  induction H1; cbn; [exact H2 | eapply CStepsCons; eauto].
Qed.

Theorem fine_to_coarse_sync_reduction : forall W B S m0 tr fs_fin,
  fine_steps_proxy_disciplined W B S (fine_init m0) tr fs_fin ->
  (forall g b, g < W -> b < B -> fs_pending_async fs_fin g b = []) ->
  exists ctr cs_fin,
    coarse_steps W S (coarse_init m0) ctr cs_fin /\
    (forall a, fs_mem fs_fin a = cs_mem cs_fin a) /\
    fs_fault fs_fin = cs_fault cs_fin /\
    fs_sig fs_fin = cs_sig cs_fin /\
    fs_exited fs_fin = cs_exited cs_fin.
Proof.
  intros W B S m0 tr fs_fin Hsteps Hclean.
  assert (Hgen : forall fs0 cs0,
    fine_sim_coarse W B S fs0 cs0 ->
    fine_steps_proxy_disciplined W B S fs0 tr fs_fin ->
    exists ctr cs_fin, coarse_steps W S cs0 ctr cs_fin /\ fine_sim_coarse W B S fs_fin cs_fin).
  { clear Hsteps Hclean.
    intros fs0 cs0 Hsim Hpd. revert cs0 Hsim.
    induction Hpd as [fs | fs0 act fs1 rest fs2 Hstep Hdisc Hrest IH]; intros cs0 Hsim.
    - exists [], cs0. split; [apply CStepsNil | exact Hsim].
    - destruct (fine_step_simulates_coarse W B S fs0 act fs1 cs0 Hsim Hstep Hdisc)
        as [ctr1 [cs1 [Hc1 Hsim1]]].
      destruct (IH cs1 Hsim1) as [ctr2 [cs2 [Hc2 Hsim2]]].
      exists (ctr1 ++ ctr2), cs2. split; [eapply coarse_steps_app; eassumption | exact Hsim2]. }
  assert (Hinit : fine_sim_coarse W B S (fine_init m0) (coarse_init m0)).
  { repeat split; cbn; try reflexivity.
    - intros g b _ _. constructor.
    - intros g b1 b2 p1 p2 _ _ _ _ Hp1 _. inversion Hp1.
    - intro a. apply flush_all_empty. intros _ _ _ _. reflexivity. }
  destruct (Hgen (fine_init m0) (coarse_init m0) Hinit Hsteps)
    as [ctr [cs_fin [Hc [_ [Hmem [Hsig [_ [_ [Hex Hflt]]]]]]]]].
  exists ctr, cs_fin. repeat split; try assumption.
  intro a. rewrite <- Hmem. symmetry. apply flush_all_empty. exact Hclean.
Qed.

(** ** 3. Three Fine-Grained Counterexamples Proving Bridge Obligations Are Essential *)

Ltac step_fine tac :=
  eapply FStepsCons; [tac | cbn [fs_mem fs_pending_async fs_cta_done fs_settled fs_sig fs_sig_scope fs_acq fs_exited fs_fault]].

Theorem unsettled_release_stale_counterexample :
  let m0 := fun _ : nat => 0 in
  exists tr st_fin,
    fine_steps 2 2 2 (fine_init m0) tr st_fin /\
    fs_mem st_fin (sym_addr 2 1 1) = 0 /\
    fs_mem st_fin (sym_addr 2 0 1) = 20.
Proof.
  cbn.
  eexists [
    FineCtaWrite 0 0 0 10 false;
    FineCtaFinish 0 0 0 1;
    FineSysRelease 0 0 1 ScopeSys;
    FineSysAcquire 1 0 0 1 ScopeSys;
    FineRemoteCopy 1 0 0 1 1;
    FineCtaWrite 0 1 1 20 false;
    FineCtaFinish 0 1 0 1
  ], _.
  repeat split.
  - step_fine ltac:(apply FStepCtaWriteSync; (reflexivity || lia)).
    step_fine ltac:(apply FStepCtaFinish; (reflexivity || lia)).
    step_fine ltac:(apply FStepSysRelease; (reflexivity || lia)).
    step_fine ltac:(apply FStepSysAcquire; [lia | lia | reflexivity | cbn; lia | apply sys_scope_morally_strong]).
    step_fine ltac:(apply FStepRemoteCopy; (reflexivity || lia)).
    step_fine ltac:(apply FStepCtaWriteSync; (reflexivity || lia)).
    step_fine ltac:(apply FStepCtaFinish; (reflexivity || lia)).
    apply FStepsNil.
  - reflexivity.
  - reflexivity.
Qed.

Theorem unfenced_async_write_stale_counterexample :
  let m0 := fun _ : nat => 0 in
  exists tr st_fin,
    fine_steps 2 1 2 (fine_init m0) tr st_fin /\
    fs_mem st_fin (sym_addr 2 1 0) = 0.
Proof.
  cbn.
  eexists [
    FineCtaWrite 0 0 0 42 true;
    FineCtaFinish 0 0 0 1;
    FineGpuSettle 0 0 1;
    FineSysRelease 0 0 1 ScopeSys;
    FineSysAcquire 1 0 0 1 ScopeSys;
    FineRemoteCopy 1 0 0 0 0
  ], _.
  split.
  - step_fine ltac:(apply FStepCtaWriteAsync; (reflexivity || lia)).
    step_fine ltac:(apply FStepCtaFinish; (reflexivity || lia)).
    step_fine ltac:(apply FStepGpuSettle; [lia | reflexivity |
                        intros b Hb; assert (b = 0) by lia; subst; reflexivity]).
    step_fine ltac:(apply FStepSysRelease; (reflexivity || lia)).
    step_fine ltac:(apply FStepSysAcquire; [lia | lia | reflexivity | cbn; lia | apply sys_scope_morally_strong]).
    step_fine ltac:(apply FStepRemoteCopy; (reflexivity || lia)).
    apply FStepsNil.
  - reflexivity.
Qed.

Theorem missing_exit_bracket_fault_counterexample :
  let m0 := fun _ : nat => 0 in
  exists tr st_fin,
    fine_steps 2 1 2 (fine_init m0) tr st_fin /\
    fs_fault st_fin = true.
Proof.
  cbn.
  eexists [
    FineCtaWrite 0 0 0 7 false;
    FineSysRelease 0 0 1 ScopeSys;
    FineExit 0;
    FineSysAcquire 1 0 0 1 ScopeSys;
    FineRemoteCopy 1 0 0 0 0
  ], _.
  split.
  - step_fine ltac:(apply FStepCtaWriteSync; (reflexivity || lia)).
    step_fine ltac:(apply FStepSysRelease; (reflexivity || lia)).
    step_fine ltac:(apply FStepExit; (reflexivity || lia)).
    step_fine ltac:(apply FStepSysAcquire; [lia | lia | reflexivity | cbn; lia | apply sys_scope_morally_strong]).
    step_fine ltac:(apply FStepRemoteCopy; (reflexivity || lia)).
    apply FStepsNil.
  - reflexivity.
Qed.
