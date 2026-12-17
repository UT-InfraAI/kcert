(** * Derived theory for PTX L2 cache prefetch and eviction policy hints (sm_80 & sm_90a)

    Proves derived algebraic erasure and trace refinement properties of
    [Kcert.Spec.target.PtxCacheHints]:
    - Target architecture gating ([sm_80] & [sm_90a]) and [cp.async.{ca,cg}] byte widths;
    - Erasure algebraic laws (distributivity over concatenation, idempotence,
      preservation of admissibility, complete deletion of prefetch-only traces);
    - Single-load and async-copy hint erasure ([cache_hint_load_erasure],
      [cache_hint_cp_async_erasure]);
    - Full-trace prefetch erasure and arbitrary-property refinement
      ([cache_prefetch_trace_erasure], [cache_hint_refines_plain_trace]);
    - Concrete memory-machine non-vacuity satisfiability witness
      ([ptx_cache_hint_semantic_erasure_satisfiable]). *)
From Stdlib Require Import ZArith.ZArith Strings.String Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import PtxCacheHints.
Import ListNotations.
Open Scope Z_scope.

(** ** Target architecture and [cp.async] width laws *)

Theorem cache_hint_arch_sm80_sm90a :
  ptx_cache_hint_arch_okb "sm_80"%string = true /\
  ptx_cache_hint_arch_okb "sm_90a"%string = true.
Proof. split; reflexivity. Qed.

Theorem cache_hint_unknown_arch_rejected : forall arch,
  arch <> "sm_80"%string -> arch <> "sm_90a"%string ->
  ptx_cache_hint_arch_okb arch = false.
Proof.
  intros arch H80 H90. unfold ptx_cache_hint_arch_okb.
  destruct (String.eqb_spec arch "sm_80"%string); [contradiction|].
  destruct (String.eqb_spec arch "sm_90a"%string); [contradiction|].
  reflexivity.
Qed.

Theorem cp_async_cg_requires_16B : forall bytes,
  ptx_cp_async_bytes_okb CpAsyncCg bytes = true <-> bytes = 16%nat.
Proof.
  intros bytes. unfold ptx_cp_async_bytes_okb. apply Nat.eqb_eq.
Qed.

Theorem cp_async_ca_allowed_widths : forall bytes,
  ptx_cp_async_bytes_okb CpAsyncCa bytes = true <->
  (bytes = 4%nat \/ bytes = 8%nat \/ bytes = 16%nat).
Proof.
  intros bytes. unfold ptx_cp_async_bytes_okb.
  rewrite !Bool.orb_true_iff, !Nat.eqb_eq. tauto.
Qed.

(** ** Algebraic properties of syntactic hint erasure *)

Lemma erase_cache_hints_app : forall (plain_step : Type) (t1 t2 : list (cache_hint_step plain_step)),
  erase_cache_hints_trace (t1 ++ t2) = erase_cache_hints_trace t1 ++ erase_cache_hints_trace t2.
Proof.
  intros plain_step t1 t2. unfold erase_cache_hints_trace. apply flat_map_app.
Qed.

Lemma erase_cache_hints_idempotent : forall (plain_step : Type) (tr : list (cache_hint_step plain_step)),
  erase_cache_hints_trace (erase_cache_hints_trace tr) = erase_cache_hints_trace tr.
Proof.
  intros plain_step tr. induction tr as [|st rest IH]; [reflexivity|].
  unfold erase_cache_hints_trace in *.
  destruct st; cbn; try rewrite IH; reflexivity.
Qed.

Lemma cache_hint_trace_admittedb_app : forall (plain_step : Type) arch (t1 t2 : list (cache_hint_step plain_step)),
  cache_hint_trace_admittedb arch (t1 ++ t2) =
  cache_hint_trace_admittedb arch t1 && cache_hint_trace_admittedb arch t2.
Proof.
  intros plain_step arch t1 t2. unfold cache_hint_trace_admittedb. apply forallb_app.
Qed.

Lemma erase_cache_hints_preserves_admitted : forall (plain_step : Type) arch (tr : list (cache_hint_step plain_step)),
  cache_hint_trace_admittedb arch tr = true ->
  cache_hint_trace_admittedb arch (erase_cache_hints_trace tr) = true.
Proof.
  intros plain_step arch tr. induction tr as [|st rest IH]; intros Hadm; [reflexivity|].
  cbn [cache_hint_trace_admittedb forallb] in Hadm.
  apply Bool.andb_true_iff in Hadm as [Hst Hrest].
  unfold cache_hint_trace_admittedb, erase_cache_hints_trace in *.
  destruct st; cbn in *;
    [apply IH; exact Hrest
    |rewrite Hst; cbn; apply IH; exact Hrest
    |rewrite Hst; cbn; apply IH; exact Hrest
    |apply IH; exact Hrest].
Qed.

Definition is_prefetch_step {plain_step : Type} (st : cache_hint_step plain_step) : bool :=
  match st with ChPrefetch _ _ => true | _ => false end.

Lemma erase_prefetch_only_nil : forall (plain_step : Type) (tr : list (cache_hint_step plain_step)),
  forallb is_prefetch_step tr = true ->
  erase_cache_hints_trace tr = [].
Proof.
  intros plain_step tr. induction tr as [|st rest IH]; intros Hp; [reflexivity|].
  destruct st; cbn in Hp; try discriminate.
  cbn. apply IH; exact Hp.
Qed.

(** ** Single-instruction and trace semantic erasure theorems *)

Theorem cache_hint_load_erasure :
  forall (plain_step state : Type) arch (device : cache_hint_device plain_step state)
         addr width hint init obs final,
    ptx_cache_hint_semantic_erasure arch device ->
    ptx_cache_hint_arch_okb arch = true ->
    device [ChHintedLoad addr width hint] init obs final ->
    device [ChHintedLoad addr width l2_hint_none] init obs final.
Proof.
  intros plain_step state arch device addr width hint init obs final Herase Hok Hrun.
  assert (Hadm : cache_hint_trace_admittedb arch ([ChHintedLoad addr width hint] : list (cache_hint_step plain_step)) = true).
  { cbn. rewrite Hok. reflexivity. }
  exact (Herase _ init obs final Hadm Hrun).
Qed.

Theorem cache_hint_cp_async_erasure :
  forall (plain_step state : Type) arch (device : cache_hint_device plain_step state)
         dst src bytes op hint init obs final,
    ptx_cache_hint_semantic_erasure arch device ->
    ptx_cache_hint_arch_okb arch = true ->
    ptx_cp_async_bytes_okb op bytes = true ->
    device [ChHintedCpAsync dst src bytes op hint] init obs final ->
    device [ChHintedCpAsync dst src bytes op l2_hint_none] init obs final.
Proof.
  intros plain_step state arch device dst src bytes op hint init obs final Herase Hok Hbytes Hrun.
  assert (Hadm : cache_hint_trace_admittedb arch
                   ([ChHintedCpAsync dst src bytes op hint] : list (cache_hint_step plain_step)) = true).
  { cbn. rewrite Hok, Hbytes. reflexivity. }
  exact (Herase _ init obs final Hadm Hrun).
Qed.

(** Inserting arbitrary [prefetch.global.{L1,L2}] hints anywhere in a trace leaves
    every observed byte and final memory state identical to the prefetch-free trace. *)
Theorem cache_prefetch_trace_erasure :
  forall (plain_step state : Type) arch (device : cache_hint_device plain_step state)
         prefix suffix level addr init obs final,
    ptx_cache_hint_semantic_erasure arch device ->
    ptx_cache_hint_arch_okb arch = true ->
    cache_hint_trace_admittedb arch prefix = true ->
    cache_hint_trace_admittedb arch suffix = true ->
    device (prefix ++ [ChPrefetch level addr] ++ suffix) init obs final ->
    device (erase_cache_hints_trace (prefix ++ suffix)) init obs final.
Proof.
  intros plain_step state arch device prefix suffix level addr init obs final
    Herase Hok Hpre Hsuf Hrun.
  assert (Hadm : cache_hint_trace_admittedb arch (prefix ++ [ChPrefetch level addr] ++ suffix) = true).
  { rewrite !cache_hint_trace_admittedb_app, Hpre, Hsuf. cbn. rewrite Hok. reflexivity. }
  pose proof (Herase _ init obs final Hadm Hrun) as He.
  rewrite !erase_cache_hints_app in He. cbn [erase_cache_hints_trace flat_map app] in He.
  rewrite erase_cache_hints_app. exact He.
Qed.

Corollary cache_prefetch_only_zero_effect :
  forall (plain_step state : Type) arch (device : cache_hint_device plain_step state)
         tr init obs final,
    ptx_cache_hint_semantic_erasure arch device ->
    ptx_cache_hint_arch_okb arch = true ->
    forallb is_prefetch_step tr = true ->
    (forall s o s', device [] s o s' -> o = [] /\ s' = s) ->
    device tr init obs final ->
    obs = [] /\ final = init.
Proof.
  intros plain_step state arch device tr init obs final Herase Hok Hpf Hnil Hrun.
  assert (Hadm : cache_hint_trace_admittedb arch tr = true).
  { clear Hrun. induction tr as [|st rest IH]; [reflexivity|].
    destruct st; cbn in Hpf; try discriminate.
    cbn. rewrite Hok. apply IH; exact Hpf. }
  pose proof (Herase tr init obs final Hadm Hrun) as He.
  rewrite (erase_prefetch_only_nil _ tr Hpf) in He.
  exact (Hnil init obs final He).
Qed.

(** Full-trace observational equivalence / property transfer: any safety or
    functional property proved of the unhinted trace holds verbatim for the
    hinted and prefetched trace. *)
Theorem cache_hint_refines_plain_trace :
  forall (plain_step state : Type) arch (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) tr,
    ptx_cache_hint_semantic_erasure arch device ->
    cache_hint_trace_admittedb arch tr = true ->
    (forall init obs final, device (erase_cache_hints_trace tr) init obs final -> P init obs final) ->
    forall init obs final, device tr init obs final -> P init obs final.
Proof.
  intros plain_step state arch device P tr Herase Hadm Hplain init obs final Hrun.
  exact (Hplain init obs final (Herase tr init obs final Hadm Hrun)).
Qed.

Corollary a100_cache_hint_refines_plain_trace :
  forall (plain_step state : Type) (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) tr,
    a100_cache_hint_semantic_erasure device ->
    cache_hint_trace_admittedb "sm_80"%string tr = true ->
    (forall init obs final, device (erase_cache_hints_trace tr) init obs final -> P init obs final) ->
    forall init obs final, device tr init obs final -> P init obs final.
Proof.
  intros; eapply cache_hint_refines_plain_trace; eassumption.
Qed.

Corollary h100_cache_hint_refines_plain_trace :
  forall (plain_step state : Type) (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) tr,
    h100_cache_hint_semantic_erasure device ->
    cache_hint_trace_admittedb "sm_90a"%string tr = true ->
    (forall init obs final, device (erase_cache_hints_trace tr) init obs final -> P init obs final) ->
    forall init obs final, device tr init obs final -> P init obs final.
Proof.
  intros; eapply cache_hint_refines_plain_trace; eassumption.
Qed.

(** ** Non-vacuity satisfiability witness (concrete memory machine) *)

Record hint_mem_state : Type := mk_hint_mem_state {
  hms_gmem : Z -> Z;
  hms_smem : Z -> Z
}.

Fixpoint copy_bytes_loop (src_mem dst_mem : Z -> Z) (dst src : Z) (n : nat) : Z -> Z :=
  match n with
  | O => dst_mem
  | S k =>
      let m' := copy_bytes_loop src_mem dst_mem dst src k in
      fun a => if Z.eqb a (dst + Z.of_nat k) then src_mem (src + Z.of_nat k) else m' a
  end.

Fixpoint read_bytes_loop (mem : Z -> Z) (addr : Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S k => read_bytes_loop mem addr k ++ [mem (addr + Z.of_nat k)]
  end.

Fixpoint ref_hint_exec (tr : list (cache_hint_step (Z * Z))) (st : hint_mem_state)
    : list Z * hint_mem_state :=
  match tr with
  | [] => ([], st)
  | ChPlain (addr, v) :: rest =>
      let st' := mk_hint_mem_state (fun a => if Z.eqb a addr then v else hms_gmem st a) (hms_smem st) in
      ref_hint_exec rest st'
  | ChHintedLoad addr width _ :: rest =>
      let loaded := read_bytes_loop (hms_gmem st) addr width in
      let '(obs, final) := ref_hint_exec rest st in
      (loaded ++ obs, final)
  | ChHintedCpAsync dst src bytes _ _ :: rest =>
      let st' := mk_hint_mem_state (hms_gmem st) (copy_bytes_loop (hms_gmem st) (hms_smem st) dst src bytes) in
      ref_hint_exec rest st'
  | ChPrefetch _ _ :: rest =>
      ref_hint_exec rest st
  end.

Definition ref_hint_device : cache_hint_device (Z * Z) hint_mem_state :=
  fun tr init obs final => ref_hint_exec tr init = (obs, final).

Lemma ref_hint_exec_erase : forall tr st,
  ref_hint_exec (erase_cache_hints_trace tr) st = ref_hint_exec tr st.
Proof.
  induction tr as [|step rest IH]; intros st; [reflexivity|].
  destruct step as [[addr v]|addr width hint|dst src bytes op hint|level addr]; cbn.
  - apply IH.
  - rewrite IH. reflexivity.
  - apply IH.
  - apply IH.
Qed.

Theorem ptx_cache_hint_semantic_erasure_satisfiable :
  exists (device : cache_hint_device (Z * Z) hint_mem_state),
    a100_cache_hint_semantic_erasure device /\
    h100_cache_hint_semantic_erasure device /\
    (forall tr init, exists obs final, device tr init obs final) /\
    (forall s o s', device [] s o s' -> o = [] /\ s' = s).
Proof.
  exists ref_hint_device.
  split; [intros tr init obs final _ Hrun; unfold ref_hint_device in *; rewrite ref_hint_exec_erase; exact Hrun|].
  split; [intros tr init obs final _ Hrun; unfold ref_hint_device in *; rewrite ref_hint_exec_erase; exact Hrun|].
  split; [intros tr init; destruct (ref_hint_exec tr init) as [obs final] eqn:Heq; exists obs, final; exact Heq|].
  intros s o s' Hnil. unfold ref_hint_device in Hnil. cbn in Hnil.
  inversion Hnil; auto.
Qed.

(** Negative control / refutation: a device whose loaded value depends on the
    L2 sector hint (returning [1] under [L2::128B] vs [0] under plain load)
    provably violates both [a100_cache_hint_semantic_erasure] and
    [h100_cache_hint_semantic_erasure]. *)
Definition corrupt_hint_device : cache_hint_device (Z * Z) hint_mem_state :=
  fun tr init obs final =>
    match tr with
    | [ChHintedLoad 0 1 (mk_l2_load_hint (Some L2_128B) None)] => obs = [1] /\ final = init
    | _ => obs = [0] /\ final = init
    end.

Theorem cache_hint_corruption_violates_erasure :
  ~ a100_cache_hint_semantic_erasure corrupt_hint_device /\
  ~ h100_cache_hint_semantic_erasure corrupt_hint_device.
Proof.
  set (tr := [ChHintedLoad (plain_step := Z * Z) 0 1 (mk_l2_load_hint (Some L2_128B) None)]).
  set (st0 := mk_hint_mem_state (fun _ => 0) (fun _ => 0)).
  split; intro Hconf.
  - pose proof (Hconf tr st0 [1] st0 eq_refl (conj eq_refl eq_refl)) as Hbad.
    cbn in Hbad. destruct Hbad as [Heq _]. discriminate Heq.
  - pose proof (Hconf tr st0 [1] st0 eq_refl (conj eq_refl eq_refl)) as Hbad.
    cbn in Hbad. destruct Hbad as [Heq _]. discriminate Heq.
Qed.
