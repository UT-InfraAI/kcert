(** * The serial group step of [loop.map_group_pipeline] (#1639, design 6.1.d step 6, serial half; STATUS step 3a).
    One group [(r, d)] of the fused keep-mode source stage runs phase A (columns [KA*d .. KA*d+KA-1] of [body1])
    then phase B (columns of [body2]). The kernel's block for that group runs, in the canonical schedule, the copy
    loop ([Wz[e] := z[base_z + e]], [e < SZ_z]), phase A ([gpp_bodyA]: staged [z] loads from [Wz], every store
    of a kept intermediate [T] duplicated into its workgroup copy [WT]) and phase B ([gpp_bodyB]: [z] and [T]
    loads from the workgroup copies), iteration by iteration in increasing order and in one thread context.
    [serial_group] shows: if the source and kernel memories agree outside the workgroup allocations [WG] when the
    group starts, they agree outside [WG] when it ends, and the kernel memory keeps every allocation header.
    The pieces: [GroupSerial.copy_phase_pairs] (the copy pairs [z] with [Wz]), [GroupRedirect.gr_phase_run]
    (each phase as a sequence of related iterations), [Create.phaseA_creates_pair] (column [k] of phase A
    pairs [T[base + (k - KA*d)]] with [WT[k - KA*d]]) and [GroupSerial.pair_persist] (later iterations keep the
    pair), then [GroupSerial.zslice_of_kernel_pairs] for phase B's slice relation.
    The hypotheses on bindings and allocations ([gr_instance], the views and workgroup facts) are the ones the
    pass discharges from its checks, the contract and the candidate declarations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupEffect SameGroupRegion SameGroupSlice
  SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupCells GroupPairing GroupRedirect GroupCopy GroupSerial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Create.
Import ListNotations.
Open Scope Z_scope.

(** ** The section hypotheses of [GroupRedirect] for one phase instance, bundled. *)
Definition gr_instance iw scope rename (Lv Sv:nat->bool) entries dups Rm Dm (Etop Etop2:runtime_environment)
    (Reads Wr:nat->Prop) r d (Dw:nat->Prop) : Prop :=
  scoped_renaming_injective (fun x => In x scope) rename /\
  (forall v, Lv v = true -> gr_in Etop Reads v) /\
  (forall v, Sv v = true -> gr_in Etop Wr v) /\
  (forall e, In e entries -> gr_entry_ok iw Etop Etop2 Wr r d e) /\
  (forall e, In e dups -> gr_dup_ok iw Sv Etop2 Wr r d Dw e) /\
  (forall id, Reads id -> ~ Dw id) /\
  (0 <= r <= Rm) /\ (0 <= d <= Dm) /\
  (forall e, In e dups -> exists bT dT bW dW, Etop (ge_view e) = Some bT /\ runtime_view_layout bT = Some dT /\
     view_strides dT = [1] /\ ~ Dw (view_allocation dT) /\ Etop2 (ge_wview e) = Some bW /\
     runtime_view_layout bW = Some dW /\ view_strides dW = [1]) /\
  NoDup (map ge_view dups) /\
  (forall e e' a a', In e dups -> In e' dups -> ge_view e <> ge_view e' ->
     (dup_alloc_T Etop e a -> dup_alloc_T Etop e' a' -> a <> a') /\
     (dup_alloc_W Etop2 e a -> dup_alloc_W Etop2 e' a' -> a <> a')) /\
  (forall v e a b dv, Sv v = true -> gr_dfind dups v = None -> In e dups -> Etop v = Some b ->
     runtime_view_layout b = Some dv -> dup_alloc_T Etop e a -> view_allocation dv <> a) /\
  (forall v b dv, Sv v = true -> Etop v = Some b -> runtime_view_layout b = Some dv -> ~ Dw (view_allocation dv)).

(** One related iteration [o] of a phase: the source body runs from [s1 o] to [s1 (S o)], the kernel body from
    [s2 o] to [s2 (S o)]; [X o] is an extra fact of the kernel environment. *)
Definition gr_iter iw cfg context scope rename Rm Dm (Etop Etop2:runtime_environment) r d facts R1 R2
    (s1 s2:nat -> byte_memory) (X:nat -> runtime_environment -> Prop) (o:nat) : Prop :=
  exists L1 L2 f1 f2,
    existing_bindings_preserved Etop L1 /\ existing_bindings_preserved Etop2 L2 /\
    gf_env (fun x => In x scope) rename L1 L2 /\ sk_models iw Rm Dm r d facts L1 /\
    eval_region_in_context f1 iw cfg context YieldExit [] R1 L1 (s1 o) = Returned ([], s1 (S o)) /\
    eval_region_in_context f2 iw cfg context YieldExit [] R2 L2 (s2 o) = Returned ([], s2 (S o)) /\
    X o L2.

Theorem gr_phase_run_instance : forall iw cfg context scope rename Lv Sv entries dups Rm Dm Etop Etop2 Reads Wr r d Dw
    n s1 s2 facts R1 R2 X,
  check_execution_context iw context = Returned tt ->
  gr_instance iw scope rename Lv Sv entries dups Rm Dm Etop Etop2 Reads Wr r d Dw ->
  gr_regionb iw scope rename Lv Sv entries dups Rm Dm facts R1 R2 = true ->
  (forall o, (o < n)%nat -> gr_iter iw cfg context scope rename Rm Dm Etop Etop2 r d facts R1 R2 s1 s2 X o) ->
  rmem iw cfg context entries Etop Etop2 Reads r d (s1 0%nat) (s2 0%nat) -> dup_readable dups Etop Etop2 (s2 0%nat) ->
  group_effect Dw Wr (s1 0%nat) (s1 n) (s2 0%nat) (s2 n) /\ dup_pairs iw cfg context dups Etop Etop2 r d (s2 0%nat) (s2 n) /\
  rmem iw cfg context entries Etop Etop2 Reads r d (s1 n) (s2 n) /\ dup_readable dups Etop Etop2 (s2 n).
Proof.
  intros iw cfg context scope rename Lv Sv entries dups Rm Dm Etop Etop2 Reads Wr r d Dw n s1 s2 facts R1 R2 X
    C [Inj [LV [SV [En [Du [RD [Rr [Dr [DL [DV [DS [SS SN]]]]]]]]]]]] Rel Iter M0 Rd0.
  apply (gr_phase_run iw cfg context C scope rename Lv Sv entries dups Rm Dm Etop Etop2 Reads Wr r d Dw Inj LV SV En Du RD
    Rr Dr DL DV DS SS SN n s1 s2 facts R1 R2 Rel); [|exact M0|exact Rd0].
  intros o Ho; destruct (Iter o Ho) as [L1 [L2 [f1 [f2 [A [B [G [M [E1 [E2 _]]]]]]]]]].
  exists L1, L2, f1, f2; auto 7.
Qed.

Lemma readable_of_hdr : forall (m m':byte_memory) a x,
  mem_hdr m' a = mem_hdr m a -> m a = Some x -> allocation_readable x = true ->
  exists y, m' a = Some y /\ allocation_readable y = true.
Proof.
  intros m m' a x H E R; unfold mem_hdr in H; rewrite E in H.
  destruct (m' a) as [y|]; cbn in H; [|discriminate].
  injection H as Hy; exists y; split; [reflexivity|unfold allocation_header in Hy; congruence].
Qed.

Section SerialGroup.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (plan:group_pipeline_plan) (Rm:Z) (ez:gr_entry) (ets:list gr_entry).
Variables (Etop Etop2:runtime_environment) (r d:Z) (WG WrA WrB:nat -> Prop).
Let F := gpp_F plan.
Let KA := gpp_KA plan.
Let KB := gpp_KB plan.
Let NotWG := fun a => ~ WG a.
Let Sc := gpp_scope plan.
Let Id := fun x : nat => x.

Hypothesis InstA : gr_instance iw Sc Id (gp_lvA plan) (gp_svA plan) [ez] ets Rm (gpp_D plan) Etop Etop2 NotWG WrA r d WG.
Hypothesis InstB : gr_instance iw Sc Id (gp_lvB plan) (gp_svB plan) (ez :: ets) [] Rm (gpp_D plan) Etop Etop2 NotWG WrB r d WG.
Hypothesis RegionA : gr_regionb iw Sc Id (gp_lvA plan) (gp_svA plan) [ez] ets Rm (gpp_D plan) (gpp_factsA plan)
  (gkf_body1 F) (gpp_bodyA plan) = true.
Hypothesis RegionB : gr_regionb iw Sc Id (gp_lvB plan) (gp_svB plan) (ez :: ets) [] Rm (gpp_D plan) (gpp_factsB plan)
  (gkf_body2 F) (gpp_bodyB plan) = true.
Hypothesis Covered : Forall (gp_covered plan) ets.
Hypothesis Creates : forall e, In e ets -> gp_createb plan e = true.
(** The staged views are bound identically at the top of both runs, outside [WG]; their workgroup copies are in [WG]. *)
Hypothesis SameViews : forall e, In e (ez :: ets) -> Etop2 (ge_view e) = Etop (ge_view e).
Hypothesis ViewsOut : forall e, In e (ez :: ets) -> forall b dv, Etop (ge_view e) = Some b ->
  runtime_view_layout b = Some dv -> ~ WG (view_allocation dv).
Hypothesis WviewsIn : forall e, In e (ez :: ets) -> forall b dv, Etop2 (ge_wview e) = Some b ->
  runtime_view_layout b = Some dv -> WG (view_allocation dv).
(** Every other view the kernel's phase A body stores is bound to an allocation other than either copy of [T]. *)
Hypothesis BodyAStores : forall e, In e ets -> forall v, In v (gp_store_views (gpp_bodyA plan)) ->
  v <> ge_view e -> v <> ge_wview e ->
  exists bv dv, Etop2 v = Some bv /\ runtime_view_layout bv = Some dv /\
    forall a, (dup_alloc_T Etop2 e a \/ dup_alloc_W Etop2 e a) -> view_allocation dv <> a.
(** The staged input's copy. *)
Variables (cg cv ce:nat) (bz bWz:runtime_binding) (vz vWz:memref_descriptor).
Hypothesis ZBind : Etop (ge_view ez) = Some bz.
Hypothesis ZLayout : runtime_view_layout bz = Some vz.
Hypothesis WzBind : Etop2 (ge_wview ez) = Some bWz.
Hypothesis WzLayout : runtime_view_layout bWz = Some vWz.
Hypothesis WzStride : view_strides vWz = [1].
Hypothesis SzPos : 0 < ge_sz ez.

Let ld (m:byte_memory) b i := gr_load iw cfg context m b i.

Lemma alloc_z_wz : view_allocation vz <> view_allocation vWz.
Proof.
  intro E; apply (ViewsOut ez (or_introl eq_refl) _ _ ZBind ZLayout); rewrite E.
  exact (WviewsIn ez (or_introl eq_refl) _ _ WzBind WzLayout).
Qed.

(** *** Phase A creates and keeps the pair at every offset of every kept intermediate. *)
Lemma phaseA_pairs : forall (s1 s2:nat -> byte_memory) e t bT bW,
  (forall o, (o < Z.to_nat KA)%nat -> gr_iter iw cfg context Sc Id Rm (gpp_D plan) Etop Etop2 r d (gpp_factsA plan)
     (gkf_body1 F) (gpp_bodyA plan) s1 s2
     (fun o L2 => affine_environment_models iw r (KA * d + Z.of_nat o) (gp_col_facts F) L2) o) ->
  rmem iw cfg context [ez] Etop Etop2 NotWG r d (s1 0%nat) (s2 0%nat) -> dup_readable ets Etop Etop2 (s2 0%nat) ->
  In e ets -> 0 <= t < ge_sz e -> Etop (ge_view e) = Some bT -> Etop2 (ge_wview e) = Some bW ->
  ld (s2 (Z.to_nat KA)) bT (ge_base_value r d e + t) = ld (s2 (Z.to_nat KA)) bW t.
Proof.
  intros s1 s2 e t bT bW Iter M0 Rd0 Ie Ht ET EW.
  pose proof (proj1 (Forall_forall _ _) Covered e Ie) as [Cd [SzKA _]].
  set (nA := Z.to_nat KA) in *.
  set (o := Z.to_nat t).
  assert (Ho : (o < nA)%nat) by (unfold o, nA; fold KA in SzKA; clear - Ht SzKA; lia).
  assert (Eo : Z.of_nat o = t) by (unfold o; clear - Ht; lia).
  (* the prefix of [o] iterations *)
  destruct (gr_phase_run_instance iw cfg context Sc Id (gp_lvA plan) (gp_svA plan) [ez] ets Rm (gpp_D plan) Etop Etop2
    NotWG WrA r d WG o s1 s2 (gpp_factsA plan) (gkf_body1 F) (gpp_bodyA plan) _ Context InstA RegionA
    (fun o' Ho' => Iter o' ltac:(clear - Ho Ho'; lia)) M0 Rd0) as [_ [_ [Mo Rdo]]].
  (* iteration [o]: the creation *)
  destruct (Iter o Ho) as [L1 [L2 [f1 [f2 [X1 [X2 [Ag [Mod [Run1 [Run2 Aff]]]]]]]]]].
  destruct InstA as [_ [_ [_ [_ [Du _]]]]].
  destruct (Du e Ie) as [_ [bW' [dW [EW' [LW [WGW [_ [EBase [B0 BM]]]]]]]]].
  rewrite EW in EW'; injection EW' as <-.
  assert (ET2 : Etop2 (ge_view e) = Some bT) by (rewrite (SameViews e (or_intror Ie)); exact ET).
  destruct InstA as [_ [_ [_ [_ [_ [_ [_ [_ [DL _]]]]]]]]].
  destruct (DL e Ie) as [bT' [dT [_ [_ [ET' [LT _]]]]]].
  rewrite ET in ET'; injection ET' as <-.
  assert (NT : ~ WG (view_allocation dT)) by exact (ViewsOut e (or_intror Ie) _ _ ET LT).
  assert (Diff : view_allocation dT <> view_allocation dW) by (intro E; apply NT; rewrite E; exact WGW).
  destruct (Rdo e Ie (view_allocation dT) (or_introl (ex_intro _ bT (ex_intro _ dT (conj ET (conj LT eq_refl))))))
    as [aT [AT RT]].
  destruct (Rdo e Ie (view_allocation dW) (or_intror (ex_intro _ bW (ex_intro _ dW (conj EW (conj LW eq_refl))))))
    as [aW [AW RW]].
  assert (Base : ge_base_value r d e = ge_cr e * r + KA * d) by (unfold ge_base_value; rewrite Cd; reflexivity).
  assert (Hb : 0 <= ge_base_value r d e <= ge_cr e * r + (KA * d + Z.of_nat o)) by (rewrite Base in B0 |- *; clear - B0 Eo Ht; lia).
  assert (Hm : ge_cr e * r + (KA * d + Z.of_nat o) < scalar_modulus iw Index)
    by (rewrite Base in BM; clear - BM Ht Eo; lia).
  pose proof (phaseA_creates_pair plan e f2 iw cfg context Etop2 L2 (s2 o) [] (s2 (S o)) r (KA * d + Z.of_nat o)
    (ge_base_value r d e) bT dT bW dW aT aW Context (Creates e Ie) X2 Aff Hb Hm
    EBase ET2 LT EW LW Diff AT RT AW RW) as Pair.
  assert (Others : forall v, In v (gp_store_views (gpp_bodyA plan)) -> v <> ge_view e -> v <> ge_wview e ->
    exists bv dv, Etop2 v = Some bv /\ runtime_view_layout bv = Some dv /\
      view_allocation dv <> view_allocation dT /\ view_allocation dv <> view_allocation dW).
  { intros v Iv N1 N2; destruct (BodyAStores e Ie v Iv N1 N2) as [bv [dv [Bv [Lv' Ne]]]].
    exists bv, dv; split; [exact Bv|split; [exact Lv'|split]].
    - apply Ne; left; exists bT, dT; auto.
    - apply Ne; right; exists bW, dW; auto. }
  specialize (Pair Others Run2).
  replace (ge_cr e * r + (KA * d + Z.of_nat o)) with (ge_base_value r d e + t) in Pair by (rewrite Base, Eo; clear; lia).
  replace (ge_base_value r d e + t - ge_base_value r d e) with t in Pair by (clear; lia).
  (* the remaining iterations keep it *)
  destruct (gr_phase_run_instance iw cfg context Sc Id (gp_lvA plan) (gp_svA plan) [ez] ets Rm (gpp_D plan) Etop Etop2
    NotWG WrA r d WG (S o) s1 s2 (gpp_factsA plan) (gkf_body1 F) (gpp_bodyA plan) _ Context InstA RegionA
    (fun o' Ho' => Iter o' ltac:(clear - Ho Ho'; lia)) M0 Rd0) as [_ [_ [MSo RdSo]]].
  destruct (gr_phase_run_instance iw cfg context Sc Id (gp_lvA plan) (gp_svA plan) [ez] ets Rm (gpp_D plan) Etop Etop2
    NotWG WrA r d WG (nA - S o) (fun i => s1 (i + S o)%nat) (fun i => s2 (i + S o)%nat) (gpp_factsA plan) (gkf_body1 F)
    (gpp_bodyA plan) (fun i => fun L2 => affine_environment_models iw r (KA * d + Z.of_nat (i + S o)) (gp_col_facts F) L2)
    Context InstA RegionA) as [_ [Persist _]].
  { intros o' Ho'; exact (Iter (o' + S o)%nat ltac:(clear - Ho Ho'; lia)). }
  { exact MSo. }
  { exact RdSo. }
  replace (nA - S o + S o)%nat with nA in Persist by (clear - Ho; lia).
  exact (pair_persist iw cfg context ets Etop Etop2 r d _ _ e t bT bW Persist Ie Ht ET EW Pair).
Qed.

(** *** The group. *)
Theorem serial_group : forall (sc s1A s2A s1B s2B:nat -> byte_memory) (Lc:nat -> runtime_environment),
  (forall o, (o < Z.to_nat (ge_sz ez))%nat ->
     Lc o (ge_base ez) = Some (ScalarBinding (Bits Index (ge_base_value r d ez))) /\
     Lc o ce = Some (ScalarBinding (Bits Index (Z.of_nat o))) /\
     Lc o (ge_view ez) = Some bz /\ Lc o (ge_wview ez) = Some bWz /\
     exists f values, eval_region_in_context f iw cfg context YieldExit []
       (copy_body cg cv (ge_base ez) ce (ge_view ez) (ge_wview ez)) (Lc o) (sc o) = Returned (values, sc (S o))) ->
  (forall o, (o < Z.to_nat KA)%nat -> gr_iter iw cfg context Sc Id Rm (gpp_D plan) Etop Etop2 r d (gpp_factsA plan)
     (gkf_body1 F) (gpp_bodyA plan) s1A s2A
     (fun o L2 => affine_environment_models iw r (KA * d + Z.of_nat o) (gp_col_facts F) L2) o) ->
  (forall o, (o < Z.to_nat KB)%nat -> gr_iter iw cfg context Sc Id Rm (gpp_D plan) Etop Etop2 r d (gpp_factsB plan)
     (gkf_body2 F) (gpp_bodyB plan) s1B s2B (fun _ _ => True) o) ->
  s2A 0%nat = sc (Z.to_nat (ge_sz ez)) -> s1B 0%nat = s1A (Z.to_nat KA) -> s2B 0%nat = s2A (Z.to_nat KA) ->
  mem_agree NotWG (s1A 0%nat) (sc 0%nat) ->
  sc 0%nat (view_allocation vz) <> None ->
  (exists aW, sc 0%nat (view_allocation vWz) = Some aW /\ allocation_readable aW = true) ->
  dup_readable ets Etop Etop2 (sc 0%nat) ->
  mem_agree NotWG (s1B (Z.to_nat KB)) (s2B (Z.to_nat KB)) /\
  (forall id, mem_hdr (s2B (Z.to_nat KB)) id = mem_hdr (sc 0%nat) id).
Proof.
  intros sc s1A s2A s1B s2B Lc IterC IterA IterB LA LB1 LB2 AG0 ZP WP Rd0.
  set (nC := Z.to_nat (ge_sz ez)) in *.
  pose proof InstA as [_ [_ [_ [EnA _]]]].
  destruct (EnA ez (or_introl eq_refl)) as [bZ' [dZ [bW' [dW' [ZB [ZL [_ [WB [WL [_ [EBz [B0 BM]]]]]]]]]]]].
  (* copy *)
  destruct (copy_phase_pairs iw cfg context Context nC sc Lc cg cv (ge_base ez) ce (ge_view ez) (ge_wview ez)
    (ge_base_value r d ez) bz vz bWz vWz B0 ltac:(unfold nC; clear - BM SzPos; lia) ZLayout WzLayout WzStride
    alloc_z_wz ZP WP IterC) as [CPairs [CSame [_ CHdr]]].
  assert (WGWz : WG (view_allocation vWz)) by exact (WviewsIn ez (or_introl eq_refl) _ _ WzBind WzLayout).
  assert (AGc : mem_agree NotWG (s1A 0%nat) (s2A 0%nat)).
  { rewrite LA; destruct AG0 as [H0 C0]; split.
    - intros id; rewrite CHdr; apply H0.
    - intros id z NW; unfold mem_loc; rewrite CSame; [apply C0; exact NW|intro E; subst id; contradiction]. }
  assert (ZA : zslice iw cfg context [ez] Etop Etop2 r d (s1A 0%nat) (s2A 0%nat)).
  { apply (zslice_of_kernel_pairs iw cfg context [ez] Etop Etop2 r d WG _ _ AGc).
    - intros e [<-|[]] b Eb; rewrite ZBind in Eb; injection Eb as <-; exists vz; split; [exact ZLayout|].
      exact (ViewsOut ez (or_introl eq_refl) _ _ ZBind ZLayout).
    - intros e [<-|[]] bZ bW EZ EW t Ht; rewrite ZBind in EZ; injection EZ as <-; rewrite WzBind in EW; injection EW as <-.
      rewrite LA; apply CPairs; unfold nC; clear - Ht; lia. }
  assert (RdA : dup_readable ets Etop Etop2 (s2A 0%nat)).
  { intros e Ie a A; destruct (Rd0 e Ie a A) as [x [Ex Rx]].
    rewrite LA; exact (readable_of_hdr _ _ a x (CHdr a) Ex Rx). }
  (* phase A *)
  destruct (gr_phase_run_instance iw cfg context Sc Id (gp_lvA plan) (gp_svA plan) [ez] ets Rm (gpp_D plan) Etop Etop2
    NotWG WrA r d WG (Z.to_nat KA) s1A s2A (gpp_factsA plan) (gkf_body1 F) (gpp_bodyA plan) _ Context InstA RegionA
    IterA (conj AGc ZA) RdA) as [EffA [_ [[AGA ZAA] _]]].
  (* the slice relation of phase B *)
  assert (ZB' : zslice iw cfg context (ez :: ets) Etop Etop2 r d (s1B 0%nat) (s2B 0%nat)).
  { intros e [<-|Ie] bZ bW EZ EW t Ht.
    - rewrite LB1, LB2; exact (ZAA ez (or_introl eq_refl) bZ bW EZ EW t Ht).
    - rewrite LB1, LB2.
      apply (zslice_of_kernel_pairs iw cfg context ets Etop Etop2 r d WG _ _ AGA); [| |exact Ie|exact EZ|exact EW|exact Ht].
      + intros e' In' b Eb; destruct InstA as [_ [_ [_ [_ [_ [_ [_ [_ [DL _]]]]]]]]].
        destruct (DL e' In') as [bT [dT [_ [_ [ET [LT _]]]]]]; rewrite ET in Eb; injection Eb as <-.
        exists dT; split; [exact LT|exact (ViewsOut e' (or_intror In') _ _ ET LT)].
      + intros e' In' bT bW2 ET EW' t' Ht'.
        exact (phaseA_pairs s1A s2A e' t' bT bW2 IterA (conj AGc ZA) RdA In' Ht' ET EW'). }
  assert (RdB : dup_readable [] Etop Etop2 (s2B 0%nat)) by (intros e []).
  assert (AGB0 : mem_agree NotWG (s1B 0%nat) (s2B 0%nat)) by (rewrite LB1, LB2; exact AGA).
  destruct (gr_phase_run_instance iw cfg context Sc Id (gp_lvB plan) (gp_svB plan) (ez :: ets) [] Rm (gpp_D plan) Etop
    Etop2 NotWG WrB r d WG (Z.to_nat KB) s1B s2B (gpp_factsB plan) (gkf_body2 F) (gpp_bodyB plan) _ Context InstB RegionB
    IterB (conj AGB0 ZB') RdB) as [EffB [_ [[AGB _] _]]].
  split; [exact AGB|].
  intros id; destruct EffB as [_ [HB _]]; destruct EffA as [_ [HA _]].
  rewrite HB, LB2, HA, LA; apply CHdr.
Qed.
End SerialGroup.
