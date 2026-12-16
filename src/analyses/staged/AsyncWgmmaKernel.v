(** * The one-role [wgmma] composite kernel as statements (KCert #1697, review 038 S1)

    The statement form of the abstract tile program of AsyncWgmmaOneRole.v ([wg_prog]), with a ring of two stages
    ([ns = 2]).  The kernel is one warpgroup (role 0, 128 threads); its operand buffers [wk_ob] are rings of depth 2
    in the ring layout [rs] (a [wgmma] reads a whole slot, so a slot is one K slice of one operand: review 040 (A)),
    and its vote bank [wk_vb] is a buffer of depth 1.  A tile is

    - [wt_pre]: register work (the tile origin, the loads and rounding of window 0);
    - [wt_r0]: the stores of window 0 (stage 0), [fence.proxy.async], the barrier;
    - the window loop [scf.for] over windows [w = 0 .. m-1] ([wt_seg]): [wgmma.fence], the issues of window [w]
      (stage 0), [wgmma.commit_group], register work (the loads and rounding of window [w + 1]),
      [wgmma.wait_group 1], the barrier, the stores of window [w + 1] (stage 1), the fence and the barrier;
    - the peeled window [m]: [wgmma.fence], its issues, the commit and register work;
    - [wt_fin]: [wgmma.wait_group 0], the vote store, the barrier, the vote read and the epilogue (register work).

    The statement shapes are decidable ([wkt_okb], [wk_okb]); the slot layout is checked ([lay_okb]).  For every
    branch and trip-count oracle the kernel's action list is the abstract program ([wk_trace_prog]), so a checked
    kernel is accepted by the epoch monitor in every schedule of its role and is settled between the role's threads
    ([wk_one_role]).  The shapes do not fix the operand layout: any number of operand buffers of depth 2, any lines.

    Trusted modelling fact (docs/TRUST_BOUNDARY.md), the one of AsyncSchedBlock.v extended to the persistent tile
    loop as in AsyncVxKernel.v: the printed tile loop runs some number of tiles; tile [i] runs its schedule block
    ([wt_sblock]) from window position 0 ([sb_trace]), then its [wt_fin] at loop iteration [i], so the vote of tile
    [i] is evaluation [i] (the evaluation number of [lower_nvvm_op] is the loop iteration). *)
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncEpochBridge
  AsyncRingOneRole AsyncSchedBlock AsyncOpConsistency AsyncPrimGuard AsyncKernelExt AsyncVxKernel AsyncWgmmaOneRole.
Import ListNotations.
Open Scope list_scope.

(** ** The kernel *)
Record wseg : Type := mk_wseg {
  ws_iv : string; ws_ub : string; ws_args : list loop_arg;
  ws_iss : async_mlir_stmt; ws_mid : async_mlir_stmt; ws_ref : async_mlir_stmt }.

Record wktile : Type := mk_wktile {
  wt_pre : async_mlir_stmt; wt_r0 : async_mlir_stmt; wt_seg : wseg;
  wt_liss : async_mlir_stmt; wt_lmid : async_mlir_stmt;
  wt_vname : string; wt_vpred : string; wt_vread : string; wt_epi : async_mlir_stmt }.

(** [wk_tlo], [wk_tst]: the printed tile loop's lower bound and step (the block id and the grid); the validator
    view prints them as [%c0] and [%c1] ([wk_prog]), as [tl_prog] of AsyncVxKernel.v. *)
Record wkernel : Type := mk_wkernel {
  wk_init : async_mlir_stmt; wk_tiv : string; wk_tlo : string; wk_tup : string; wk_tst : string; wk_tile : wktile }.

Definition s_wf : async_mlir_stmt := AsyncNvvm NvvmWgmmaFenceAligned.
Definition s_commit : async_mlir_stmt := AsyncNvvm NvvmWgmmaCommitGroup.
Definition s_wait (k : nat) : async_mlir_stmt := AsyncNvvm (NvvmWgmmaWaitGroup k).
Definition s_fence : async_mlir_stmt := AsyncNvvm (NvvmFenceProxyAsync "cta"%string).

Definition wseg_body (sg : wseg) : async_mlir_stmt :=
  AsyncSeq s_wf (AsyncSeq (ws_iss sg) (AsyncSeq s_commit (AsyncSeq (ws_mid sg)
    (AsyncSeq (s_wait 1) (AsyncSeq sbar (AsyncSeq (ws_ref sg) (AsyncSeq s_fence sbar))))))).

Definition wt_head (t : wktile) : async_mlir_stmt :=
  AsyncSeq (wt_pre t) (AsyncSeq (wt_r0 t) (AsyncSeq s_fence sbar)).
Definition wt_last (t : wktile) : async_mlir_stmt :=
  AsyncSeq s_wf (AsyncSeq (wt_liss t) (AsyncSeq s_commit (wt_lmid t))).

Definition wt_sblock (t : wktile) : sblock :=
  SbSeq (SbAt (wt_head t))
    (SbSeq (SbSeg (ws_iv (wt_seg t)) (ws_ub (wt_seg t)) (ws_args (wt_seg t)) (wseg_body (wt_seg t))) (SbAt (wt_last t))).

(** The tile's end: [wt_vbank] is the vote bank's slot reference. *)
Definition wt_fin (vb : nat) (t : wktile) : async_mlir_stmt :=
  AsyncSeq (s_wait 0) (AsyncSeq (AsyncNvvm (NvvmVoteStore (wt_vname t) (mk_smem_slot_ref vb 0) 4 (wt_vpred t)))
    (AsyncSeq sbar (AsyncSeq (AsyncNvvm (NvvmVoteRead (wt_vread t) [(mk_smem_slot_ref vb 0, 4)])) (wt_epi t)))).

(** ** Action lists *)
Section Trace.
Variable rs : ring_spec.
Variable vb : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.

Definition wcfg : async_check_cfg := ring_spec_cfg rs.
Definition wtr (it : nat) (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
  stmt_trace T128 bo tc wcfg [0] false it p s.
Definition wsbt (p : list nat) (b : sblock) : list epoch_action := fst (sb_trace T128 bo tc wcfg [0] p 0 b).

Definition wkt_trace (p : list nat) (i : nat) (t : wktile) : list epoch_action :=
  wsbt (p ++ [0]) (wt_sblock t) ++ wtr i (p ++ [1]) (wt_fin vb t).

Definition wk_trace (k : wkernel) : list epoch_action :=
  wtr 0 [0] (wk_init k) ++ concat (map (fun i => wkt_trace [1; i] i (wk_tile k)) (seq 0 (tc [1]))).
End Trace.

(** ** Decidable shapes *)
Section Shapes.
Variable rs : ring_spec.
Variable ob : list nat.        (* the operand buffers *)
Variable vb : nat.             (* the vote bank buffer *)
Variable AR : list reg_id.     (* the accumulator register groups *)

Notation base := (rs_slot_base rs).

(** The registers a register-work statement names, on every path. *)
Fixpoint sc_regs (s : async_mlir_stmt) : list nat :=
  match s with
  | AsyncPrim pr => map fst (primitive_operands pr) ++ map fst (primitive_results pr)
  | AsyncNvvm (NvvmMmaSyncU _ dsts a b c _ _) => (a ++ b ++ c) ++ dsts
  | AsyncNvvm (NvvmGlobalPtr dst mref _ _ off) => [mref; off; dst]
  | AsyncNvvm (NvvmTmapPtr dst mref) => [mref; dst]
  | AsyncNvvm (NvvmGlobalVecStore _ vals mref _ _ ix _) => vals ++ [mref; ix]
  | AsyncNvvm (NvvmHwExpF32 dst src) | AsyncNvvm (NvvmShflBflyF32 dst src _) => [src; dst]
  | AsyncNvvm (NvvmHwDivF32 dst num den) => [num; den; dst]
  | AsyncBranchIf _ x eo => sc_regs x ++ match eo with Some y => sc_regs y | None => [] end
  | AsyncSeq x y => sc_regs x ++ sc_regs y
  | AsyncLocalIf _ x => sc_regs x
  | AsyncBranchIfV _ r x y => sc_regs x ++ sc_regs y ++ map br_then r ++ map br_else r ++ map br_out r
  | _ => []
  end.

Definition no_ar (l : list nat) : bool := forallb (fun r => negb (nat_in_list r AR)) l.

(** Register work that does not name an accumulator group. *)
Definition scx_okb (s : async_mlir_stmt) : bool := sc_okb s && no_ar (sc_regs s).

Definition op_ref_okb (d : nat) (r : smem_slot_ref) : bool := Nat.eqb (ssr_stage r) d && nat_in_list (ssr_buf r) ob.

(** The issues of a window: [wgmma]s of two different operand buffers at stage 0 into an accumulator group, and
    register work. *)
Fixpoint iss_sb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x y => iss_sb x && iss_sb y
  | AsyncNvvm (NvvmWgmmaMmaAsync acc da db _ _ _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncBf16 acc da db _ _ _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncFp16 acc da db _ _ _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncFp8Fmt _ _ acc da db _ _ _ _ _ _) =>
      op_ref_okb 0 da && op_ref_okb 0 db && negb (Nat.eqb (ssr_buf da) (ssr_buf db)) && nat_in_list (arr_reg_group acc) AR
  | _ => scx_okb s
  end.

(** The stores of a window at stage [d]: staging stores and register work. *)
Fixpoint ref_sb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x y => ref_sb d x && ref_sb d y
  | AsyncNvvm (NvvmSmemStoreN _ r w0 ws) => op_ref_okb d r && no_ar (map fst (smem_store_words w0 ws))
  | _ => scx_okb s
  end.

Fixpoint st_bufs (s : async_mlir_stmt) : list nat :=
  match s with
  | AsyncSeq x y => st_bufs x ++ st_bufs y
  | AsyncNvvm (NvvmSmemStoreN _ r _ _) => [ssr_buf r]
  | _ => []
  end.

(** A window's stores store every operand buffer once. *)
Definition ref_okb' (d : nat) (s : async_mlir_stmt) : bool :=
  ref_sb d s && nodupb (st_bufs s) && forallb (fun b => nat_in_list b (st_bufs s)) ob.

(** The ring layout: operand buffers of depth 2 and a vote bank of depth 1, at disjoint slots. *)
Definition lay_okb : bool :=
  forallb (fun b => Nat.eqb (rs_slot_depth rs b) 2) ob && Nat.eqb (rs_slot_depth rs vb) 1 && nodupb ob &&
  forallb (fun a => forallb (fun b => Nat.eqb a b || Nat.leb (base a + 2) (base b) || Nat.leb (base b + 2) (base a)) ob) ob &&
  forallb (fun b => Nat.leb (base b + 2) (base vb) || Nat.leb (S (base vb)) (base b)) ob.

(** The tile's register work before its window loop and its epilogue: register work, uniform branches and loops of
    register work (the exact fallback's loop over the tile's outputs and its loop over K), and the accumulator's
    zero and read (review 041 D1: a write and a read of its register group, so register work of the abstract
    program). *)
Fixpoint epi_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmWgmmaAccZero _ _ _) | AsyncNvvm (NvvmWgmmaAccRead _ _ _ _ _) => true
  | AsyncSeq x y => epi_okb x && epi_okb y
  | AsyncBranchIf _ x eo => epi_okb x && match eo with Some y => epi_okb y | None => true end
  | AsyncFor _ _ _ _ _ b => epi_okb b
  | _ => sc_okb s
  end.

Definition wkt_okb (t : wktile) : bool :=
  epi_okb (wt_pre t) && ref_okb' 0 (wt_r0 t) &&
  iss_sb (ws_iss (wt_seg t)) && scx_okb (ws_mid (wt_seg t)) && ref_okb' 1 (ws_ref (wt_seg t)) &&
  iss_sb (wt_liss t) && scx_okb (wt_lmid t) && epi_okb (wt_epi t).

Definition wk_okb (k : wkernel) : bool := lay_okb && sc_okb (wk_init k) && wkt_okb (wk_tile k).

(** The monitor's slots: every operand slot and the vote bank are below [wn]. *)
Definition wn : nat := S (list_max (base vb :: map (fun b => S (base b)) ob)).
Definition wvs : slot_id := base vb.
Definition wstg (j : nat) : list slot_id := map (fun b => base b + j) ob.

End Shapes.

(** ** The layout gives the stage slots of the abstract program *)
Section Layout.
Variable rs : ring_spec.
Variable ob : list nat.
Variable vb : nat.
Hypothesis Hlay : lay_okb rs ob vb = true.
Notation base := (rs_slot_base rs).

Lemma lay_parts :
  (forall b, In b ob -> rs_slot_depth rs b = 2) /\ rs_slot_depth rs vb = 1 /\ NoDup ob /\
  (forall a b, In a ob -> In b ob -> a = b \/ base a + 2 <= base b \/ base b + 2 <= base a) /\
  (forall b, In b ob -> base b + 2 <= base vb \/ S (base vb) <= base b).
Proof.
  unfold lay_okb in Hlay. repeat rewrite andb_true_iff in Hlay. destruct Hlay as ((((H1 & H2) & H3) & H4) & H5).
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - intros b Hb. apply Nat.eqb_eq. exact (proj1 (forallb_forall _ _) H1 b Hb).
  - apply Nat.eqb_eq. exact H2.
  - apply nodupb_NoDup'. exact H3.
  - intros a b Ha Hb. pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) H4 a Ha) b Hb) as E.
    repeat rewrite orb_true_iff in E. rewrite Nat.eqb_eq, !Nat.leb_le in E. tauto.
  - intros b Hb. pose proof (proj1 (forallb_forall _ _) H5 b Hb) as E. rewrite orb_true_iff, !Nat.leb_le in E. exact E.
Qed.

Lemma in_list_max : forall x l, In x l -> x <= list_max l.
Proof.
  intros x l H. assert (F : Forall (fun k => k <= list_max l) l) by (apply list_max_le; lia).
  rewrite Forall_forall in F. exact (F x H).
Qed.

Lemma wvs_lt : wvs rs vb < wn rs ob vb.
Proof.
  unfold wvs, wn. pose proof (in_list_max (base vb) (base vb :: map (fun b => S (base b)) ob) (or_introl eq_refl)). lia.
Qed.

Lemma nodup_map_inj : forall (f : nat -> nat) l, NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup (map f l).
Proof.
  intros f l. induction l as [|x l IH]; intros Hn Hi; [constructor|]. inversion Hn as [|? ? Hx Hn']; subst.
  cbn. constructor.
  - intros Hm. apply in_map_iff in Hm as (y & E & Hy). assert (x = y) as <- by (apply Hi; [left; reflexivity|right; exact Hy|congruence]).
    contradiction.
  - apply IH; [exact Hn'|]. intros a b Ha Hb. apply Hi; right; assumption.
Qed.

Lemma base_inj : forall a b i j, In a ob -> In b ob -> i < 2 -> j < 2 -> base a + i = base b + j -> a = b /\ i = j.
Proof.
  intros a b i j Ha Hb Hi Hj E. destruct lay_parts as (_ & _ & _ & Hs & _).
  destruct (Hs a b Ha Hb) as [<-|[L|L]]; [split; [reflexivity|lia]|lia|lia].
Qed.

Lemma wstg_ok : stg_ok (wn rs ob vb) (wvs rs vb) 2 (wstg rs ob).
Proof.
  destruct lay_parts as (_ & _ & Hnd & _ & Hv). refine (conj _ (conj _ _)).
  - intros j Hj. apply nodup_map_inj; [exact Hnd|]. intros x y Hx Hy E. exact (proj1 (base_inj x y j j Hx Hy Hj Hj E)).
  - intros j s Hj Hs. unfold wstg in Hs. apply in_map_iff in Hs as (b & <- & Hb). split.
    + unfold wn. pose proof (in_list_max (S (base b)) (base vb :: map (fun b => S (base b)) ob)
        (or_intror (in_map (fun b => S (base b)) ob b Hb))). lia.
    + unfold wvs. destruct (Hv b Hb); lia.
  - intros i j s Hi Hj Hij Hs Hs'. unfold wstg in Hs, Hs'. apply in_map_iff in Hs as (a & <- & Ha).
    apply in_map_iff in Hs' as (b & E & Hb). apply Hij. symmetry. exact (proj2 (base_inj b a j i Hb Ha Hj Hi E)).
Qed.

Lemma op_slot : forall d r it, op_ref_okb ob d r = true ->
  acc_slot_index (wcfg rs) r it = base (ssr_buf r) + (it + d) mod 2 /\ In (ssr_buf r) ob.
Proof.
  intros d r it H. unfold op_ref_okb in H. apply andb_prop in H as [Hd Hb]. apply Nat.eqb_eq in Hd.
  apply nat_in_list_true_iff in Hb. destruct lay_parts as (Hdep & _).
  cbn. unfold rs_slot_index. rewrite Hd, (Hdep _ Hb). split; [reflexivity|exact Hb].
Qed.

Lemma op_slot_stage : forall d r it, op_ref_okb ob d r = true ->
  In (acc_slot_index (wcfg rs) r it) (wstg rs ob ((it + d) mod 2)).
Proof.
  intros d r it H. destruct (op_slot d r it H) as [E Hb]. rewrite E. unfold wstg.
  exact (in_map (fun b => base b + (it + d) mod 2) ob _ Hb).
Qed.

Lemma vote_slot : forall it, acc_slot_index (wcfg rs) (mk_smem_slot_ref vb 0) it = wvs rs vb.
Proof.
  intros it. destruct lay_parts as (_ & Hv & _). cbn. unfold rs_slot_index. cbn. rewrite Hv, Nat.mod_1_r, Nat.add_0_r.
  reflexivity.
Qed.
End Layout.

(** ** The statement shapes give the action shapes of the abstract program *)
Section Acts.
Variable rs : ring_spec.
Variable ob : list nat.
Variable vb : nat.
Variable AR : list reg_id.
Hypothesis Hlay : lay_okb rs ob vb = true.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Notation tr := (wtr rs bo tc).
Notation base := (rs_slot_base rs).

Ltac decomp H :=
  repeat match type of H with
         | In _ (flat_map _ _) => let r := fresh "r" in let Hr := fresh "Hr" in apply in_flat_map in H as [r [Hr H]];
                                  destruct Hr as [<-|[]]
         | In _ (_ ++ _) => apply in_app_or in H as [H|H]
         | In _ (map _ _) => let x := fresh "x" in let Hx := fresh "Hx" in apply in_map_iff in H as [x [<- Hx]]
         | In _ (_ :: _) => destruct H as [<-|H]
         | In _ [] => destruct H
         end.

Lemma tr_sc_regs : forall s it p a, sc_okb s = true -> In a (tr it p s) ->
  exists r, (a = ActScalarRegRead 0 r \/ a = ActScalarRegWrite 0 r) /\ In r (sc_regs s).
Proof.
  induction s as [pr|op|d pt sl w|v pt sl w|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p x H Hx; cbn in H; try discriminate.
  - unfold wtr in Hx. cbn [stmt_trace] in Hx. unfold lower_prim_actions in Hx. decomp Hx;
      eexists; (split; [first [left; reflexivity|right; reflexivity]|]); cbn [sc_regs]; apply in_or_app;
      [left|right]; apply in_map; assumption.
  - destruct op; try discriminate; unfold wtr in Hx; cbn [stmt_trace lower_nvvm_op] in Hx; try contradiction; decomp Hx;
      eexists; (split; [first [left; reflexivity|right; reflexivity]|]); cbn [sc_regs];
      rewrite ?in_app_iff in *; cbn in *; intuition (subst; auto).
  - apply andb_prop in H as [H1 H2]. unfold wtr in Hx. cbn [stmt_trace] in Hx. cbn [sc_regs].
    destruct (bo p).
    + destruct (IHt it _ x H1 Hx) as (r & E & Hr). exists r. split; [exact E|]. apply in_or_app. left. exact Hr.
    + destruct eo as [y|]; [|destruct Hx].
      destruct (IHe it _ x H2 Hx) as (r & E & Hr). exists r. split; [exact E|]. apply in_or_app. right. exact Hr.
  - apply andb_prop in H as [H1 H2]. unfold wtr in Hx. cbn [stmt_trace] in Hx. apply in_app_or in Hx as [Hx|Hx].
    + destruct (IHa it _ x H1 Hx) as (r & E & Hr). exists r. split; [exact E|]. cbn. apply in_or_app. left. exact Hr.
    + destruct (IHb it _ x H2 Hx) as (r & E & Hr). exists r. split; [exact E|]. cbn. apply in_or_app. right. exact Hr.
  - destruct Hx.
  - unfold wtr in Hx. cbn [stmt_trace] in Hx. exact (IHl it _ x H Hx).
  - apply andb_prop in H as [H1 H2]. unfold wtr in Hx. cbn [stmt_trace] in Hx. cbn [sc_regs].
    destruct (bo p); apply in_app_or in Hx as [Hx|Hx].
    + destruct (IHvt it _ x H1 Hx) as (r & E & Hr). exists r. split; [exact E|]. rewrite !in_app_iff. tauto.
    + unfold lower_prim_actions, brv_carry_prim in Hx. cbn [primitive_operands primitive_results] in Hx.
        decomp Hx; repeat match goal with H : In _ (map _ _) |- _ => apply in_map_iff in H as [? [<- ?]] end; cbn [fst];
        eexists; (split; [first [left; reflexivity|right; reflexivity]|]); rewrite !in_app_iff;
        do 2 right; first [left; apply (in_map br_then); assumption | right; left; apply (in_map br_else); assumption
                          | do 2 right; apply (in_map br_out); assumption].
    + destruct (IHve it _ x H2 Hx) as (r & E & Hr). exists r. split; [exact E|]. rewrite !in_app_iff. tauto.
    + unfold lower_prim_actions, brv_carry_prim in Hx. cbn [primitive_operands primitive_results] in Hx.
        decomp Hx; repeat match goal with H : In _ (map _ _) |- _ => apply in_map_iff in H as [? [<- ?]] end; cbn [fst];
        eexists; (split; [first [left; reflexivity|right; reflexivity]|]); rewrite !in_app_iff;
        do 2 right; first [left; apply (in_map br_then); assumption | right; left; apply (in_map br_else); assumption
                          | do 2 right; apply (in_map br_out); assumption].
Qed.

Lemma sc_tr : forall s it p, sc_okb s = true -> forallb is_sc0 (tr it p s) = true.
Proof.
  intros s it p H. apply forallb_forall. intros x Hx. destruct (tr_sc_regs s it p x H Hx) as (r & [->| ->] & _); reflexivity.
Qed.

Lemma epi_tr : forall s it p, epi_okb s = true -> forallb is_sc0 (tr it p s) = true.
Proof.
  induction s as [pr|op|d pt sl ww|v pt sl ww|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p H;
    try (eapply sc_tr; exact H).
  - destruct op; try (eapply sc_tr; exact H); unfold wtr; cbn [stmt_trace lower_nvvm_op];
      apply forallb_forall; intros x Hx; cbn [flat_map map app] in Hx; rewrite ?app_nil_r in Hx;
      repeat match goal with
             | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
             | H : In _ (_ ++ _) |- _ => apply in_app_or in H as [H|H]
             | H : In _ (map _ _) |- _ => apply in_map_iff in H as (? & <- & _)
             | H : In _ [] |- _ => destruct H
             | H : False |- _ => destruct H
             end; reflexivity.
  - cbn [epi_okb] in H. unfold wtr. cbn [stmt_trace]. apply forallb_forall. intros x Hx.
    apply in_concat in Hx as (l & Hl & Hx). apply in_map_iff in Hl as (i & <- & _).
    exact (proj1 (forallb_forall _ _) (IH i _ H) x Hx).
  - cbn [epi_okb] in H. apply andb_prop in H as [H1 H2]. unfold wtr. cbn [stmt_trace].
    destruct (bo p); [exact (IHt it _ H1)|]. destruct eo as [y|]; [exact (IHe it _ H2)|reflexivity].
  - cbn [epi_okb] in H. apply andb_prop in H as [H1 H2]. unfold wtr. cbn [stmt_trace]. rewrite forallb_app.
    apply andb_true_intro. split; [exact (IHa it _ H1)|exact (IHb it _ H2)].
Qed.

Lemma scx_tr : forall s it p, scx_okb AR s = true -> forallb (is_scx AR) (tr it p s) = true.
Proof.
  intros s it p H. unfold scx_okb in H. apply andb_prop in H as [H1 H2]. apply forallb_forall. intros x Hx.
  destruct (tr_sc_regs s it p x H1 Hx) as (r & E & Hr). unfold no_ar in H2.
  pose proof (proj1 (forallb_forall _ _) H2 r Hr) as N. destruct E as [->| ->]; exact N.
Qed.

Lemma iss_tr : forall s w p, iss_sb ob AR s = true -> forallb (iss_okb 2 (wstg rs ob) AR w) (tr w p s) = true.
Proof.
  induction s as [pr|op|d pt sl ww|v pt sl ww|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros w p H.
  all: try (apply forallb_forall; intros x Hx; unfold iss_okb; apply orb_true_intro; left;
            exact (proj1 (forallb_forall _ _) (scx_tr _ w p H) x Hx)).
  - destruct op; try (apply forallb_forall; intros x Hx; unfold iss_okb; apply orb_true_intro; left;
                      exact (proj1 (forallb_forall _ _) (scx_tr _ w p H) x Hx)).
    all: cbn [iss_sb] in H; repeat rewrite andb_true_iff in H; destruct H as (((Ha & Hb) & Hab) & Hr);
    unfold wtr; cbn [stmt_trace lower_nvvm_op map forallb]; rewrite andb_true_r; unfold iss_okb;
    apply orb_true_intro; right; cbn [forallb]; rewrite Hr, !andb_true_r;
    pose proof (op_slot_stage rs ob vb Hlay 0 desc_a w Ha) as Sa; pose proof (op_slot_stage rs ob vb Hlay 0 desc_b w Hb) as Sb;
    rewrite Nat.add_0_r in Sa, Sb; unfold stage; apply nat_in_list_true_iff in Sa, Sb; rewrite Sa, Sb, !andb_true_r;
    assert (Ne : acc_slot_index (wcfg rs) desc_b w <> acc_slot_index (wcfg rs) desc_a w) by
    (destruct (op_slot rs ob vb Hlay 0 desc_a w Ha) as [Ea Ia]; destruct (op_slot rs ob vb Hlay 0 desc_b w Hb) as [Eb Ib];
     rewrite Ea, Eb; intros E; apply negb_true_iff, Nat.eqb_neq in Hab; apply Hab;
     symmetry; refine (proj1 (base_inj rs ob vb Hlay _ _ _ _ Ib Ia _ _ E)); apply Nat.mod_upper_bound; lia);
    cbn [nodupb]; destruct (nat_in_list (acc_slot_index (wcfg rs) desc_a w) [acc_slot_index (wcfg rs) desc_b w]) eqn:E2;
    [exfalso; apply nat_in_list_true_iff in E2; destruct E2 as [E2|[]]; exact (Ne E2) | reflexivity].
  - cbn [iss_sb] in H. apply andb_prop in H as [H1 H2]. unfold wtr in *. cbn [stmt_trace]. rewrite forallb_app.
    rewrite IHa, IHb by assumption. reflexivity.
Qed.

Lemma ref_tr : forall s d it p, ref_sb ob AR d s = true ->
  forallb (ref_okb 2 (wstg rs ob) AR (it + d)) (tr it p s) = true /\
  written (tr it p s) = map (fun b => base b + (it + d) mod 2) (st_bufs s).
Proof.
  induction s as [pr|op|dd pt sl ww|v pt sl ww|nn|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d it p H.
  all: try (pose proof (scx_tr _ it p H) as S; split;
            [apply forallb_forall; intros x Hx; unfold ref_okb; apply orb_true_intro; left; exact (proj1 (forallb_forall _ _) S x Hx)
            |cbn [st_bufs map]; clear -S; induction (tr it p _) as [|y l IHl]; [reflexivity|];
             cbn in S |- *; apply andb_prop in S as [S1 S2];
             destruct y; try discriminate; destruct r; try discriminate; exact (IHl S2)]).
  - destruct op; try (pose proof (scx_tr _ it p H) as S; split;
            [apply forallb_forall; intros x Hx; unfold ref_okb; apply orb_true_intro; left; exact (proj1 (forallb_forall _ _) S x Hx)
            |cbn [st_bufs map]; clear -S; induction (tr it p _) as [|y l IHl]; [reflexivity|];
             cbn in S |- *; apply andb_prop in S as [S1 S2];
             destruct y; try discriminate; destruct r; try discriminate; exact (IHl S2)]).
    cbn [ref_sb] in H. apply andb_prop in H as [Hr Hv].
    destruct (op_slot rs ob vb Hlay d dst_slot it Hr) as [E Ib].
    unfold wtr. cbn [stmt_trace lower_nvvm_op flat_map]. rewrite app_nil_r. split.
    + rewrite forallb_app. apply andb_true_intro. split.
      * apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy). unfold ref_okb, is_scx.
        apply orb_true_intro. left. unfold no_ar in Hv. exact (proj1 (forallb_forall _ _) Hv y Hy).
      * cbn [forallb]. rewrite andb_true_r. unfold ref_okb. apply orb_true_intro. right. unfold stage.
        apply nat_in_list_true_iff. rewrite E. unfold wstg.
        exact (in_map (fun b => base b + (it + d) mod 2) ob _ Ib).
    + unfold written. rewrite flat_map_app. rewrite E. cbn [flat_map st_bufs map]. rewrite app_nil_r.
      match goal with |- ?l ++ _ = _ => replace l with (@nil slot_id) end; [reflexivity|].
      clear. induction (map fst (smem_store_words w0 ws)) as [|y l IHl]; [reflexivity|exact IHl].
  - cbn [ref_sb] in H. apply andb_prop in H as [H1 H2]. destruct (IHa d it (p ++ [0]) H1) as [A1 W1].
    destruct (IHb d it (p ++ [1]) H2) as [A2 W2]. unfold wtr in *. cbn [stmt_trace st_bufs]. split.
    + rewrite forallb_app, A1, A2. reflexivity.
    + unfold written in *. rewrite flat_map_app, W1, W2, map_app. reflexivity.
Qed.
End Acts.

(** ** A tile's action list is a tile of the abstract program *)
Section Tiles.
Variable rs : ring_spec.
Variable ob : list nat.
Variable vb : nat.
Variable AR : list reg_id.
Hypothesis Hlay : lay_okb rs ob vb = true.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Notation tr := (wtr rs bo tc).

(** The paths of the parts of a tile and of a window body. *)
Definition qh (p : list nat) : list nat := (p ++ [0]) ++ [0].
Definition qs (p : list nat) : list nat := ((p ++ [0]) ++ [1]) ++ [0].
Definition ql (p : list nat) : list nat := ((p ++ [0]) ++ [1]) ++ [1].
Definition qe (p : list nat) : list nat := ((((p ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1].
Definition bi (q : list nat) : list nat := (q ++ [1]) ++ [0].
Definition bm (q : list nat) : list nat := (((q ++ [1]) ++ [1]) ++ [1]) ++ [0].
Definition br (q : list nat) : list nat := ((((((q ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [0].
Definition wm (p : list nat) : nat := Nat.max (tc (qs p)) 0.

(** The abstract tile of tile [i] (path [p]): the windows of the loop, then the peeled window [wm p]. *)
Definition mk_wt (p : list nat) (i : nat) (t : wktile) : wtile :=
  mk_wtile (tr 0 (qh p ++ [0]) (wt_pre t)) (S (wm p))
    (fun w => if Nat.ltb w (wm p) then tr w (bi (qs p ++ [w])) (ws_iss (wt_seg t))
              else if Nat.eqb w (wm p) then tr w (bi (ql p)) (wt_liss t) else [])
    (fun w => if Nat.ltb w (wm p) then tr w (bm (qs p ++ [w])) (ws_mid (wt_seg t))
              else if Nat.eqb w (wm p) then tr w (((ql p ++ [1]) ++ [1]) ++ [1]) (wt_lmid t) else [])
    (fun u => if Nat.eqb u 0 then tr 0 ((qh p ++ [1]) ++ [0]) (wt_r0 t)
              else if Nat.leb u (wm p) then tr (u - 1) (br (qs p ++ [u - 1])) (ws_ref (wt_seg t))
              else map (ActGenericWrite 0) (stage 2 (wstg rs ob) u))
    (tr i (qe p) (wt_epi t)).

Lemma body_tr : forall w q sg, tr w q (wseg_body sg) =
  [ActWgmmaFence 0] ++ tr w (bi q) (ws_iss sg) ++ [ActWgmmaCommit 0] ++ tr w (bm q) (ws_mid sg) ++
  [ActWgmmaWait 0 1; wbar] ++ tr w (br q) (ws_ref sg) ++ [wfen; wbar].
Proof. reflexivity. Qed.

Lemma head_tr : forall p t, tr 0 ((p ++ [0]) ++ [0]) (wt_head t) =
  tr 0 (qh p ++ [0]) (wt_pre t) ++ tr 0 ((qh p ++ [1]) ++ [0]) (wt_r0 t) ++ [wfen; wbar].
Proof. reflexivity. Qed.

Lemma last_tr : forall m p t, tr m (ql p) (wt_last t) =
  [ActWgmmaFence 0] ++ tr m (bi (ql p)) (wt_liss t) ++ [ActWgmmaCommit 0] ++ tr m (((ql p ++ [1]) ++ [1]) ++ [1]) (wt_lmid t).
Proof. reflexivity. Qed.

Lemma fin_tr : forall i p t, tr i (p ++ [1]) (wt_fin vb t) =
  [ActWgmmaWait 0 0; ActVoteStore 0 (wvs rs vb) 4 i false; wbar; ActVoteRead 0 (wvs rs vb) 4 i] ++ tr i (qe p) (wt_epi t).
Proof.
  intros i p t. unfold wtr, wt_fin. cbn [stmt_trace lower_nvvm_op flat_map map fst snd].
  rewrite !(vote_slot rs ob vb Hlay). reflexivity.
Qed.

Lemma wkt_trace_eq : forall p i t, wkt_trace rs vb bo tc p i t = wtile_acts (wvs rs vb) 2 (mk_wt p i t) i.
Proof.
  intros p i t. unfold wkt_trace, wsbt, wt_sblock. cbn [sb_trace fst snd].
  fold (qs p). fold (ql p). change (Nat.max (tc (qs p)) 0) with (wm p). unfold seg_trace.
  change (stmt_trace T128 bo tc (wcfg rs) [0] false) with (wtr rs bo tc).
  rewrite head_tr, last_tr, fin_tr. rewrite Nat.sub_0_r.
  unfold wtile_acts, pro_acts, fin_acts. cbn [wk_pre wk_nw wk_epi mk_wt].
  replace (Nat.min (2 - 1) (S (wm p))) with 1 by lia. rewrite (seq_S (wm p) 0), map_app, concat_app.
  assert (Seg : concat (map (fun w => tr w (qs p ++ [w]) (wseg_body (wt_seg t))) (seq 0 (wm p))) =
                concat (map (win_acts 2 (mk_wt p i t)) (seq 0 (wm p)))).
  { f_equal. apply map_ext_in. intros w Hw. apply in_seq in Hw. rewrite body_tr. unfold win_acts. cbn [mk_wt wk_iss wk_mid wk_ref wk_nw].
    replace (Nat.ltb (w) (wm p)) with true by (symmetry; apply Nat.ltb_lt; lia).
    replace (Nat.ltb (w + 2 - 1) (S (wm p))) with true by (symmetry; apply Nat.ltb_lt; lia).
    replace (w + 2 - 1) with (S w) by lia. cbn [Nat.eqb].
    replace (Nat.leb (S w) (wm p)) with true by (symmetry; apply Nat.leb_le; lia).
    replace (S w - 1) with w by lia. rewrite <- ?app_assoc. reflexivity. }
  assert (Last : win_acts 2 (mk_wt p i t) (wm p) =
                 [ActWgmmaFence 0] ++ tr (wm p) (bi (ql p)) (wt_liss t) ++ [ActWgmmaCommit 0] ++
                 tr (wm p) (((ql p ++ [1]) ++ [1]) ++ [1]) (wt_lmid t)).
  { unfold win_acts. cbn [mk_wt wk_iss wk_mid wk_nw]. rewrite Nat.ltb_irrefl, Nat.eqb_refl.
    replace (Nat.ltb (wm p + 2 - 1) (S (wm p))) with false by (symmetry; apply Nat.ltb_ge; lia). rewrite app_nil_r.
    rewrite <- ?app_assoc. reflexivity. }
  rewrite Seg. cbn [map concat seq]. rewrite ?Nat.add_0_l, Last. cbn [mk_wt wk_ref wk_pre Nat.eqb]. rewrite ?app_nil_r.
  rewrite <- ?app_assoc. reflexivity.
Qed.
End Tiles.

(** ** Checked tiles are tiles of the abstract program; the one-role theorem *)
Section Kernel.
Variable rs : ring_spec.
Variable ob : list nat.
Variable vb : nat.
Variable AR : list reg_id.
Hypothesis Hlay : lay_okb rs ob vb = true.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Notation tr := (wtr rs bo tc).
Notation base := (rs_slot_base rs).

Lemma st_bufs_in : forall s d b, ref_sb ob AR d s = true -> In b (st_bufs s) -> In b ob.
Proof.
  induction s as [pr|op|dd pt sl ww|v pt sl ww|nn|iv lo up st ia bb IH|pr a e t eo IHt IHe|c t eo IHt IHe|a bb IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d b H Hb; cbn [st_bufs] in Hb; try contradiction.
  - destruct op; cbn [st_bufs] in Hb; try contradiction. destruct Hb as [<-|[]].
    cbn [ref_sb] in H. apply andb_prop in H as [H _]. unfold op_ref_okb in H. apply andb_prop in H as [_ H].
    apply nat_in_list_true_iff. exact H.
  - cbn [ref_sb] in H. apply andb_prop in H as [H1 H2]. apply in_app_or in Hb as [Hb|Hb]; [exact (IHa d b H1 Hb)|exact (IHb d b H2 Hb)].
Qed.

Lemma ref_full : forall s d it p, ref_okb' ob AR d s = true ->
  forallb (ref_okb 2 (wstg rs ob) AR (it + d)) (tr it p s) = true /\ NoDup (written (tr it p s)) /\
  incl (stage 2 (wstg rs ob) (it + d)) (written (tr it p s)).
Proof.
  intros s d it p H. unfold ref_okb' in H. repeat rewrite andb_true_iff in H. destruct H as ((Hr & Hn) & Hc).
  destruct (ref_tr rs ob vb AR Hlay bo tc s d it p Hr) as [A W]. rewrite W. split; [exact A|]. split.
  - apply nodup_map_inj; [apply nodupb_NoDup'; exact Hn|]. intros x y Hx Hy E.
    refine (proj1 (base_inj rs ob vb Hlay x y _ _ (st_bufs_in s d x Hr Hx) (st_bufs_in s d y Hr Hy) _ _ E));
      apply Nat.mod_upper_bound; lia.
  - intros z Hz. unfold stage, wstg in Hz. apply in_map_iff in Hz as (b & <- & Hb).
    apply (in_map (fun b => base b + (it + d) mod 2)). apply nat_in_list_true_iff.
    exact (proj1 (forallb_forall _ _) Hc b Hb).
Qed.

Lemma written_writes : forall l, written (map (ActGenericWrite 0) l) = l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.

Lemma mk_wt_ok : forall p i t, wkt_okb ob AR t = true -> wtile_ok 2 (wstg rs ob) AR (mk_wt rs ob bo tc p i t).
Proof.
  intros p i t H. unfold wkt_okb in H. repeat rewrite andb_true_iff in H.
  destruct H as (((((((Hpre & Hr0) & Hiss) & Hmid) & Href) & Hliss) & Hlmid) & Hepi).
  refine (conj _ (conj _ (conj _ (conj _ _)))); cbn [mk_wt wk_pre wk_epi wk_iss wk_mid wk_ref].
  - (eapply (epi_tr rs ob); exact Hpre).
  - (eapply (epi_tr rs ob); exact Hepi).
  - intros w. destruct (Nat.ltb w (wm tc p)); [(eapply iss_tr; [exact Hlay|exact Hiss])|].
    destruct (Nat.eqb w (wm tc p)); [(eapply iss_tr; [exact Hlay|exact Hliss])|reflexivity].
  - intros w. destruct (Nat.ltb w (wm tc p)); [(eapply (scx_tr rs ob); exact Hmid)|].
    destruct (Nat.eqb w (wm tc p)); [(eapply (scx_tr rs ob); exact Hlmid)|reflexivity].
  - intros u. destruct (Nat.eqb u 0) eqn:E0.
    + apply Nat.eqb_eq in E0. subst u. exact (ref_full _ 0 0 _ Hr0).
    + apply Nat.eqb_neq in E0. destruct (Nat.leb u (wm tc p)).
      * pose proof (ref_full _ 1 (u - 1) (br (qs p ++ [u - 1])) Href) as R.
        replace (u - 1 + 1) with u in R by lia. exact R.
      * rewrite written_writes. split; [|split; [|intros z Hz; exact Hz]].
        -- apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (s & <- & Hs). unfold ref_okb.
           apply orb_true_intro. right. apply nat_in_list_true_iff. exact Hs.
        -- unfold stage. exact (proj1 (wstg_ok rs ob vb Hlay) (u mod 2) (Nat.mod_upper_bound u 2 ltac:(lia))).
Qed.

Lemma combine_seq_map : forall (F : wtile -> nat -> list epoch_action) (g : nat -> wtile) k a,
  concat (map (fun q => F (snd q) (fst q)) (combine (seq a k) (map g (seq a k)))) = concat (map (fun i => F (g i) i) (seq a k)).
Proof.
  intros F g k. induction k as [|k IH]; intros a; [reflexivity|]. cbn [seq map combine concat fst snd]. f_equal. apply IH.
Qed.

(** For every branch and trip-count oracle, a checked kernel's action list is its register setup, then the
    abstract program of its tiles. *)
Theorem wk_trace_prog : forall k, wk_okb rs ob vb AR k = true ->
  exists ts, Forall (wtile_ok 2 (wstg rs ob) AR) ts /\
    wk_trace rs vb bo tc k = tr 0 [0] (wk_init k) ++ wg_prog (wvs rs vb) 2 ts.
Proof.
  intros k H. unfold wk_okb in H. apply andb_prop in H as [H Ht]. apply andb_prop in H as [_ Hi].
  exists (map (fun i => mk_wt rs ob bo tc [1; i] i (wk_tile k)) (seq 0 (tc [1]))). split.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & _). exact (mk_wt_ok _ _ _ Ht).
  - unfold wk_trace, wg_prog. f_equal. rewrite length_map, length_seq, combine_seq_map. f_equal. apply map_ext.
    intros i. apply wkt_trace_eq. exact Hlay.
Qed.
End Kernel.

(** The one-role theorem of the kernel: for every branch and trip-count oracle, a checked kernel's action list is
    accepted by the epoch monitor in every schedule of its role, and is settled between the role's threads. *)
Theorem wk_one_role : forall rs ob vb AR k, wk_okb rs ob vb AR k = true -> forall bo tc,
  bridge_safe (wst0 (wn rs ob vb)) (solo (wk_trace rs vb bo tc k)) /\ thread_settled (wk_trace rs vb bo tc k).
Proof.
  intros rs ob vb AR k H bo tc. assert (Hlay : lay_okb rs ob vb = true).
  { unfold wk_okb in H. repeat rewrite andb_true_iff in H. tauto. }
  destruct (wk_trace_prog rs ob vb AR Hlay bo tc k H) as (ts & Hts & E). rewrite E.
  apply (wg_kernel_one_role (wn rs ob vb) (wvs rs vb) (wvs_lt rs ob vb) 2 (le_n 2) (wstg rs ob) AR (wstg_ok rs ob vb Hlay)).
  - unfold wk_okb in H. repeat rewrite andb_true_iff in H. eapply (sc_tr rs ob). tauto.
  - exact Hts.
Qed.

(** ** The kernel's program and gate *)
(** The printed kernel: the initialisation, then the persistent tile loop (its register bounds print as [%c0] and
    [%c1] in the validator view, as [tl_prog] of AsyncVxKernel.v); a tile is its schedule block, then its end. *)
Definition wk_prog (vb : nat) (k : wkernel) : async_mlir_stmt :=
  AsyncSeq (wk_init k)
    (AsyncFor (wk_tiv k) "%c0"%string (wk_tup k) "%c1"%string [] (AsyncSeq (sb_prog (wt_sblock (wk_tile k))) (wt_fin vb (wk_tile k)))).

(** The kernel's gate: the shape check and the extension's checks on [wk_prog]. *)
Definition wk_gate (rs : ring_spec) (threads : role_id -> nat) (uc : list string) (sig : list (string * string))
    (plan : smem_plan) (ob : list nat) (vb : nat) (AR : list reg_id) (k : wkernel) : bool :=
  wk_okb rs ob vb AR k && vk_ext_okb rs threads uc sig plan (wk_prog vb k).

Theorem wk_gate_one_role : forall rs threads uc sig plan ob vb AR k, wk_gate rs threads uc sig plan ob vb AR k = true ->
  forall bo tc, bridge_safe (wst0 (wn rs ob vb)) (solo (wk_trace rs vb bo tc k)) /\ thread_settled (wk_trace rs vb bo tc k).
Proof.
  intros rs threads uc sig plan ob vb AR k H. apply andb_prop in H as [H _]. exact (wk_one_role rs ob vb AR k H).
Qed.
