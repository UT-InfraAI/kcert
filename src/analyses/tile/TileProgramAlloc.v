(** * Hardened Inductive Verified Scratchpad Allocators over [TileKernelIR].

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides O(|body|) path-sound inductive scratchpad allocators with full
    branch-join compatibility and loop-invariant verification (zero trip-count
    unrolling, supporting symbolic and arbitrarily large loops):
    1. **Trainium 64B-Aligned 2D SBUF & 8-Bank PSUM Allocator**
       ([allocate_trn_tile_program]):
       - First-fit 64B-aligned [sbuf_f_byte_start] placement across live SBUF
         tiles with exact [sbuf_f_byte_len = tile_dims_prod f_dims *
         tile_dtype_bytes dt], unique placement per [tid], and immediate reuse
         on [TsFreeTile].
       - **Path-sound [TsIf] checking**: checks both [then_b] and [else_b]
         from the SAME entry lifecycle state [life0] (threading placements for
         global [tid] uniqueness) and requires [trn_life_compatb life_tb life_eb = true]
         (identical live SBUF [(id, rect)] layout and PSUM occupancy mask across
         banks [0..7]).
       - **Path-sound [TsFor] checking**: specializes [TamOnLoopIv iv] for
         iteration 0 ([lo = 0 => TamOverwrite], [lo > 0 => TamAccum]) and
         iterations [>= 1] ([TamAccum]), checks iteration 0 from [life0] -> [life1],
         checks iteration [>= 1] from [life1] -> [life2] with
         [trn_life_compatb life1 life2 = true], and enforces zero-trip safety
         ([loop_guaranteed_nonemptyb lo hi step || trn_life_compatb life0 life1 = true]).
       - **All-paths soundness theorem** ([allocate_trn_tile_program_sound]):
         proves via [trn_all_paths_stmts] that for EVERY concrete choice of
         branch booleans and EVERY concrete loop trip count consistent with
         [(lo, hi, step)], every step succeeds, [trn_lifecycle_inv] holds at
         every step (valid, 64B-aligned, pairwise disjoint live SBUF rects;
         all ports legal), and all 8 PSUM banks are [PsumEmpty] at exit.
       - **Forward compatibility** ([allocate_trn_tile_program_ncv2_to_ncv3])
         and **physical disjointness** ([allocate_trn_disjoint_live_tiles]).
    2. **TPU Monotonic 4096B-Aligned VMEM & 8-Semaphore DMA Allocator**
       ([allocate_tpu_tile_program]):
       - Enforces top-level-only [TsAllocTile], 1D/2D shapes, MXU geometry
         within [tpu_mxu_dim gen], monotonic 4096B-aligned bump allocation,
         and **loop-invariant [TsFor] checking** (every iteration starts and
         ends with all 8 DMA semaphores [DmaIdle] and identical live VMEM
         [(id, buf)] entries, with conservative zeroing across possibly-empty loops).
       - **All-paths soundness** ([allocate_tpu_tile_program_sound]),
         **forward compatibility** ([allocate_tpu_tile_program_v5e_to_v6e]),
         and **physical disjointness** ([allocate_tpu_disjoint_live_tiles]).
    3. **Unified Target-Dispatched Allocator** ([allocate_tile_program] and
       [allocate_tile_program_sound]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory Trn2ExtensionsTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc
  TileKernelIR AtomicTileSemantics.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Concrete Placement Types & Generic Map/List Lemmas *)

Definition trn_tile_placement : Type := list (nat * trn_sbuf_rect).
Definition tpu_tile_placement : Type := list (nat * tpu_vmem_buf).

Inductive tile_program_placement : Type :=
| PlTrn (pl : trn_tile_placement)
| PlTpu (pl : tpu_tile_placement).

Fixpoint lookup_tid_assoc {A : Type} (pl : list (nat * A)) (tid : nat) : option A :=
  match pl with
  | [] => None
  | (i, v) :: rest => if Nat.eqb i tid then Some v else lookup_tid_assoc rest tid
  end.

Definition lookup_trn_placement (pl : trn_tile_placement) (tid : nat)
    : option trn_sbuf_rect :=
  lookup_tid_assoc pl tid.

Definition lookup_tpu_placement (pl : tpu_tile_placement) (tid : nat)
    : option tpu_vmem_buf :=
  lookup_tid_assoc pl tid.

Local Lemma lookup_tid_assoc_none_not_in : forall {A : Type} (pl : list (nat * A)) tid,
  lookup_tid_assoc pl tid = None ->
  ~ In tid (map fst pl).
Proof.
  intros A pl tid.
  induction pl as [|[i v] rest IH]; cbn; intro H; [tauto|].
  destruct (Nat.eqb_spec i tid) as [->|Hne]; [discriminate|].
  intros [Heq | Hin]; [congruence | exact (IH H Hin)].
Qed.

Local Lemma lookup_tid_assoc_some_in : forall {A : Type} (pl : list (nat * A)) tid v,
  lookup_tid_assoc pl tid = Some v ->
  In (tid, v) pl.
Proof.
  intros A pl tid v.
  induction pl as [|[i x] rest IH]; cbn; intro H; [discriminate|].
  destruct (Nat.eqb_spec i tid) as [->|Hne].
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Local Lemma in_nodup_lookup_tid_assoc : forall {A : Type} (pl : list (nat * A)) tid v,
  NoDup (map fst pl) ->
  In (tid, v) pl ->
  lookup_tid_assoc pl tid = Some v.
Proof.
  intros A pl tid v Hnd Hin.
  induction pl as [|[i x] rest IH]; [inversion Hin|].
  cbn in Hnd. inversion Hnd as [|? ? Hnotin Hnd']; subst.
  cbn. destruct (Nat.eqb_spec i tid) as [->|Hne].
  - destruct Hin as [Heq | Hin].
    + injection Heq as ->. reflexivity.
    + exfalso. apply Hnotin. change tid with (fst (tid, v)). apply in_map. exact Hin.
  - destruct Hin as [Heq | Hin].
    + injection Heq as Heq _. congruence.
    + exact (IH Hnd' Hin).
Qed.

Local Lemma lookup_tid_assoc_extends : forall {A : Type} (pl1 pl2 : list (nat * A)) tid v,
  NoDup (map fst pl2) ->
  (forall x, In x pl1 -> In x pl2) ->
  lookup_tid_assoc pl1 tid = Some v ->
  lookup_tid_assoc pl2 tid = Some v.
Proof.
  intros A pl1 pl2 tid v Hnd Hsub Hlk.
  apply in_nodup_lookup_tid_assoc; [exact Hnd|].
  apply Hsub. apply lookup_tid_assoc_some_in. exact Hlk.
Qed.

Local Lemma nodup_map_fst_rev : forall {A : Type} (pl : list (nat * A)),
  NoDup (map fst pl) ->
  NoDup (map fst (rev pl)).
Proof.
  intros A pl Hnd.
  rewrite map_rev. apply NoDup_rev. exact Hnd.
Qed.

Local Lemma ForallOrdPairs_app : forall {A : Type} (R : A -> A -> Prop) l1 l2,
  ForallOrdPairs R l1 ->
  ForallOrdPairs R l2 ->
  (forall x y, In x l1 -> In y l2 -> R x y) ->
  ForallOrdPairs R (l1 ++ l2).
Proof.
  intros A R l1 l2 H1 H2 Hcross.
  induction H1 as [|a rest Hall Hord IH]; cbn; [exact H2|].
  constructor.
  - apply Forall_app. split; [exact Hall|].
    apply Forall_forall. intros y Hy.
    apply Hcross; [left; reflexivity | exact Hy].
  - apply IH. intros x y Hx Hy. apply Hcross; [right; exact Hx | exact Hy].
Qed.

Local Lemma ForallOrdPairs_rev_sym : forall {A : Type} (R : A -> A -> Prop) l,
  (forall x y, R x y -> R y x) ->
  ForallOrdPairs R l ->
  ForallOrdPairs R (rev l).
Proof.
  intros A R l Hsym Hord.
  induction Hord as [|a rest Hall Hord IH]; cbn; [constructor|].
  apply ForallOrdPairs_app; [exact IH | constructor; constructor |].
  intros x y Hx Hy.
  cbn in Hy. destruct Hy as [<- | []].
  apply in_rev in Hx.
  apply Hsym. rewrite Forall_forall in Hall. exact (Hall x Hx).
Qed.

Local Lemma ForallOrdPairs_in_distinct : forall {A : Type} (R : A -> A -> Prop) l x y,
  (forall a b, R a b -> R b a) ->
  ForallOrdPairs R l ->
  In x l ->
  In y l ->
  x <> y ->
  R x y.
Proof.
  intros A R l x y Hsym Hord.
  induction Hord as [|a rest Hall Hord IH]; intros Hx Hy Hne; [inversion Hx|].
  destruct Hx as [<- | Hx], Hy as [<- | Hy].
  - contradiction.
  - rewrite Forall_forall in Hall. exact (Hall y Hy).
  - rewrite Forall_forall in Hall. apply Hsym. exact (Hall x Hx).
  - exact (IH Hx Hy Hne).
Qed.

Local Lemma trn_lifecycle_run_app : forall gen limit ops1 ops2 st,
  trn_lifecycle_run gen limit st (ops1 ++ ops2) =
  match trn_lifecycle_run gen limit st ops1 with
  | Some st1 => trn_lifecycle_run gen limit st1 ops2
  | None => None
  end.
Proof.
  intros gen limit ops1.
  induction ops1 as [|op rest IH]; intros ops2 st; cbn; [reflexivity|].
  destruct (trn_lifecycle_stepb gen limit st op) as [st1|]; [apply IH | reflexivity].
Qed.

Local Lemma tpu_dma_run_app : forall limit ops1 ops2 st,
  tpu_dma_run limit st (ops1 ++ ops2) =
  match tpu_dma_run limit st ops1 with
  | Some st1 => tpu_dma_run limit st1 ops2
  | None => None
  end.
Proof.
  intros limit ops1.
  induction ops1 as [|op rest IH]; intros ops2 st; cbn; [reflexivity|].
  destruct (tpu_dma_stepb limit st op) as [st1|]; [apply IH | reflexivity].
Qed.

(** ** 2. Shared Loop Non-Emptiness and Loop-IV Mode Helpers *)

Definition loop_guaranteed_nonemptyb (lo hi step : tix_expr) : bool :=
  match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
  | Some l, Some h, Some s => (0 <? s) && (l <? h)
  | _, _, _ => false
  end.

Definition tix_consistent_with (e : tix_expr) (v : Z) : Prop :=
  match tix_eval_const e with
  | Some c => v = c
  | None => True
  end.

Lemma loop_guaranteed_nonemptyb_trip_pos : forall lo hi step l h s,
  loop_guaranteed_nonemptyb lo hi step = true ->
  tix_consistent_with lo l ->
  tix_consistent_with hi h ->
  tix_consistent_with step s ->
  (1 <= tile_for_trip_count l h s)%nat.
Proof.
  intros lo hi step l h s Hne Hlo Hhi Hstep.
  unfold loop_guaranteed_nonemptyb, tix_consistent_with in *.
  destruct (tix_eval_const lo) as [l0|]; [|discriminate].
  destruct (tix_eval_const hi) as [h0|]; [|discriminate].
  destruct (tix_eval_const step) as [s0|]; [|discriminate].
  subst l h s.
  apply Bool.andb_true_iff in Hne as [Hs Hlh].
  apply Z.ltb_lt in Hs, Hlh.
  unfold tile_for_trip_count.
  destruct (h0 <=? l0) eqn:Hle; [apply Z.leb_le in Hle; lia|].
  assert (Hq : 1 <= (h0 - l0 + s0 - 1) / s0)
    by (apply Z.div_le_lower_bound; lia).
  lia.
Qed.

Fixpoint tile_stmt_uses_acc_iv (iv : string) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: r => tile_stmt_uses_acc_iv iv s || any r
    end in
  match st with
  | TsContraction _ _ _ _ _ _ _ _ (TamOnLoopIv v) _ => String.eqb v iv
  | TsFor iv' _ _ _ _ body => if String.eqb iv' iv then false else any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition tile_stmts_uses_acc_iv (iv : string) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_uses_acc_iv iv) stmts.

Fixpoint lookup_iv_mode (modes : list (string * bool)) (iv : string) : option bool :=
  match modes with
  | [] => None
  | (v, acc) :: rest => if String.eqb v iv then Some acc else lookup_iv_mode rest iv
  end.

Definition remove_iv_mode (iv : string) (modes : list (string * bool))
    : list (string * bool) :=
  filter (fun p => negb (String.eqb (fst p) iv)) modes.

Lemma lookup_iv_mode_remove : forall iv modes v,
  lookup_iv_mode (remove_iv_mode iv modes) v =
  if String.eqb v iv then None else lookup_iv_mode modes v.
Proof.
  intros iv modes v. unfold remove_iv_mode.
  induction modes as [|[u b] rest IH]; cbn; [destruct (String.eqb v iv); reflexivity|].
  destruct (String.eqb_spec u iv) as [->|Hne]; cbn.
  - rewrite IH. destruct (String.eqb_spec iv v) as [<-|Hne2].
    + rewrite String.eqb_refl. reflexivity.
    + destruct (String.eqb_spec v iv); [congruence | reflexivity].
  - destruct (String.eqb_spec u v) as [->|Hne2].
    + destruct (String.eqb_spec v iv); [congruence | reflexivity].
    + exact IH.
Qed.

Definition loop_iv_modes_pair (modes : list (string * bool)) (iv : string)
    (lo : tix_expr) (body : list tile_stmt)
    : option (list (string * bool) * list (string * bool)) :=
  match lookup_iv_mode modes iv with
  | Some _ => None
  | None =>
      if tile_stmts_uses_acc_iv iv body then
        match tix_eval_const lo with
        | Some l =>
            if Z.eqb l 0 then
              Some ((iv, false) :: modes, (iv, true) :: modes)
            else if 0 <? l then
              Some ((iv, true) :: modes, (iv, true) :: modes)
            else None
        | None => None
        end
      else
        Some (modes, modes)
  end.

(** ** 2b. Buffer & Parameter Name Uniqueness Validation *)

Definition string_inb (s : string) (xs : list string) : bool :=
  existsb (String.eqb s) xs.

Lemma string_inb_iff : forall s xs,
  string_inb s xs = true <-> In s xs.
Proof.
  intros s xs. unfold string_inb. rewrite existsb_exists.
  split.
  - intros [x [Hin Heq]]. apply String.eqb_eq in Heq. subst. exact Hin.
  - intro Hin. exists s. split; [exact Hin | apply String.eqb_refl].
Qed.

Fixpoint string_nodupb (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (string_inb x rest) && string_nodupb rest
  end.

Lemma string_nodupb_sound : forall xs,
  string_nodupb xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; cbn; intro H; [constructor|].
  apply Bool.andb_true_iff in H as [Hnot Hrest].
  constructor; [|exact (IH Hrest)].
  intro Hin. apply string_inb_iff in Hin. rewrite Hin in Hnot. discriminate.
Qed.

Fixpoint tile_stmt_alloc_names (st : tile_stmt) {struct st} : list string :=
  let fix go (xs : list tile_stmt) {struct xs} : list string :=
    match xs with
    | [] => []
    | s :: rest => tile_stmt_alloc_names s ++ go rest
    end in
  match st with
  | TsAllocTile _ nm _ _ _ _ => [nm]
  | TsAllocAccum _ nm _ _ => [nm]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition tile_stmts_alloc_names (stmts : list tile_stmt) : list string :=
  flat_map tile_stmt_alloc_names stmts.

Definition tp_alloc_names_unique_okb (tp : tile_program) : bool :=
  let alloc_nms := tile_stmts_alloc_names (tp_body tp) in
  let hbm_nms := map thd_name (tp_hbm_decls tp) in
  let param_nms := tp_param_names tp in
  string_nodupb param_nms &&
  string_nodupb hbm_nms &&
  string_nodupb alloc_nms &&
  forallb (fun nm => negb (string_inb nm param_nms) && negb (string_inb nm hbm_nms)) alloc_nms.

Definition tp_buffer_names_unique_prop (tp : tile_program) : Prop :=
  let alloc_nms := tile_stmts_alloc_names (tp_body tp) in
  let hbm_nms := map thd_name (tp_hbm_decls tp) in
  let param_nms := tp_param_names tp in
  NoDup param_nms /\
  NoDup hbm_nms /\
  NoDup alloc_nms /\
  NoDup (hbm_nms ++ alloc_nms) /\
  NoDup (param_nms ++ alloc_nms) /\
  (forall nm, In nm alloc_nms -> ~ In nm param_nms /\ ~ In nm hbm_nms).

Local Lemma NoDup_app_disjoint : forall (A : Type) (l1 l2 : list A),
  NoDup l1 ->
  NoDup l2 ->
  (forall x, In x l2 -> ~ In x l1) ->
  NoDup (l1 ++ l2).
Proof.
  intros A l1 l2 H1 H2 Hdisj.
  induction H1 as [|x xs Hx Hxs IH]; cbn; [exact H2|].
  constructor.
  - rewrite in_app_iff. intros [Hin | Hin]; [exact (Hx Hin)|].
    exact (Hdisj x Hin (or_introl eq_refl)).
  - apply IH. intros y Hy Hin. exact (Hdisj y Hy (or_intror Hin)).
Qed.

Theorem tp_alloc_names_unique_okb_sound : forall tp,
  tp_alloc_names_unique_okb tp = true ->
  tp_buffer_names_unique_prop tp.
Proof.
  intros tp H. unfold tp_alloc_names_unique_okb in H.
  repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[Hp Hh] Ha] Hdisj].
  apply string_nodupb_sound in Hp.
  apply string_nodupb_sound in Hh.
  apply string_nodupb_sound in Ha.
  assert (Hdisj' : forall nm,
            In nm (tile_stmts_alloc_names (tp_body tp)) ->
            ~ In nm (tp_param_names tp) /\ ~ In nm (map thd_name (tp_hbm_decls tp))).
  { rewrite forallb_forall in Hdisj.
    intros nm Hin. specialize (Hdisj nm Hin).
    apply Bool.andb_true_iff in Hdisj as [Hnp Hnh].
    split; intro Hc; apply string_inb_iff in Hc;
      [rewrite Hc in Hnp | rewrite Hc in Hnh]; discriminate. }
  unfold tp_buffer_names_unique_prop.
  split; [exact Hp|].
  split; [exact Hh|].
  split; [exact Ha|].
  split; [apply NoDup_app_disjoint; [exact Hh | exact Ha | intros nm Hin; exact (proj2 (Hdisj' nm Hin))]|].
  split; [apply NoDup_app_disjoint; [exact Hp | exact Ha | intros nm Hin; exact (proj1 (Hdisj' nm Hin))]|].
  exact Hdisj'.
Qed.

(** ** 3. Trainium Lifecycle Compatibility Relation & Step Preservation *)

Definition trn_psum_occupiedb (s : trn_psum_bank_state) : bool :=
  match s with
  | PsumEmpty => false
  | PsumValid _ => true
  end.

Definition trn_sbuf_rect_eqb (r1 r2 : trn_sbuf_rect) : bool :=
  Z.eqb (sbuf_p_start r1) (sbuf_p_start r2) &&
  Z.eqb (sbuf_p_len r1) (sbuf_p_len r2) &&
  Z.eqb (sbuf_f_byte_start r1) (sbuf_f_byte_start r2) &&
  Z.eqb (sbuf_f_byte_len r1) (sbuf_f_byte_len r2).

Lemma trn_sbuf_rect_eqb_eq : forall r1 r2,
  trn_sbuf_rect_eqb r1 r2 = true <-> r1 = r2.
Proof.
  intros [p1 pl1 f1 fl1] [p2 pl2 f2 fl2].
  unfold trn_sbuf_rect_eqb. cbn.
  repeat rewrite Bool.andb_true_iff. repeat rewrite Z.eqb_eq.
  split; [intros [[[-> ->] ->] ->]; reflexivity | intro H; inversion H; auto].
Qed.

Definition sbuf_live_rects (live : list (nat * trn_sbuf_rect * bool))
    : list (nat * trn_sbuf_rect) :=
  map (fun e => match e with (i, r, _) => (i, r) end) live.

Fixpoint sbuf_live_rects_eqb (l1 l2 : list (nat * trn_sbuf_rect * bool)) : bool :=
  match l1, l2 with
  | [], [] => true
  | (i1, r1, _) :: t1, (i2, r2, _) :: t2 =>
      Nat.eqb i1 i2 && trn_sbuf_rect_eqb r1 r2 && sbuf_live_rects_eqb t1 t2
  | _, _ => false
  end.

Lemma sbuf_live_rects_eqb_spec : forall l1 l2,
  sbuf_live_rects_eqb l1 l2 = true <-> sbuf_live_rects l1 = sbuf_live_rects l2.
Proof.
  unfold sbuf_live_rects.
  induction l1 as [|[[i1 r1] z1] t1 IH]; destruct l2 as [|[[i2 r2] z2] t2]; cbn;
    split; intro H; try reflexivity; try discriminate.
  - apply Bool.andb_true_iff in H as [Hhd Htl].
    apply Bool.andb_true_iff in Hhd as [Hi Hr].
    apply Nat.eqb_eq in Hi. apply trn_sbuf_rect_eqb_eq in Hr.
    apply IH in Htl. subst. rewrite Htl. reflexivity.
  - injection H as -> -> Htl.
    rewrite Nat.eqb_refl, (proj2 (trn_sbuf_rect_eqb_eq r2 r2) eq_refl).
    apply IH. exact Htl.
Qed.

Definition trn_psum_bank_ids : list Z := [0; 1; 2; 3; 4; 5; 6; 7].

Definition trn_psum_mask_eqb (b1 b2 : Z -> trn_psum_bank_state) : bool :=
  forallb (fun b => Bool.eqb (trn_psum_occupiedb (b1 b)) (trn_psum_occupiedb (b2 b)))
    trn_psum_bank_ids.

Definition trn_life_compatb (st1 st2 : trn_lifecycle_state) : bool :=
  sbuf_live_rects_eqb (tls_sbuf_live st1) (tls_sbuf_live st2) &&
  trn_psum_mask_eqb (tls_psum_banks st1) (tls_psum_banks st2).

Lemma trn_life_compatb_spec : forall st1 st2,
  trn_life_compatb st1 st2 = true <->
  (sbuf_live_rects (tls_sbuf_live st1) = sbuf_live_rects (tls_sbuf_live st2) /\
   forall b, trn_psum_bank_validb b = true ->
     trn_psum_occupiedb (tls_psum_banks st1 b) =
     trn_psum_occupiedb (tls_psum_banks st2 b)).
Proof.
  intros st1 st2. unfold trn_life_compatb, trn_psum_mask_eqb.
  rewrite Bool.andb_true_iff, sbuf_live_rects_eqb_spec, forallb_forall.
  split; intros [Hl Hp]; split; try exact Hl.
  - intros b Hb.
    unfold trn_psum_bank_validb, trn_psum_banks in Hb.
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Hb.
    assert (Hin : In b trn_psum_bank_ids) by (cbn; lia).
    apply eqb_prop. exact (Hp b Hin).
  - intros b Hin. apply eqb_true_iff. apply Hp.
    unfold trn_psum_bank_validb, trn_psum_banks.
    cbn in Hin. destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; reflexivity.
Qed.

Lemma trn_life_compatb_refl : forall st, trn_life_compatb st st = true.
Proof.
  intro st. apply trn_life_compatb_spec. split; auto.
Qed.

Lemma trn_life_compatb_sym : forall st1 st2,
  trn_life_compatb st1 st2 = true -> trn_life_compatb st2 st1 = true.
Proof.
  intros st1 st2 H. apply trn_life_compatb_spec in H as [Hl Hp].
  apply trn_life_compatb_spec. split; [symmetry; exact Hl | intros b Hb; symmetry; auto].
Qed.

Lemma trn_life_compatb_trans : forall st1 st2 st3,
  trn_life_compatb st1 st2 = true ->
  trn_life_compatb st2 st3 = true ->
  trn_life_compatb st1 st3 = true.
Proof.
  intros st1 st2 st3 H12 H23.
  apply trn_life_compatb_spec in H12 as [Hl12 Hp12].
  apply trn_life_compatb_spec in H23 as [Hl23 Hp23].
  apply trn_life_compatb_spec. split; [congruence | intros b Hb; rewrite Hp12; auto].
Qed.

Local Lemma sbuf_id_liveb_rects : forall id l1 l2,
  sbuf_live_rects l1 = sbuf_live_rects l2 ->
  sbuf_id_liveb id l1 = sbuf_id_liveb id l2.
Proof.
  intros id l1. unfold sbuf_live_rects, sbuf_id_liveb.
  induction l1 as [|[[i1 r1] z1] t1 IH]; destruct l2 as [|[[i2 r2] z2] t2];
    cbn; intro H; try reflexivity; try discriminate.
  injection H as -> -> Htl. rewrite (IH t2 Htl). reflexivity.
Qed.

Local Lemma sbuf_disjoint_allb_rects : forall r l1 l2,
  sbuf_live_rects l1 = sbuf_live_rects l2 ->
  sbuf_disjoint_allb r l1 = sbuf_disjoint_allb r l2.
Proof.
  intros r l1. unfold sbuf_live_rects, sbuf_disjoint_allb.
  induction l1 as [|[[i1 r1] z1] t1 IH]; destruct l2 as [|[[i2 r2] z2] t2];
    cbn; intro H; try reflexivity; try discriminate.
  injection H as -> -> Htl. rewrite (IH t2 Htl). reflexivity.
Qed.

Local Lemma sbuf_live_rects_mark_zeroed : forall id l,
  sbuf_live_rects (sbuf_mark_zeroed id l) = sbuf_live_rects l.
Proof.
  intros id l. unfold sbuf_live_rects, sbuf_mark_zeroed.
  induction l as [|[[i r] z] t IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma sbuf_live_rects_remove_id : forall id l1 l2,
  sbuf_live_rects l1 = sbuf_live_rects l2 ->
  sbuf_live_rects (sbuf_remove_id id l1) = sbuf_live_rects (sbuf_remove_id id l2).
Proof.
  intros id l1. unfold sbuf_live_rects, sbuf_remove_id.
  induction l1 as [|[[i1 r1] z1] t1 IH]; destruct l2 as [|[[i2 r2] z2] t2];
    cbn; intro H; try reflexivity; try discriminate.
  injection H as -> -> Htl.
  destruct (negb (Nat.eqb i2 id)); cbn; [f_equal |]; apply IH; exact Htl.
Qed.

Lemma trn_lifecycle_stepb_compat : forall gen limit op st1 st2 st1',
  trn_life_compatb st1 st2 = true ->
  trn_lifecycle_stepb gen limit st1 op = Some st1' ->
  exists st2',
    trn_lifecycle_stepb gen limit st2 op = Some st2' /\
    trn_life_compatb st1' st2' = true.
Proof.
  intros gen limit op st1 st2 st1' Hc Hstep.
  apply trn_life_compatb_spec in Hc as [Hl Hp].
  destruct op as [id r zeroed | id | id | b | b | b eng pop]; cbn in Hstep |- *.
  - rewrite <- (sbuf_id_liveb_rects id _ _ Hl), <- (sbuf_disjoint_allb_rects r _ _ Hl).
    destruct (trn_sbuf_rect_validb limit r && negb (sbuf_id_liveb id (tls_sbuf_live st1)) &&
              sbuf_disjoint_allb r (tls_sbuf_live st1)); [|discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    apply trn_life_compatb_spec. split; cbn; [f_equal; exact Hl | exact Hp].
  - rewrite <- (sbuf_id_liveb_rects id _ _ Hl).
    destruct (sbuf_id_liveb id (tls_sbuf_live st1)); [|discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    apply trn_life_compatb_spec. split; cbn;
      [rewrite !sbuf_live_rects_mark_zeroed; exact Hl | exact Hp].
  - rewrite <- (sbuf_id_liveb_rects id _ _ Hl).
    destruct (sbuf_id_liveb id (tls_sbuf_live st1)); [|discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    apply trn_life_compatb_spec. split; cbn;
      [apply sbuf_live_rects_remove_id; exact Hl | exact Hp].
  - destruct (trn_psum_bank_validb b) eqn:Hb; [|discriminate].
    specialize (Hp b Hb) as Hpb.
    destruct (tls_psum_banks st1 b) eqn:Eb1; [|discriminate].
    destruct (tls_psum_banks st2 b) eqn:Eb2; [|cbn in Hpb; discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    apply trn_life_compatb_spec. split; cbn; [exact Hl|].
    intros b' Hb'. unfold psum_bank_update.
    destruct (Z.eqb b' b); [reflexivity | apply Hp; exact Hb'].
  - destruct (trn_psum_bank_validb b) eqn:Hb; [|discriminate].
    specialize (Hp b Hb) as Hpb.
    destruct (tls_psum_banks st1 b) as [|k1] eqn:Eb1; [discriminate|].
    destruct (tls_psum_banks st2 b) as [|k2] eqn:Eb2; [cbn in Hpb; discriminate|].
    injection Hstep as <-. eexists. split; [reflexivity|].
    apply trn_life_compatb_spec. split; cbn; [exact Hl|].
    intros b' Hb'. unfold psum_bank_update.
    destruct (Z.eqb b' b); [reflexivity | apply Hp; exact Hb'].
  - destruct (trn_psum_bank_validb b) eqn:Hb;
    destruct (trn_op_reads_psumb pop) eqn:Hr;
    destruct (trn_port_legalb gen eng pop) eqn:Hp2;
      cbn [andb] in Hstep |- *; try discriminate.
    specialize (Hp b Hb) as Hpb.
    destruct (tls_psum_banks st1 b) as [|k1] eqn:Eb1; [discriminate|].
    destruct (tls_psum_banks st2 b) as [|k2] eqn:Eb2; [cbn in Hpb; discriminate|].
    injection Hstep as <-. eexists. split; [reflexivity|].
    apply trn_life_compatb_spec. split; cbn; [exact Hl|].
    intros b' Hb'. unfold psum_bank_update.
    destruct (Z.eqb b' b); [reflexivity | apply Hp; exact Hb'].
Qed.

Lemma trn_lifecycle_run_compat : forall gen limit ops st1 st2 st1',
  trn_life_compatb st1 st2 = true ->
  trn_lifecycle_run gen limit st1 ops = Some st1' ->
  exists st2',
    trn_lifecycle_run gen limit st2 ops = Some st2' /\
    trn_life_compatb st1' st2' = true.
Proof.
  intros gen limit ops.
  induction ops as [|op rest IH]; intros st1 st2 st1' Hc Hrun; cbn in Hrun |- *.
  - injection Hrun as <-. exists st2. split; [reflexivity | exact Hc].
  - destruct (trn_lifecycle_stepb gen limit st1 op) as [m1|] eqn:Hs1; [|discriminate].
    destruct (trn_lifecycle_stepb_compat gen limit op st1 st2 m1 Hc Hs1) as [m2 [Hs2 Hcm]].
    rewrite Hs2. exact (IH m1 m2 st1' Hcm Hrun).
Qed.

Lemma trn_psum_all_emptyb_compat : forall st1 st2,
  trn_life_compatb st1 st2 = true ->
  trn_psum_all_emptyb (tls_psum_banks st1) =
  trn_psum_all_emptyb (tls_psum_banks st2).
Proof.
  intros st1 st2 Hc.
  apply trn_life_compatb_spec in Hc as [_ Hp].
  unfold trn_psum_all_emptyb.
  assert (Hext : forall bs,
    Forall (fun b => trn_psum_bank_validb b = true) bs ->
    forallb (fun b => match tls_psum_banks st1 b with PsumEmpty => true | _ => false end) bs =
    forallb (fun b => match tls_psum_banks st2 b with PsumEmpty => true | _ => false end) bs).
  { induction bs as [|b r IH]; intro Hfa; cbn; [reflexivity|].
    inversion Hfa as [|? ? Hb Hr]; subst.
    specialize (Hp b Hb).
    rewrite (IH Hr).
    destruct (tls_psum_banks st1 b), (tls_psum_banks st2 b); cbn in Hp;
      try discriminate; reflexivity. }
  apply Hext. repeat constructor.
Qed.

(** ** 4. Trainium 64B-Aligned Path-Sound SBUF & PSUM Allocator *)

Definition align64_z (n : Z) : Z :=
  if n <=? 0 then 0
  else ((n + 63) / 64) * 64.

Lemma align64_z_mod : forall n,
  Z.modulo (align64_z n) 64 = 0.
Proof.
  intro n. unfold align64_z.
  destruct (n <=? 0); [reflexivity | apply Z.mod_mul; lia].
Qed.

Lemma align64_z_ge : forall n,
  0 <= n -> n <= align64_z n.
Proof.
  intro n. unfold align64_z.
  destruct (n <=? 0) eqn:Hle; intro Hnn.
  - apply Z.leb_le in Hle. lia.
  - apply Z.leb_gt in Hle.
    pose proof (Z.div_mod (n + 63) 64 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (n + 63) 64 ltac:(lia)) as Hmb.
    lia.
Qed.

Definition trn_first_fit_aligned64 (limit p_len f_len : Z)
    (live : list (nat * trn_sbuf_rect * bool)) : option Z :=
  let live_rects := sbuf_live_rects live in
  let cands :=
    0 :: map (fun entry =>
                match entry with
                | (_, r, _) => align64_z (sbuf_f_byte_start r + sbuf_f_byte_len r)
                end) live in
  first_fit_fold (trn_candidate_fits p_len f_len live_rects) limit cands.

Local Lemma first_fit_fold_some_in_and_fits :
  forall (fits : Z -> Z -> bool) lim cands r,
    first_fit_fold fits lim cands = Some r ->
    In r cands /\ fits lim r = true.
Proof.
  intros fits lim cands r H.
  unfold first_fit_fold in H.
  assert (Hacc : forall xs b x,
            fold_left (first_fit_step fits lim) xs (Some b) = Some x ->
            x = b \/ (In x xs /\ fits lim x = true)).
  { intros xs. induction xs as [|c rest IH]; intros b x Hx; cbn in Hx.
    - injection Hx as <-. left. reflexivity.
    - unfold first_fit_step in Hx.
      destruct (fits lim c) eqn:Hc.
      + apply IH in Hx as [Heq | [Hin Hfit]].
        * destruct (Z.le_gt_cases b c);
            [left; lia | right; split; [left; lia | replace x with c by lia; exact Hc]].
        * right. split; [right; exact Hin | exact Hfit].
      + apply IH in Hx as [Heq | [Hin Hfit]];
          [left; exact Heq | right; split; [right; exact Hin | exact Hfit]]. }
  induction cands as [|c rest IH]; cbn in H; [discriminate|].
  unfold first_fit_step in H.
  destruct (fits lim c) eqn:Hc.
  - apply Hacc in H as [Heq | [Hin Hfit]].
    + subst r. split; [left; reflexivity | exact Hc].
    + split; [right; exact Hin | exact Hfit].
  - apply IH in H as [Hin Hfit].
    split; [right; exact Hin | exact Hfit].
Qed.

Lemma trn_first_fit_aligned64_spec : forall limit p_len f_len live f_start,
  trn_first_fit_aligned64 limit p_len f_len live = Some f_start ->
  trn_sbuf_rect_validb limit
    {| sbuf_p_start := 0; sbuf_p_len := p_len;
       sbuf_f_byte_start := f_start; sbuf_f_byte_len := f_len |} = true /\
  Z.modulo f_start 64 = 0.
Proof.
  intros limit p_len f_len live f_start H.
  unfold trn_first_fit_aligned64 in H.
  apply first_fit_fold_some_in_and_fits in H as [Hin Hfit].
  unfold trn_candidate_fits in Hfit.
  apply Bool.andb_true_iff in Hfit as [Hval _].
  split; [exact Hval|].
  destruct Hin as [<- | Hin]; [reflexivity|].
  apply in_map_iff in Hin as [[[i r] z] [<- _]].
  apply align64_z_mod.
Qed.

Lemma trn_first_fit_aligned64_mono : forall l1 l2 p_len f_len live x,
  l1 <= l2 ->
  trn_first_fit_aligned64 l1 p_len f_len live = Some x ->
  trn_first_fit_aligned64 l2 p_len f_len live = Some x.
Proof.
  intros l1 l2 p_len f_len live x Hle H1.
  unfold trn_first_fit_aligned64 in *.
  eapply first_fit_fold_mono; [| |exact H1].
  - intros c Hc. unfold trn_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc |- *. destruct Hc as [Hv Hd].
    split; [eapply trn_sbuf_rect_validb_mono; eassumption | exact Hd].
  - intros c y Hc Hy Hlt. unfold trn_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc, Hy |- *.
    destruct Hc as [Hvc Hdc], Hy as [Hvy _].
    split; [|exact Hdc].
    unfold trn_sbuf_rect_validb in *. cbn in *.
    repeat rewrite Bool.andb_true_iff in *.
    repeat rewrite Z.leb_le in *.
    repeat rewrite Z.ltb_lt in *.
    lia.
Qed.

Definition trn_gen_is_v3b (gen : trn_nc_gen) : bool :=
  match gen with
  | TrnNCv3 => true
  | TrnNCv2 => false
  end.

Definition trn_lnc_cores_legalb (gen : trn_nc_gen) (cores : Z) : bool :=
  match gen with
  | TrnNCv2 => Z.eqb cores 1
  | TrnNCv3 => Z.eqb cores 1 || Z.eqb cores 2
  end.

Definition trn_drain_lifecycle_op (bank : Z) (scale_opt : option tile_scalar) (use_se : bool)
    : trn_lifecycle_op :=
  match scale_opt, use_se with
  | Some _, false => OpPsumDrain bank TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)
  | Some _, true  => OpPsumDrain bank TrnScalar TrnOpDmaLoad
  | None, false   => OpPsumDrain bank TrnVector TrnOpTensorCopy
  | None, true    => OpPsumDrain bank TrnScalar (TrnOpActivation TrnPsum TrnSbuf)
  end.

Fixpoint trn_tile_stmt_ports_legalb (gen : trn_nc_gen) (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsAllocTile _ _ _ _ _ false | TsFreeTile _ | TsLet _ _ => true
  | TsAllocTile _ _ _ _ _ true | TsZeroTile _ _ =>
      trn_port_legalb gen TrnVector TrnOpMemset
  | TsAllocAccum bank _ p_dim f_dim =>
      trn_psum_bank_validb bank &&
      (0 <? Z.of_nat p_dim) && (Z.of_nat p_dim <=? trn_sbuf_partitions) &&
      (0 <? Z.of_nat f_dim) && (Z.of_nat f_dim <=? trn_psum_bank_fp32_elems)
  | TsFor _ _ _ _ _ body => forallb (trn_tile_stmt_ports_legalb gen) body
  | TsIf _ tb eb =>
      forallb (trn_tile_stmt_ports_legalb gen) tb &&
      forallb (trn_tile_stmt_ports_legalb gen) eb
  | TsHbmLoad _ _ _ _ zero_pad =>
      trn_port_legalb gen TrnDma TrnOpDmaLoad &&
      (if zero_pad then trn_port_legalb gen TrnVector TrnOpMemset else true)
  | TsHbmStore _ _ _ _ => trn_port_legalb gen TrnDma TrnOpDmaStore
  | TsContraction bank _ _ _ _ _ _ _ _ double_row =>
      trn_psum_bank_validb bank &&
      trn_port_legalb gen TrnTensor TrnOpMatmul &&
      (negb double_row || trn_gen_is_v3b gen)
  | TsAccumDrain _ bank _ _ _ scale_opt use_se =>
      trn_psum_bank_validb bank &&
      match scale_opt, use_se with
      | Some _, false => trn_port_legalb gen TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)
      | Some _, true  => false
      | None, false   => trn_port_legalb gen TrnVector TrnOpTensorCopy
      | None, true    => trn_port_legalb gen TrnScalar (TrnOpActivation TrnPsum TrnSbuf)
      end
  | TsTranspose tmp_bank _ _ _ _ _ _ bit_exact =>
      let use_te := negb bit_exact in
      trn_psum_bank_validb tmp_bank &&
      trn_port_legalb gen (if use_te then TrnTensor else TrnVector)
        (TrnOpTranspose bit_exact) &&
      trn_port_legalb gen TrnVector TrnOpTensorCopy
  | TsRowReduce _ _ _ _ _ _ =>
      trn_port_legalb gen TrnVector (TrnOpTensorReduce TrnSbuf TrnSbuf)
  | TsBroadcastRow _ _ _ _ _ =>
      trn_port_legalb gen TrnVector TrnOpTensorCopy
  | TsElemBinary _ _ _ _ _ =>
      trn_port_legalb gen TrnVector (TrnOpTensorTensor TrnSbuf TrnSbuf TrnSbuf)
  | TsElemScalar _ _ op0 c0 op1_opt use_se _ =>
      if use_se then
        match op0, op1_opt, c0 with
        | TileBinMul, None, TscInt _
        | TileBinMul, None, TscSci _ _
        | TileBinMul, None, TscRatio _ _ =>
            trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
        | _, _, _ => false
        end
      else
        trn_port_legalb gen TrnVector (TrnOpTensorScalar TrnSbuf TrnSbuf)
  | TsFillScalar _ _ _ =>
      trn_port_legalb gen TrnVector TrnOpMemset
  | TsElemLut _ _ lop _ _ use_ve_recip _ =>
      match lop, use_ve_recip with
      | TileLutRecip, true => trn_port_legalb gen TrnVector (TrnOpTensorScalar TrnSbuf TrnSbuf)
      | _, _ => trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
      end
  | TsElemUnaryExact _ _ uop use_se _ =>
      let '(eng, pop) := trn_elem_unary_port uop use_se in
      trn_port_legalb gen eng pop
  | TsActReduce _ _ _ _ _ _ _ _ =>
      trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
  | TsCausalMask _ _ _ _ _ =>
      trn_port_legalb gen TrnGpSimd (TrnOpTensorScalar TrnSbuf TrnSbuf)
  | TsAffineScan _ _ _ _ _ _ _ _ =>
      trn_port_legalb gen TrnVector (TrnOpTensorTensor TrnSbuf TrnSbuf TrnSbuf)
  | TsCoreBarrier _ => trn_gen_is_v3b gen
  end.

Definition trn_tile_stmts_ports_legalb (gen : trn_nc_gen) (stmts : list tile_stmt) : bool :=
  forallb (trn_tile_stmt_ports_legalb gen) stmts.

Local Fixpoint trn_tile_stmt_ports_legalb_ncv2_to_ncv3 (st : tile_stmt) {struct st} :
  trn_tile_stmt_ports_legalb TrnNCv2 st = true ->
  trn_tile_stmt_ports_legalb TrnNCv3 st = true.
Proof.
  destruct st; cbn; intro H; try exact H; try reflexivity.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split;
      [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
  - apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
    + induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in He as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
  - destruct double_row; cbn in *;
      [rewrite Bool.andb_false_r in H; discriminate | exact H].
  - destruct bit_exact; exact H.
  - destruct uop, use_se; cbn in *; try exact H; try reflexivity.
Qed.

Lemma trn_tile_stmts_ports_legalb_ncv2_to_ncv3 : forall stmts,
  trn_tile_stmts_ports_legalb TrnNCv2 stmts = true ->
  trn_tile_stmts_ports_legalb TrnNCv3 stmts = true.
Proof.
  intro stmts. unfold trn_tile_stmts_ports_legalb.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
Qed.

(** Atomic Trainium lifecycle op extraction (non-control-flow statements). *)
Definition trn_is_atomic_stmt (st : tile_stmt) : bool :=
  match st with
  | TsFor _ _ _ _ _ _ | TsIf _ _ _ => false
  | _ => true
  end.

Definition trn_atomic_ops_static (pl : trn_tile_placement)
    (modes : list (string * bool)) (st : tile_stmt) : option (list trn_lifecycle_op) :=
  match st with
  | TsAllocTile tid _ _ _ _ zeroed =>
      match lookup_trn_placement pl tid with
      | Some r => Some [OpSbufAlloc tid r zeroed]
      | None => None
      end
  | TsZeroTile tid _ => Some [OpSbufZero tid]
  | TsFreeTile tid => Some [OpSbufFree tid]
  | TsContraction bank _ _ _ _ _ _ _ acc _ =>
      match acc with
      | TamOverwrite => Some [OpPsumOverwrite bank]
      | TamAccum => Some [OpPsumAccum bank]
      | TamOnLoopIv iv =>
          match lookup_iv_mode modes iv with
          | Some false => Some [OpPsumOverwrite bank]
          | Some true => Some [OpPsumAccum bank]
          | None => None
          end
      end
  | TsAccumDrain _ bank _ _ _ scale_opt use_se =>
      Some [trn_drain_lifecycle_op bank scale_opt use_se]
  | TsTranspose tmp_bank _ _ _ _ _ _ _ =>
      Some [OpPsumOverwrite tmp_bank; OpPsumDrain tmp_bank TrnVector TrnOpTensorCopy]
  | TsLet iv _ =>
      match lookup_iv_mode modes iv with
      | Some _ => None
      | None => Some []
      end
  | TsFor _ _ _ _ _ _ | TsIf _ _ _ => None
  | _ => Some []
  end.

Definition trn_atomic_ops_dynamic (pl : trn_tile_placement)
    (env : string -> option Z) (st : tile_stmt) : option (list trn_lifecycle_op) :=
  match st with
  | TsAllocTile tid _ _ _ _ zeroed =>
      match lookup_trn_placement pl tid with
      | Some r => Some [OpSbufAlloc tid r zeroed]
      | None => None
      end
  | TsZeroTile tid _ => Some [OpSbufZero tid]
  | TsFreeTile tid => Some [OpSbufFree tid]
  | TsContraction bank _ _ _ _ _ _ _ acc _ =>
      match acc with
      | TamOverwrite => Some [OpPsumOverwrite bank]
      | TamAccum => Some [OpPsumAccum bank]
      | TamOnLoopIv iv =>
          match env iv with
          | Some z =>
              Some [if Z.eqb z 0 then OpPsumOverwrite bank else OpPsumAccum bank]
          | None => None
          end
      end
  | TsAccumDrain _ bank _ _ _ scale_opt use_se =>
      Some [trn_drain_lifecycle_op bank scale_opt use_se]
  | TsTranspose tmp_bank _ _ _ _ _ _ _ =>
      Some [OpPsumOverwrite tmp_bank; OpPsumDrain tmp_bank TrnVector TrnOpTensorCopy]
  | TsFor _ _ _ _ _ _ | TsIf _ _ _ => None
  | _ => Some []
  end.

(** ** 4b. Trainium SBUF Operand Liveness (Use-After-Free / Use-Before-Alloc Guard) *)

Definition tile_ref_used_tids (r : tile_ref) : list nat :=
  match tr_id r with
  | TbrTile tid _ => [tid]
  | _ => []
  end.

Definition tile_ref_opt_used_tids (ro : option tile_ref) : list nat :=
  match ro with
  | Some r => tile_ref_used_tids r
  | None => []
  end.

Definition tile_scalar_used_tids (sc : tile_scalar) : list nat :=
  match sc with
  | TscRef r => tile_ref_used_tids r
  | _ => []
  end.

Definition tile_scalar_opt_used_tids (sco : option tile_scalar) : list nat :=
  match sco with
  | Some sc => tile_scalar_used_tids sc
  | None => []
  end.

Definition tile_op_scalar_opt_used_tids
    (oso : option (tile_bin_op * tile_scalar)) : list nat :=
  match oso with
  | Some (_, sc) => tile_scalar_used_tids sc
  | None => []
  end.

Definition tile_dom_opt_used_tids
    (do : option (tile_scalar * tile_scalar)) : list nat :=
  match do with
  | Some (a, b) => tile_scalar_used_tids a ++ tile_scalar_used_tids b
  | None => []
  end.

(** Extract every SBUF tile ID ([TbrTile tid _], plus [TsZeroTile]/[TsFreeTile])
    that must already be live before executing atomic statement [st].
    [TsAllocTile] creates [tid] (so returns [[]]); [TsCoreBarrier] takes an HBM
    shared variable (so returns [[]]). *)
Definition tile_stmt_used_tids (st : tile_stmt) : list nat :=
  match st with
  | TsAllocTile _ _ _ _ _ _ => []
  | TsZeroTile tid _ => [tid]
  | TsFreeTile tid => [tid]
  | TsAllocAccum _ _ _ _ => []
  | TsLet _ _ => []
  | TsFor _ _ _ _ _ _ => []
  | TsIf _ _ _ => []
  | TsHbmLoad dst src _ _ _ => tile_ref_used_tids dst ++ tile_ref_used_tids src
  | TsHbmStore dst src _ _ => tile_ref_used_tids dst ++ tile_ref_used_tids src
  | TsContraction _ acc_ref lhs rhs _ _ _ _ _ _ =>
      tile_ref_used_tids acc_ref ++ tile_ref_used_tids lhs ++ tile_ref_used_tids rhs
  | TsAccumDrain dst _ _ _ _ scale_opt _ =>
      tile_ref_used_tids dst ++ tile_scalar_opt_used_tids scale_opt
  | TsTranspose _ _ dst src _ _ _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src
  | TsRowReduce dst src _ _ _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src
  | TsBroadcastRow dst src _ _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src
  | TsElemBinary dst lhs rhs _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids lhs ++ tile_ref_used_tids rhs
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src ++
      tile_scalar_used_tids c0 ++ tile_op_scalar_opt_used_tids op1_opt
  | TsFillScalar dst c0 _ =>
      tile_ref_used_tids dst ++ tile_scalar_used_tids c0
  | TsElemLut dst src _ scale_opt domain_opt _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src ++
      tile_scalar_opt_used_tids scale_opt ++ tile_dom_opt_used_tids domain_opt
  | TsElemUnaryExact dst src _ _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src
  | TsActReduce dst src _ bias_opt _ red_dst _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src ++
      tile_ref_opt_used_tids bias_opt ++ tile_ref_used_tids red_dst
  | TsCausalMask dst src _ _ on_false =>
      tile_ref_used_tids dst ++ tile_ref_used_tids src ++
      tile_scalar_used_tids on_false
  | TsAffineScan dst a_ref b_ref init_ref _ _ _ _ =>
      tile_ref_used_tids dst ++ tile_ref_used_tids a_ref ++
      tile_ref_used_tids b_ref ++ tile_ref_used_tids init_ref
  | TsCoreBarrier _ => []
  end.

Definition trn_sbuf_tid_liveb (st : trn_lifecycle_state) (tid : nat) : bool :=
  sbuf_id_liveb tid (tls_sbuf_live st).

Lemma trn_sbuf_tid_liveb_compat : forall st1 st2 tid,
  trn_life_compatb st1 st2 = true ->
  trn_sbuf_tid_liveb st1 tid = trn_sbuf_tid_liveb st2 tid.
Proof.
  intros st1 st2 tid Hc.
  apply trn_life_compatb_spec in Hc as [Hrects _].
  unfold trn_sbuf_tid_liveb. apply sbuf_id_liveb_rects. exact Hrects.
Qed.

Lemma trn_sbuf_tids_liveb_compat : forall st1 st2 tids,
  trn_life_compatb st1 st2 = true ->
  forallb (trn_sbuf_tid_liveb st1) tids = forallb (trn_sbuf_tid_liveb st2) tids.
Proof.
  intros st1 st2 tids Hc.
  induction tids as [|t rest IH]; cbn; [reflexivity|].
  rewrite (trn_sbuf_tid_liveb_compat st1 st2 t Hc), IH. reflexivity.
Qed.

(** Structured, path-sound Trainium lifecycle checker over [tile_stmt]s. *)
Fixpoint trn_tile_lifecycle_stmt (gen : trn_nc_gen) (limit : Z)
    (pl : trn_tile_placement) (modes : list (string * bool)) (st : tile_stmt)
    (life0 : trn_lifecycle_state) {struct st} : option trn_lifecycle_state :=
  let fix go (m : list (string * bool)) (xs : list tile_stmt)
             (s0 : trn_lifecycle_state) {struct xs} : option trn_lifecycle_state :=
    match xs with
    | [] => Some s0
    | s :: rest =>
        match trn_tile_lifecycle_stmt gen limit pl m s s0 with
        | Some s1 => go m rest s1
        | None => None
        end
    end in
  match st with
  | TsIf _ tb eb =>
      match go modes tb life0, go modes eb life0 with
      | Some life_tb, Some life_eb =>
          if trn_life_compatb life_tb life_eb then Some life_tb else None
      | _, _ => None
      end
  | TsFor iv lo hi step _ body =>
      match loop_iv_modes_pair modes iv lo body with
      | None => None
      | Some (modes0, modesN) =>
          match go modes0 body life0 with
          | None => None
          | Some life1 =>
              match go modesN body life1 with
              | None => None
              | Some life2 =>
                  if trn_life_compatb life1 life2 &&
                     (loop_guaranteed_nonemptyb lo hi step || trn_life_compatb life0 life1) then
                    Some life1
                  else None
              end
          end
      end
  | _ =>
      if forallb (trn_sbuf_tid_liveb life0) (tile_stmt_used_tids st) then
        match trn_atomic_ops_static pl modes st with
        | None => None
        | Some ops => trn_lifecycle_run gen limit life0 ops
        end
      else None
  end.

Fixpoint trn_tile_lifecycle_stmts (gen : trn_nc_gen) (limit : Z)
    (pl : trn_tile_placement) (modes : list (string * bool)) (stmts : list tile_stmt)
    (life0 : trn_lifecycle_state) : option trn_lifecycle_state :=
  match stmts with
  | [] => Some life0
  | s :: rest =>
      match trn_tile_lifecycle_stmt gen limit pl modes s life0 with
      | Some life1 => trn_tile_lifecycle_stmts gen limit pl modes rest life1
      | None => None
      end
  end.

Definition trn_tile_lifecycle_run (gen : trn_nc_gen) (limit : Z)
    (pl : trn_tile_placement) (stmts : list tile_stmt) (st0 : trn_lifecycle_state)
    : option trn_lifecycle_state :=
  trn_tile_lifecycle_stmts gen limit pl [] stmts st0.

Local Lemma trn_tile_lifecycle_go_eq : forall gen limit pl modes stmts life0,
  (fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
       : option trn_lifecycle_state :=
     match xs with
     | [] => Some s0
     | s :: rest =>
         match trn_tile_lifecycle_stmt gen limit pl m s s0 with
         | Some s1 => go m rest s1
         | None => None
         end
     end) modes stmts life0 =
  trn_tile_lifecycle_stmts gen limit pl modes stmts life0.
Proof.
  intros gen limit pl modes stmts.
  induction stmts as [|s rest IH]; intro life0; cbn; [reflexivity|].
  destruct (trn_tile_lifecycle_stmt gen limit pl modes s life0); [apply IH | reflexivity].
Qed.

Local Fixpoint trn_tile_lifecycle_stmt_pl_extends (gen : trn_nc_gen) (limit : Z)
    (pl1 pl2 : trn_tile_placement) (st : tile_stmt) {struct st} :
  NoDup (map fst pl2) ->
  (forall x, In x pl1 -> In x pl2) ->
  forall modes life0 life1,
    trn_tile_lifecycle_stmt gen limit pl1 modes st life0 = Some life1 ->
    trn_tile_lifecycle_stmt gen limit pl2 modes st life0 = Some life1.
Proof.
  destruct st; intros Hnd Hsub modes life0 life1 H;
    cbn [trn_tile_lifecycle_stmt] in H |- *;
    try exact H.
  - (* TsAllocTile *)
    cbn [tile_stmt_used_tids forallb trn_atomic_ops_static] in H |- *.
    unfold lookup_trn_placement in *.
    destruct (lookup_tid_assoc pl1 tid) as [r|] eqn:Hlk; [|discriminate].
    rewrite (lookup_tid_assoc_extends pl1 pl2 tid r Hnd Hsub Hlk). exact H.
  - (* TsFor *)
    destruct (loop_iv_modes_pair modes iv lo body) as [[m0 mN]|]; [|discriminate].
    set (go1 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt gen limit pl1 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    set (go2 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt gen limit pl2 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    assert (Hgo : forall m s0 s1, go1 m body s0 = Some s1 -> go2 m body s0 = Some s1).
    { clear H life0 life1 m0 mN.
      induction body as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_tile_lifecycle_stmt gen limit pl1 m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_tile_lifecycle_stmt_pl_extends gen limit pl1 pl2 hd Hnd Hsub m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    destruct (go1 m0 body life0) as [l1|] eqn:H1; [|discriminate].
    rewrite (Hgo m0 life0 l1 H1).
    destruct (go1 mN body l1) as [l2|] eqn:H2; [|discriminate].
    rewrite (Hgo mN l1 l2 H2). exact H.
  - (* TsIf *)
    set (go1 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt gen limit pl1 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    set (go2 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt gen limit pl2 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    assert (Htb : forall m s0 s1, go1 m then_b s0 = Some s1 -> go2 m then_b s0 = Some s1).
    { clear H life0 life1.
      induction then_b as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_tile_lifecycle_stmt gen limit pl1 m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_tile_lifecycle_stmt_pl_extends gen limit pl1 pl2 hd Hnd Hsub m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    assert (Heb : forall m s0 s1, go1 m else_b s0 = Some s1 -> go2 m else_b s0 = Some s1).
    { clear Htb H life0 life1.
      induction else_b as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_tile_lifecycle_stmt gen limit pl1 m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_tile_lifecycle_stmt_pl_extends gen limit pl1 pl2 hd Hnd Hsub m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    destruct (go1 modes then_b life0) as [ltb|] eqn:H1; [|discriminate].
    destruct (go1 modes else_b life0) as [leb|] eqn:H2; [|discriminate].
    rewrite (Htb modes life0 ltb H1), (Heb modes life0 leb H2). exact H.
Qed.

Local Lemma trn_tile_lifecycle_stmts_pl_extends : forall gen limit pl1 pl2 modes stmts life0 life1,
  NoDup (map fst pl2) ->
  (forall x, In x pl1 -> In x pl2) ->
  trn_tile_lifecycle_stmts gen limit pl1 modes stmts life0 = Some life1 ->
  trn_tile_lifecycle_stmts gen limit pl2 modes stmts life0 = Some life1.
Proof.
  intros gen limit pl1 pl2 modes stmts.
  induction stmts as [|s rest IH]; intros life0 life1 Hnd Hsub H; cbn in *; [exact H|].
  destruct (trn_tile_lifecycle_stmt gen limit pl1 modes s life0) as [lm|] eqn:Hs; [|discriminate].
  rewrite (trn_tile_lifecycle_stmt_pl_extends gen limit pl1 pl2 s Hnd Hsub modes life0 lm Hs).
  exact (IH lm life1 Hnd Hsub H).
Qed.

Local Fixpoint trn_tile_lifecycle_stmt_ncv2_to_ncv3 (l1 l2 : Z)
    (pl : trn_tile_placement) (st : tile_stmt) {struct st} :
  l1 <= l2 ->
  forall modes life0 life1,
    trn_tile_lifecycle_stmt TrnNCv2 l1 pl modes st life0 = Some life1 ->
    trn_tile_lifecycle_stmt TrnNCv3 l2 pl modes st life0 = Some life1.
Proof.
  destruct st; intros Hle modes life0 life1 H;
    cbn [trn_tile_lifecycle_stmt] in H |- *;
    try (destruct (forallb (trn_sbuf_tid_liveb life0) (tile_stmt_used_tids _)); [|discriminate];
         destruct (trn_atomic_ops_static pl modes _) as [ops|]; [|discriminate];
         eapply trn_lifecycle_run_ncv2_to_ncv3; eassumption).
  - (* TsFor *)
    destruct (loop_iv_modes_pair modes iv lo body) as [[m0 mN]|]; [|discriminate].
    set (go1 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt TrnNCv2 l1 pl m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    set (go2 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt TrnNCv3 l2 pl m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    assert (Hgo : forall m s0 s1, go1 m body s0 = Some s1 -> go2 m body s0 = Some s1).
    { clear H life0 life1 m0 mN.
      induction body as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_tile_lifecycle_stmt TrnNCv2 l1 pl m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_tile_lifecycle_stmt_ncv2_to_ncv3 l1 l2 pl hd Hle m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    destruct (go1 m0 body life0) as [lf1|] eqn:H1; [|discriminate].
    rewrite (Hgo m0 life0 lf1 H1).
    destruct (go1 mN body lf1) as [lf2|] eqn:H2; [|discriminate].
    rewrite (Hgo mN lf1 lf2 H2). exact H.
  - (* TsIf *)
    set (go1 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt TrnNCv2 l1 pl m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    set (go2 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_lifecycle_state)
                  : option trn_lifecycle_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_tile_lifecycle_stmt TrnNCv3 l2 pl m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    assert (Htb : forall m s0 s1, go1 m then_b s0 = Some s1 -> go2 m then_b s0 = Some s1).
    { clear H life0 life1.
      induction then_b as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_tile_lifecycle_stmt TrnNCv2 l1 pl m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_tile_lifecycle_stmt_ncv2_to_ncv3 l1 l2 pl hd Hle m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    assert (Heb : forall m s0 s1, go1 m else_b s0 = Some s1 -> go2 m else_b s0 = Some s1).
    { clear Htb H life0 life1.
      induction else_b as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_tile_lifecycle_stmt TrnNCv2 l1 pl m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_tile_lifecycle_stmt_ncv2_to_ncv3 l1 l2 pl hd Hle m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    destruct (go1 modes then_b life0) as [ltb|] eqn:H1; [|discriminate].
    destruct (go1 modes else_b life0) as [leb|] eqn:H2; [|discriminate].
    rewrite (Htb modes life0 ltb H1), (Heb modes life0 leb H2). exact H.
Qed.

Local Lemma trn_tile_lifecycle_stmts_ncv2_to_ncv3 : forall l1 l2 pl modes stmts life0 life1,
  l1 <= l2 ->
  trn_tile_lifecycle_stmts TrnNCv2 l1 pl modes stmts life0 = Some life1 ->
  trn_tile_lifecycle_stmts TrnNCv3 l2 pl modes stmts life0 = Some life1.
Proof.
  intros l1 l2 pl modes stmts.
  induction stmts as [|s rest IH]; intros life0 life1 Hle H; cbn in *; [exact H|].
  destruct (trn_tile_lifecycle_stmt TrnNCv2 l1 pl modes s life0) as [lm|] eqn:Hs; [|discriminate].
  rewrite (trn_tile_lifecycle_stmt_ncv2_to_ncv3 l1 l2 pl s Hle modes life0 lm Hs).
  exact (IH lm life1 Hle H).
Qed.

(** ** 5. All-Paths Concrete Lifecycle Safety for Trainium *)

(** Total-correctness predicate over EVERY concrete execution path of a Trainium
    tile program (every choice of [TsIf] branch boolean and every concrete loop
    bounds [(l, h, s)] with [0 < s] consistent with [lo, hi, step]):
    - every [trn_lifecycle_stepb] succeeds (never fails / returns [None]),
    - [trn_lifecycle_inv limit] holds at every step, and
    - the final state satisfies [P]. *)
Inductive trn_all_paths_stmt (gen : trn_nc_gen) (limit : Z) (pl : trn_tile_placement)
    : (string -> option Z) -> tile_stmt -> trn_lifecycle_state ->
      ((string -> option Z) -> trn_lifecycle_state -> Prop) -> Prop :=
| TapAtomic : forall env st_ir st0 ops st1 P,
    trn_is_atomic_stmt st_ir = true ->
    (forall iv expr, st_ir <> TsLet iv expr) ->
    forallb (trn_sbuf_tid_liveb st0) (tile_stmt_used_tids st_ir) = true ->
    trn_atomic_ops_dynamic pl env st_ir = Some ops ->
    trn_lifecycle_run gen limit st0 ops = Some st1 ->
    trn_lifecycle_inv limit st1 ->
    P env st1 ->
    trn_all_paths_stmt gen limit pl env st_ir st0 P
| TapLet : forall env iv expr st0 P,
    trn_lifecycle_inv limit st0 ->
    (forall z, tix_consistent_with expr z -> P (env_set env iv z) st0) ->
    trn_all_paths_stmt gen limit pl env (TsLet iv expr) st0 P
| TapIf : forall env cond tb eb st0 P,
    trn_all_paths_stmts gen limit pl env tb st0 P ->
    trn_all_paths_stmts gen limit pl env eb st0 P ->
    trn_all_paths_stmt gen limit pl env (TsIf cond tb eb) st0 P
| TapFor : forall env iv lo hi step kind body st0 P,
    (forall l h s,
       tix_consistent_with lo l ->
       tix_consistent_with hi h ->
       tix_consistent_with step s ->
       0 < s ->
       trn_all_paths_for gen limit pl env iv l s 0%nat (tile_for_trip_count l h s) body st0 P) ->
    trn_all_paths_stmt gen limit pl env (TsFor iv lo hi step kind body) st0 P

with trn_all_paths_stmts (gen : trn_nc_gen) (limit : Z) (pl : trn_tile_placement)
    : (string -> option Z) -> list tile_stmt -> trn_lifecycle_state ->
      ((string -> option Z) -> trn_lifecycle_state -> Prop) -> Prop :=
| TapNil : forall env st0 P,
    trn_lifecycle_inv limit st0 ->
    P env st0 ->
    trn_all_paths_stmts gen limit pl env [] st0 P
| TapCons : forall env s rest st0 Q P,
    trn_all_paths_stmt gen limit pl env s st0 Q ->
    (forall env1 st1, Q env1 st1 -> trn_all_paths_stmts gen limit pl env1 rest st1 P) ->
    trn_all_paths_stmts gen limit pl env (s :: rest) st0 P

with trn_all_paths_for (gen : trn_nc_gen) (limit : Z) (pl : trn_tile_placement)
    : (string -> option Z) -> string -> Z -> Z -> nat -> nat -> list tile_stmt ->
      trn_lifecycle_state ->
      ((string -> option Z) -> trn_lifecycle_state -> Prop) -> Prop :=
| TapForDone : forall env iv l s k body st0 P,
    trn_lifecycle_inv limit st0 ->
    P env st0 ->
    trn_all_paths_for gen limit pl env iv l s k 0%nat body st0 P
| TapForStep : forall env iv l s k rem body st0 Q P,
    trn_all_paths_stmts gen limit pl (env_set env iv (l + Z.of_nat k * s)) body st0 Q ->
    (forall env1 st1, Q env1 st1 ->
       trn_all_paths_for gen limit pl env1 iv l s (S k) rem body st1 P) ->
    trn_all_paths_for gen limit pl env iv l s k (S rem) body st0 P.

Definition iv_modes_match_env (modes : list (string * bool)) (env : string -> option Z) : Prop :=
  forall v b, lookup_iv_mode modes v = Some b ->
    exists z, env v = Some z /\ negb (Z.eqb z 0) = b.

Definition iv_modes_env_agree (modes : list (string * bool))
    (env1 env2 : string -> option Z) : Prop :=
  forall v, lookup_iv_mode modes v <> None -> env1 v = env2 v.

Local Lemma iv_modes_match_env_agree : forall modes env1 env2,
  iv_modes_match_env modes env1 ->
  iv_modes_env_agree modes env2 env1 ->
  iv_modes_match_env modes env2.
Proof.
  intros modes env1 env2 Hmatch Hag v b Hv.
  rewrite Hag; [exact (Hmatch v b Hv) | rewrite Hv; discriminate].
Qed.

Scheme trn_all_paths_stmt_ind_mut := Induction for trn_all_paths_stmt Sort Prop
  with trn_all_paths_stmts_ind_mut := Induction for trn_all_paths_stmts Sort Prop
  with trn_all_paths_for_ind_mut := Induction for trn_all_paths_for Sort Prop.

Combined Scheme trn_all_paths_mut_ind from
  trn_all_paths_stmt_ind_mut, trn_all_paths_stmts_ind_mut, trn_all_paths_for_ind_mut.

Local Lemma trn_all_paths_weaken : forall gen limit pl,
  (forall env st st0 P,
     trn_all_paths_stmt gen limit pl env st st0 P ->
     forall P', (forall e s, P e s -> P' e s) ->
     trn_all_paths_stmt gen limit pl env st st0 P') /\
  (forall env ss st0 P,
     trn_all_paths_stmts gen limit pl env ss st0 P ->
     forall P', (forall e s, P e s -> P' e s) ->
     trn_all_paths_stmts gen limit pl env ss st0 P') /\
  (forall env iv l s k rem body st0 P,
     trn_all_paths_for gen limit pl env iv l s k rem body st0 P ->
     forall P', (forall e st, P e st -> P' e st) ->
     trn_all_paths_for gen limit pl env iv l s k rem body st0 P').
Proof.
  intros gen limit pl.
  apply (trn_all_paths_mut_ind gen limit pl
    (fun env st st0 P _ => forall P', (forall e s, P e s -> P' e s) -> trn_all_paths_stmt gen limit pl env st st0 P')
    (fun env ss st0 P _ => forall P', (forall e s, P e s -> P' e s) -> trn_all_paths_stmts gen limit pl env ss st0 P')
    (fun env iv l s k rem body st0 P _ => forall P', (forall e st, P e st -> P' e st) -> trn_all_paths_for gen limit pl env iv l s k rem body st0 P')).
  - intros env st_ir st0 ops st1 P Ha Hnlet Hlive Hops Hrun Hinv Hp P' Hw.
    eapply TapAtomic; [exact Ha | exact Hnlet | exact Hlive | exact Hops | exact Hrun | exact Hinv | exact (Hw _ _ Hp)].
  - intros env iv expr st0 P Hinv Hp P' Hw.
    apply TapLet; [exact Hinv | intros z Hz; exact (Hw _ _ (Hp z Hz))].
  - intros env cond tb eb st0 P Htb IHtb Heb IHeb P' Hw.
    apply TapIf; [exact (IHtb P' Hw) | exact (IHeb P' Hw)].
  - intros env iv lo hi step kind body st0 P Hfor IH P' Hw.
    apply TapFor. intros l h s Hl Hh Hs Hpos. exact (IH l h s Hl Hh Hs Hpos P' Hw).
  - intros env st0 P Hinv Hp P' Hw. apply TapNil; [exact Hinv | exact (Hw _ _ Hp)].
  - intros env s rest st0 Q P Hs _ Hrest IHr P' Hw.
    eapply TapCons; [exact Hs | intros env1 st1 Hq; exact (IHr env1 st1 Hq P' Hw)].
  - intros env iv l s k body st0 P Hinv Hp P' Hw.
    apply TapForDone; [exact Hinv | exact (Hw _ _ Hp)].
  - intros env iv l s k rem body st0 Q P Hb _ Hrest IHr P' Hw.
    eapply TapForStep; [exact Hb | intros env1 st1 Hq; exact (IHr env1 st1 Hq P' Hw)].
Qed.

Local Fixpoint trn_tile_lifecycle_stmt_all_paths_safe (gen : trn_nc_gen) (limit : Z)
    (pl : trn_tile_placement) (st : tile_stmt) {struct st} :
  forall modes life_s life_s' life_d env,
    trn_tile_lifecycle_stmt gen limit pl modes st life_s = Some life_s' ->
    trn_life_compatb life_s life_d = true ->
    trn_lifecycle_inv limit life_d ->
    iv_modes_match_env modes env ->
    trn_all_paths_stmt gen limit pl env st life_d
      (fun env_end st_end =>
         trn_lifecycle_inv limit st_end /\
         trn_life_compatb life_s' st_end = true /\
         iv_modes_env_agree modes env_end env).
Proof.
  destruct st; intros modes life_s life_s' life_d env Hchk Hc Hinv Henv;
    cbn [trn_tile_lifecycle_stmt] in Hchk;
    try match goal with
        | |- trn_all_paths_stmt _ _ _ _ (TsLet _ _) _ _ => idtac
        | |- trn_all_paths_stmt _ _ _ _ ?s _ _ =>
            destruct (forallb (trn_sbuf_tid_liveb life_s) (tile_stmt_used_tids s)) eqn:Hlive; [|discriminate];
            destruct (trn_atomic_ops_static pl modes s) as [ops|] eqn:Hops; [|discriminate];
            destruct (trn_lifecycle_run_compat gen limit ops life_s life_d life_s' Hc Hchk)
              as [st_d' [Hrun_d Hc']];
            assert (Hlive_d : forallb (trn_sbuf_tid_liveb life_d) (tile_stmt_used_tids s) = true)
              by (rewrite <- (trn_sbuf_tids_liveb_compat _ _ _ Hc); exact Hlive);
            assert (Hdyn : trn_atomic_ops_dynamic pl env s = Some ops) by (exact Hops);
            assert (Hinv' : trn_lifecycle_inv limit st_d')
              by (eapply trn_lifecycle_run_preserves_inv; eassumption);
            eapply TapAtomic;
              [reflexivity | intros ? ?; discriminate | exact Hlive_d | exact Hdyn | exact Hrun_d | exact Hinv'
              | split; [exact Hinv' | split; [exact Hc' | intros ? _; reflexivity]]]
        end.
  - (* TsLet *)
    cbn [tile_stmt_used_tids forallb trn_atomic_ops_static] in Hchk.
    destruct (lookup_iv_mode modes iv) eqn:Hlk; [discriminate|].
    cbn [trn_lifecycle_run] in Hchk. injection Hchk as <-.
    apply TapLet; [exact Hinv|].
    intros z _. split; [exact Hinv | split; [exact Hc|]].
    intros v Hv. unfold env_set.
    destruct (String.eqb_spec v iv) as [->|Hne]; [congruence | reflexivity].
  - (* TsFor *)
    destruct (loop_iv_modes_pair modes iv lo body) as [[m0 mN]|] eqn:Hmp; [|discriminate].
    rewrite trn_tile_lifecycle_go_eq in Hchk.
    destruct (trn_tile_lifecycle_stmts gen limit pl m0 body life_s) as [l1|] eqn:H1; [|discriminate].
    rewrite trn_tile_lifecycle_go_eq in Hchk.
    destruct (trn_tile_lifecycle_stmts gen limit pl mN body l1) as [l2|] eqn:H2; [|discriminate].
    destruct (trn_life_compatb l1 l2 &&
              (loop_guaranteed_nonemptyb lo hi step || trn_life_compatb life_s l1)) eqn:Hcond;
      [|discriminate].
    injection Hchk as <-.
    apply Bool.andb_true_iff in Hcond as [Hc12 Hzero].
    assert (Hiv_fresh : lookup_iv_mode modes iv = None).
    { unfold loop_iv_modes_pair in Hmp.
      destruct (lookup_iv_mode modes iv); [discriminate | reflexivity]. }
    assert (Hm_sub :
      (forall v, lookup_iv_mode modes v <> None -> lookup_iv_mode m0 v <> None) /\
      (forall v, lookup_iv_mode modes v <> None -> lookup_iv_mode mN v <> None)).
    { unfold loop_iv_modes_pair in Hmp. rewrite Hiv_fresh in Hmp.
      destruct (tile_stmts_uses_acc_iv iv body).
      - destruct (tix_eval_const lo) as [l0|]; [|discriminate].
        destruct (Z.eqb l0 0);
          [injection Hmp as <- <-
          | destruct (0 <? l0); [injection Hmp as <- <- | discriminate]];
          split; intros v Hv; cbn; destruct (String.eqb_spec iv v); try discriminate; exact Hv.
      - injection Hmp as <- <-. split; intros v Hv; exact Hv. }
    destruct Hm_sub as [Hm0_sub HmN_sub].
    assert (Hbody_safe : forall m ls ls' ld e,
              trn_tile_lifecycle_stmts gen limit pl m body ls = Some ls' ->
              trn_life_compatb ls ld = true ->
              trn_lifecycle_inv limit ld ->
              iv_modes_match_env m e ->
              trn_all_paths_stmts gen limit pl e body ld
                (fun e_end st_end =>
                   trn_lifecycle_inv limit st_end /\
                   trn_life_compatb ls' st_end = true /\
                   iv_modes_env_agree m e_end e)).
    { clear Hmp H1 H2 Hc12 Hzero Hc Hinv Henv Hiv_fresh Hm0_sub HmN_sub life_s l1 l2 life_d env m0 mN.
      induction body as [|hd tl IH]; intros m ls ls' ld e Hrun Hcl Hinvl Hme; cbn in Hrun.
      - injection Hrun as <-.
        apply TapNil; [exact Hinvl | split; [exact Hinvl | split; [exact Hcl | intros ? _; reflexivity]]].
      - destruct (trn_tile_lifecycle_stmt gen limit pl m hd ls) as [lm|] eqn:Hhd; [|discriminate].
        eapply TapCons.
        + exact (trn_tile_lifecycle_stmt_all_paths_safe gen limit pl hd m ls lm ld e Hhd Hcl Hinvl Hme).
        + intros e1 st1 [Hinv1 [Hc1 Hag1]].
          assert (Hme1 : iv_modes_match_env m e1)
            by (eapply iv_modes_match_env_agree; [exact Hme | exact Hag1]).
          eapply (proj1 (proj2 (trn_all_paths_weaken gen limit pl)));
            [exact (IH m lm ls' st1 e1 Hrun Hc1 Hinv1 Hme1)|].
          intros e_end st_end [Hinve [Hce Hage]].
          split; [exact Hinve | split; [exact Hce|]].
          intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity. }
    apply TapFor. intros l h s Hlo Hhi Hstep Hs.
    (* Helper: env_set on any env_cur agreeing with env on modes matches m0 at k=0 and mN at k>=1 *)
    assert (Hmatch_k :
      (forall e_cur, iv_modes_env_agree modes e_cur env ->
         iv_modes_match_env m0 (env_set e_cur iv (l + Z.of_nat 0%nat * s))) /\
      (forall k e_cur, (1 <= k)%nat -> iv_modes_env_agree modes e_cur env ->
         iv_modes_match_env mN (env_set e_cur iv (l + Z.of_nat k * s)))).
    { unfold loop_iv_modes_pair in Hmp. rewrite Hiv_fresh in Hmp.
      destruct (tile_stmts_uses_acc_iv iv body).
      - destruct (tix_eval_const lo) as [l0|] eqn:Elo; [|discriminate].
        unfold tix_consistent_with in Hlo. rewrite Elo in Hlo. subst l.
        destruct (Z.eqb_spec l0 0) as [->|Hne0].
        + injection Hmp as <- <-. split.
          * intros e_cur Hag v b Hv. cbn in Hv. unfold env_set.
            destruct (String.eqb_spec iv v) as [<-|Hne].
            -- injection Hv as <-. rewrite String.eqb_refl.
               exists 0. split; [f_equal; lia | reflexivity].
            -- destruct (String.eqb_spec v iv); [congruence|].
               rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate].
          * intros k e_cur Hk Hag v b Hv. cbn in Hv. unfold env_set.
            destruct (String.eqb_spec iv v) as [<-|Hne].
            -- injection Hv as <-. rewrite String.eqb_refl.
               exists (0 + Z.of_nat k * s). split; [reflexivity|].
               destruct (Z.eqb_spec (0 + Z.of_nat k * s) 0); [nia | reflexivity].
            -- destruct (String.eqb_spec v iv); [congruence|].
               rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate].
        + destruct (0 <? l0) eqn:Hlpos; [|discriminate].
          apply Z.ltb_lt in Hlpos. injection Hmp as <- <-. split.
          * intros e_cur Hag v b Hv. cbn in Hv. unfold env_set.
            destruct (String.eqb_spec iv v) as [<-|Hne].
            -- injection Hv as <-. rewrite String.eqb_refl.
               exists (l0 + Z.of_nat 0%nat * s). split; [reflexivity|].
               destruct (Z.eqb_spec (l0 + Z.of_nat 0%nat * s) 0); [nia | reflexivity].
            -- destruct (String.eqb_spec v iv); [congruence|].
               rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate].
          * intros k e_cur Hk Hag v b Hv. cbn in Hv. unfold env_set.
            destruct (String.eqb_spec iv v) as [<-|Hne].
            -- injection Hv as <-. rewrite String.eqb_refl.
               exists (l0 + Z.of_nat k * s). split; [reflexivity|].
               destruct (Z.eqb_spec (l0 + Z.of_nat k * s) 0); [nia | reflexivity].
            -- destruct (String.eqb_spec v iv); [congruence|].
               rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate].
      - injection Hmp as <- <-. split.
        + intros e_cur Hag v b Hv. unfold env_set.
          destruct (String.eqb_spec v iv) as [->|Hne]; [congruence|].
          rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate].
        + intros k e_cur Hk Hag v b Hv. unfold env_set.
          destruct (String.eqb_spec v iv) as [->|Hne]; [congruence|].
          rewrite (Hag v); [apply Henv; exact Hv | rewrite Hv; discriminate]. }
    destruct Hmatch_k as [Hm0 HmN].
    destruct (tile_for_trip_count l h s) as [|rem] eqn:Htrip.
    + (* 0 trips *)
      apply Bool.orb_true_iff in Hzero as [Hne | Hc01].
      * pose proof (loop_guaranteed_nonemptyb_trip_pos lo hi step l h s Hne Hlo Hhi Hstep) as Hpos.
        lia.
      * apply TapForDone; [exact Hinv | split; [exact Hinv | split; [|intros ? _; reflexivity]]].
        eapply trn_life_compatb_trans; [apply trn_life_compatb_sym; exact Hc01 | exact Hc].
    + (* >= 1 trips *)
      eapply TapForStep.
      * exact (Hbody_safe m0 life_s l1 life_d _ H1 Hc Hinv (Hm0 env (fun _ _ => eq_refl))).
      * assert (Hrem : forall r k e_cur st_cur,
                  (1 <= k)%nat ->
                  iv_modes_env_agree modes e_cur env ->
                  trn_lifecycle_inv limit st_cur ->
                  trn_life_compatb l1 st_cur = true ->
                  trn_all_paths_for gen limit pl e_cur iv l s k r body st_cur
                    (fun e_end st_end =>
                       trn_lifecycle_inv limit st_end /\
                       trn_life_compatb l1 st_end = true /\
                       iv_modes_env_agree modes e_end env)).
        { induction r as [|r' IHr]; intros k e_cur st_cur Hk Hag_c Hinv_c Hc_c.
          - apply TapForDone; [exact Hinv_c | split; [exact Hinv_c | split; assumption]].
          - eapply TapForStep.
            + exact (Hbody_safe mN l1 l2 st_cur _ H2 Hc_c Hinv_c (HmN k e_cur Hk Hag_c)).
            + intros e_next st_next [Hinv_n [Hc_n Hag_n]].
              assert (Hag_next : iv_modes_env_agree modes e_next env).
              { intros v Hv. rewrite (Hag_n v (HmN_sub v Hv)). unfold env_set.
                destruct (String.eqb_spec v iv) as [->|Hne]; [congruence | exact (Hag_c v Hv)]. }
              apply IHr; [lia | exact Hag_next | exact Hinv_n | exact (trn_life_compatb_trans _ _ _ Hc12 Hc_n)]. }
        intros e1 st1 [Hinv1 [Hc1 Hag1]].
        assert (Hag1' : iv_modes_env_agree modes e1 env).
        { intros v Hv. rewrite (Hag1 v (Hm0_sub v Hv)). unfold env_set.
          destruct (String.eqb_spec v iv) as [->|Hne]; [congruence | reflexivity]. }
        apply Hrem; [lia | exact Hag1' | exact Hinv1 | exact Hc1].
  - (* TsIf *)
    rewrite !trn_tile_lifecycle_go_eq in Hchk.
    destruct (trn_tile_lifecycle_stmts gen limit pl modes then_b life_s) as [ltb|] eqn:Htb; [|discriminate].
    destruct (trn_tile_lifecycle_stmts gen limit pl modes else_b life_s) as [leb|] eqn:Heb; [|discriminate].
    destruct (trn_life_compatb ltb leb) eqn:Hjoin; [|discriminate].
    injection Hchk as <-.
    assert (Htb_safe : trn_all_paths_stmts gen limit pl env then_b life_d
              (fun e_end st_end =>
                 trn_lifecycle_inv limit st_end /\
                 trn_life_compatb ltb st_end = true /\
                 iv_modes_env_agree modes e_end env)).
    { clear Heb Hjoin. revert life_s ltb life_d env Htb Hc Hinv Henv.
      induction then_b as [|hd tl IH]; intros ls lt ld e Hrun Hcl Hinvl Hme; cbn in Hrun.
      - injection Hrun as <-.
        apply TapNil; [exact Hinvl | split; [exact Hinvl | split; [exact Hcl | intros ? _; reflexivity]]].
      - destruct (trn_tile_lifecycle_stmt gen limit pl modes hd ls) as [lm|] eqn:Hhd; [|discriminate].
        eapply TapCons.
        + exact (trn_tile_lifecycle_stmt_all_paths_safe gen limit pl hd modes ls lm ld e Hhd Hcl Hinvl Hme).
        + intros e1 st1 [Hinv1 [Hc1 Hag1]].
          assert (Hme1 : iv_modes_match_env modes e1)
            by (eapply iv_modes_match_env_agree; [exact Hme | exact Hag1]).
          eapply (proj1 (proj2 (trn_all_paths_weaken gen limit pl)));
            [exact (IH lm lt st1 e1 Hrun Hc1 Hinv1 Hme1)|].
          intros e_end st_end [Hinve [Hce Hage]].
          split; [exact Hinve | split; [exact Hce|]].
          intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity. }
    assert (Heb_safe : trn_all_paths_stmts gen limit pl env else_b life_d
              (fun e_end st_end =>
                 trn_lifecycle_inv limit st_end /\
                 trn_life_compatb leb st_end = true /\
                 iv_modes_env_agree modes e_end env)).
    { clear Htb Htb_safe Hjoin. revert life_s leb life_d env Heb Hc Hinv Henv.
      induction else_b as [|hd tl IH]; intros ls le ld e Hrun Hcl Hinvl Hme; cbn in Hrun.
      - injection Hrun as <-.
        apply TapNil; [exact Hinvl | split; [exact Hinvl | split; [exact Hcl | intros ? _; reflexivity]]].
      - destruct (trn_tile_lifecycle_stmt gen limit pl modes hd ls) as [lm|] eqn:Hhd; [|discriminate].
        eapply TapCons.
        + exact (trn_tile_lifecycle_stmt_all_paths_safe gen limit pl hd modes ls lm ld e Hhd Hcl Hinvl Hme).
        + intros e1 st1 [Hinv1 [Hc1 Hag1]].
          assert (Hme1 : iv_modes_match_env modes e1)
            by (eapply iv_modes_match_env_agree; [exact Hme | exact Hag1]).
          eapply (proj1 (proj2 (trn_all_paths_weaken gen limit pl)));
            [exact (IH lm le st1 e1 Hrun Hc1 Hinv1 Hme1)|].
          intros e_end st_end [Hinve [Hce Hage]].
          split; [exact Hinve | split; [exact Hce|]].
          intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity. }
    apply TapIf; [exact Htb_safe|].
    eapply (proj1 (proj2 (trn_all_paths_weaken gen limit pl))); [exact Heb_safe|].
    intros e_end st_end [Hinv_e [Hc_e Hag_e]].
    split; [exact Hinv_e | split; [exact (trn_life_compatb_trans _ _ _ Hjoin Hc_e) | exact Hag_e]].
  - (* TsContraction *)
    destruct (forallb (trn_sbuf_tid_liveb life_s)
                (tile_stmt_used_tids
                   (TsContraction bank acc_ref lhs rhs m k n in_dt acc double_row)))
      eqn:Hlive; [|discriminate].
    destruct (trn_atomic_ops_static pl modes
                (TsContraction bank acc_ref lhs rhs m k n in_dt acc double_row))
      as [ops|] eqn:Hops; [|discriminate].
    destruct (trn_lifecycle_run_compat gen limit ops life_s life_d life_s' Hc Hchk)
      as [st_d' [Hrun_d Hc']].
    assert (Hlive_d : forallb (trn_sbuf_tid_liveb life_d)
                        (tile_stmt_used_tids
                           (TsContraction bank acc_ref lhs rhs m k n in_dt acc double_row)) = true)
      by (rewrite <- (trn_sbuf_tids_liveb_compat _ _ _ Hc); exact Hlive).
    assert (Hdyn : trn_atomic_ops_dynamic pl env
                     (TsContraction bank acc_ref lhs rhs m k n in_dt acc double_row) = Some ops).
    { cbn in Hops |- *. destruct acc; try exact Hops.
      destruct (lookup_iv_mode modes iv) as [b|] eqn:Hlk; [|discriminate].
      destruct (Henv iv b Hlk) as [z [Hez Hbz]].
      rewrite Hez. destruct b; injection Hops as <-;
        destruct (Z.eqb z 0) eqn:Ez; cbn in Hbz; try discriminate; reflexivity. }
    assert (Hinv' : trn_lifecycle_inv limit st_d')
      by (eapply trn_lifecycle_run_preserves_inv; eassumption).
    eapply TapAtomic;
      [reflexivity | intros ? ?; discriminate | exact Hlive_d | exact Hdyn | exact Hrun_d | exact Hinv'
      | split; [exact Hinv' | split; [exact Hc' | intros ? _; reflexivity]]].
Qed.

Theorem trn_tile_lifecycle_stmts_all_paths_safe : forall gen limit pl modes stmts life_s life_s' life_d env,
  trn_tile_lifecycle_stmts gen limit pl modes stmts life_s = Some life_s' ->
  trn_life_compatb life_s life_d = true ->
  trn_lifecycle_inv limit life_d ->
  iv_modes_match_env modes env ->
  trn_all_paths_stmts gen limit pl env stmts life_d
    (fun env_end st_end =>
       trn_lifecycle_inv limit st_end /\
       trn_life_compatb life_s' st_end = true /\
       iv_modes_env_agree modes env_end env).
Proof.
  intros gen limit pl modes stmts.
  induction stmts as [|s rest IH]; intros life_s life_s' life_d env Hrun Hc Hinv Henv; cbn in Hrun.
  - injection Hrun as <-.
    apply TapNil; [exact Hinv | split; [exact Hinv | split; [exact Hc | intros ? _; reflexivity]]].
  - destruct (trn_tile_lifecycle_stmt gen limit pl modes s life_s) as [lm|] eqn:Hs; [|discriminate].
    eapply TapCons.
    + exact (trn_tile_lifecycle_stmt_all_paths_safe gen limit pl s modes life_s lm life_d env Hs Hc Hinv Henv).
    + intros env1 st1 [Hinv1 [Hc1 Hag1]].
      assert (Henv1 : iv_modes_match_env modes env1)
        by (eapply iv_modes_match_env_agree; [exact Henv | exact Hag1]).
      eapply (proj1 (proj2 (trn_all_paths_weaken gen limit pl)));
        [exact (IH lm life_s' st1 env1 Hrun Hc1 Hinv1 Henv1)|].
      intros e_end st_end [Hinve [Hce Hage]].
      split; [exact Hinve | split; [exact Hce|]].
      intros v Hv. rewrite (Hage v Hv), (Hag1 v Hv). reflexivity.
Qed.

(** ** 6. Hardened Trainium Program Allocator and Soundness Proofs *)

Record trn_prog_alloc_state : Type := mk_trn_pas {
  tpas_life : trn_lifecycle_state;
  tpas_pl_rev : trn_tile_placement
}.

Definition trn_pas_init : trn_prog_alloc_state :=
  mk_trn_pas trn_lifecycle_init [].

Fixpoint trn_alloc_stmt (gen : trn_nc_gen) (limit : Z) (modes : list (string * bool))
    (st : tile_stmt) (pas : trn_prog_alloc_state) {struct st}
    : option trn_prog_alloc_state :=
  let fix go (m : list (string * bool)) (xs : list tile_stmt)
             (s0 : trn_prog_alloc_state) {struct xs} : option trn_prog_alloc_state :=
    match xs with
    | [] => Some s0
    | s :: rest =>
        match trn_alloc_stmt gen limit m s s0 with
        | Some s1 => go m rest s1
        | None => None
        end
    end in
  match st with
  | TsAllocTile tid _ p_dim f_dims dt zeroed =>
      if Nat.ltb 0%nat p_dim &&
         negb (Nat.eqb (length f_dims) 0%nat) &&
         forallb (Nat.ltb 0%nat) f_dims then
        match lookup_trn_placement (tpas_pl_rev pas) tid with
        | Some _ => None
        | None =>
            let p_len := Z.of_nat p_dim in
            let f_len := Z.of_nat (tile_dims_prod f_dims) * tile_dtype_bytes dt in
            match trn_first_fit_aligned64 limit p_len f_len (tls_sbuf_live (tpas_life pas)) with
            | None => None
            | Some f_start =>
                let r := {| sbuf_p_start := 0;
                            sbuf_p_len := p_len;
                            sbuf_f_byte_start := f_start;
                            sbuf_f_byte_len := f_len |} in
                match trn_lifecycle_stepb gen limit (tpas_life pas) (OpSbufAlloc tid r zeroed) with
                | None => None
                | Some life' => Some (mk_trn_pas life' ((tid, r) :: tpas_pl_rev pas))
                end
            end
        end
      else None
  | TsIf _ tb eb =>
      match go modes tb pas with
      | None => None
      | Some pas_tb =>
          match go modes eb (mk_trn_pas (tpas_life pas) (tpas_pl_rev pas_tb)) with
          | None => None
          | Some pas_eb =>
              if trn_life_compatb (tpas_life pas_tb) (tpas_life pas_eb) then
                Some (mk_trn_pas (tpas_life pas_tb) (tpas_pl_rev pas_eb))
              else None
          end
      end
  | TsFor iv lo hi step _ body =>
      match loop_iv_modes_pair modes iv lo body with
      | None => None
      | Some (modes0, modesN) =>
          match go modes0 body pas with
          | None => None
          | Some pas1 =>
              match trn_tile_lifecycle_stmts gen limit (tpas_pl_rev pas1) modesN body
                      (tpas_life pas1) with
              | None => None
              | Some life2 =>
                  if trn_life_compatb (tpas_life pas1) life2 &&
                     (loop_guaranteed_nonemptyb lo hi step ||
                      trn_life_compatb (tpas_life pas) (tpas_life pas1)) then
                    Some pas1
                  else None
              end
          end
      end
  | _ =>
      if forallb (trn_sbuf_tid_liveb (tpas_life pas)) (tile_stmt_used_tids st) then
        match trn_atomic_ops_static [] modes st with
        | None => None
        | Some ops =>
            match trn_lifecycle_run gen limit (tpas_life pas) ops with
            | None => None
            | Some life' => Some (mk_trn_pas life' (tpas_pl_rev pas))
            end
        end
      else None
  end.

Fixpoint trn_alloc_stmts (gen : trn_nc_gen) (limit : Z) (modes : list (string * bool))
    (stmts : list tile_stmt) (pas : trn_prog_alloc_state) : option trn_prog_alloc_state :=
  match stmts with
  | [] => Some pas
  | s :: rest =>
      match trn_alloc_stmt gen limit modes s pas with
      | Some pas1 => trn_alloc_stmts gen limit modes rest pas1
      | None => None
      end
  end.

Definition allocate_trn_tile_program (gen : trn_nc_gen) (tp : tile_program)
    : option trn_tile_placement :=
  let limit := trn_sbuf_part_bytes gen in
  if tp_alloc_names_unique_okb tp &&
     trn_lnc_cores_legalb gen (tp_lnc_cores tp) &&
     trn_tile_stmts_ports_legalb gen (tp_body tp) then
    match trn_alloc_stmts gen limit [] (tp_body tp) trn_pas_init with
    | None => None
    | Some pas' =>
        if trn_psum_all_emptyb (tls_psum_banks (tpas_life pas')) then
          Some (rev (tpas_pl_rev pas'))
        else None
    end
  else None.

Definition trn_pas_inv (limit : Z) (pas : trn_prog_alloc_state) : Prop :=
  NoDup (map fst (tpas_pl_rev pas)) /\
  Forall (fun entry =>
    match entry with
    | (_, r) => trn_sbuf_rect_validb limit r = true /\ Z.modulo (sbuf_f_byte_start r) 64 = 0
    end) (tpas_pl_rev pas).

Local Lemma trn_pas_init_inv : forall limit, trn_pas_inv limit trn_pas_init.
Proof. intro limit. split; constructor. Qed.

Local Fixpoint trn_alloc_stmt_inv (gen : trn_nc_gen) (limit : Z) (st : tile_stmt)
    {struct st} :
  forall modes pas pas',
    trn_pas_inv limit pas ->
    trn_alloc_stmt gen limit modes st pas = Some pas' ->
    trn_pas_inv limit pas' /\
    (forall x, In x (tpas_pl_rev pas) -> In x (tpas_pl_rev pas')).
Proof.
  destruct st; intros modes pas pas' [Hnd Hval] Hstep;
    cbn [trn_alloc_stmt] in Hstep;
    try (destruct (forallb (trn_sbuf_tid_liveb (tpas_life pas)) (tile_stmt_used_tids _)); [|discriminate];
         destruct (trn_atomic_ops_static [] modes _) as [ops|]; [|discriminate];
         destruct (trn_lifecycle_run gen limit (tpas_life pas) ops); [|discriminate];
         injection Hstep as <-; repeat split; auto).
  - (* TsAllocTile *)
    destruct (Nat.ltb 0%nat p_dim && negb (Nat.eqb (length f_dims) 0%nat) &&
              forallb (Nat.ltb 0%nat) f_dims); [|discriminate].
    destruct (lookup_trn_placement (tpas_pl_rev pas) tid) eqn:Hlk; [discriminate|].
    destruct (trn_first_fit_aligned64 limit (Z.of_nat p_dim)
                (Z.of_nat (tile_dims_prod f_dims) * tile_dtype_bytes dt)
                (tls_sbuf_live (tpas_life pas))) as [f_start|] eqn:Hff; [|discriminate].
    destruct (trn_lifecycle_stepb gen limit (tpas_life pas) _) as [life'|]; [|discriminate].
    injection Hstep as <-.
    pose proof (trn_first_fit_aligned64_spec _ _ _ _ _ Hff) as [Hrval Hmod].
    split; [split; cbn|].
    + constructor; [apply lookup_tid_assoc_none_not_in; exact Hlk | exact Hnd].
    + constructor; [split; [exact Hrval | exact Hmod] | exact Hval].
    + intros x Hx. right. exact Hx.
  - (* TsFor *)
    destruct (loop_iv_modes_pair modes iv lo body) as [[m0 mN]|]; [|discriminate].
    set (go := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                 : option trn_prog_alloc_state :=
                 match xs with
                 | [] => Some s0
                 | s :: r => match trn_alloc_stmt gen limit m s s0 with
                             | Some s1 => go m r s1 | None => None end
                 end) in *.
    assert (Hgo : forall m s0 s1,
              trn_pas_inv limit s0 -> go m body s0 = Some s1 ->
              trn_pas_inv limit s1 /\ (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1))).
    { clear Hstep pas pas' Hnd Hval m0 mN.
      induction body as [|hd tl IH]; intros m s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. split; [exact H0 | auto].
      - destruct (trn_alloc_stmt gen limit m hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd m s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH m sm s1 Hm Hg) as [H1 Hsub2].
        split; [exact H1 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))]. }
    destruct (go m0 body pas) as [pas1|] eqn:H1; [|discriminate].
    destruct (trn_tile_lifecycle_stmts gen limit (tpas_pl_rev pas1) mN body (tpas_life pas1));
      [|discriminate].
    destruct (_ && _); [|discriminate].
    injection Hstep as <-. exact (Hgo m0 pas pas1 (conj Hnd Hval) H1).
  - (* TsIf *)
    set (go := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                 : option trn_prog_alloc_state :=
                 match xs with
                 | [] => Some s0
                 | s :: r => match trn_alloc_stmt gen limit m s s0 with
                             | Some s1 => go m r s1 | None => None end
                 end) in *.
    assert (Htb : forall m s0 s1,
              trn_pas_inv limit s0 -> go m then_b s0 = Some s1 ->
              trn_pas_inv limit s1 /\ (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1))).
    { clear Hstep pas pas' Hnd Hval.
      induction then_b as [|hd tl IH]; intros m s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. split; [exact H0 | auto].
      - destruct (trn_alloc_stmt gen limit m hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd m s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH m sm s1 Hm Hg) as [H1 Hsub2].
        split; [exact H1 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))]. }
    assert (Heb : forall m s0 s1,
              trn_pas_inv limit s0 -> go m else_b s0 = Some s1 ->
              trn_pas_inv limit s1 /\ (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1))).
    { clear Htb Hstep pas pas' Hnd Hval.
      induction else_b as [|hd tl IH]; intros m s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. split; [exact H0 | auto].
      - destruct (trn_alloc_stmt gen limit m hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd m s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH m sm s1 Hm Hg) as [H1 Hsub2].
        split; [exact H1 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))]. }
    destruct (go modes then_b pas) as [pas_tb|] eqn:H1; [|discriminate].
    destruct (Htb modes pas pas_tb (conj Hnd Hval) H1) as [[Hnd1 Hval1] Hsub1].
    destruct (go modes else_b (mk_trn_pas (tpas_life pas) (tpas_pl_rev pas_tb)))
      as [pas_eb|] eqn:H2; [|discriminate].
    destruct (Heb modes (mk_trn_pas (tpas_life pas) (tpas_pl_rev pas_tb)) pas_eb
                (conj Hnd1 Hval1) H2) as [[Hnd2 Hval2] Hsub2].
    destruct (trn_life_compatb (tpas_life pas_tb) (tpas_life pas_eb)); [|discriminate].
    injection Hstep as <-.
    split; [split; assumption | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
Qed.

Local Lemma trn_alloc_stmts_inv : forall gen limit modes stmts pas pas',
  trn_pas_inv limit pas ->
  trn_alloc_stmts gen limit modes stmts pas = Some pas' ->
  trn_pas_inv limit pas' /\
  (forall x, In x (tpas_pl_rev pas) -> In x (tpas_pl_rev pas')).
Proof.
  intros gen limit modes stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hinv Hrun; cbn in Hrun.
  - injection Hrun as <-. split; [exact Hinv | auto].
  - destruct (trn_alloc_stmt gen limit modes s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (trn_alloc_stmt_inv gen limit s modes pas pas1 Hinv Hs) as [Hinv1 Hsub1].
    destruct (IH pas1 pas' Hinv1 Hrun) as [Hinv' Hsub2].
    split; [exact Hinv' | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
Qed.

Local Fixpoint trn_alloc_stmt_simulates (gen : trn_nc_gen) (limit : Z)
    (pl_full : trn_tile_placement) (st : tile_stmt) {struct st} :
  forall modes pas pas',
    NoDup (map fst pl_full) ->
    trn_pas_inv limit pas ->
    trn_alloc_stmt gen limit modes st pas = Some pas' ->
    (forall x, In x (tpas_pl_rev pas') -> In x pl_full) ->
    trn_tile_lifecycle_stmt gen limit pl_full modes st (tpas_life pas) =
      Some (tpas_life pas').
Proof.
  destruct st; intros modes pas pas' Hnd_full Hinv Hstep Hsub;
    cbn [trn_alloc_stmt trn_tile_lifecycle_stmt] in Hstep |- *;
    try match goal with
        | |- (if forallb _ (tile_stmt_used_tids ?s) then _ else _) = _ =>
            destruct (forallb (trn_sbuf_tid_liveb (tpas_life pas)) (tile_stmt_used_tids s)); [|discriminate];
            destruct (trn_atomic_ops_static [] modes s) as [ops|] eqn:Hops; [|discriminate];
            destruct (trn_lifecycle_run gen limit (tpas_life pas) ops) as [life'|] eqn:Hr; [|discriminate];
            injection Hstep as <-;
            replace (trn_atomic_ops_static pl_full modes s) with (Some ops) by (symmetry; exact Hops);
            exact Hr
        end.
  - (* TsAllocTile *)
    destruct (Nat.ltb 0%nat p_dim && negb (Nat.eqb (length f_dims) 0%nat) &&
              forallb (Nat.ltb 0%nat) f_dims); [|discriminate].
    destruct (lookup_trn_placement (tpas_pl_rev pas) tid); [discriminate|].
    destruct (trn_first_fit_aligned64 limit _ _ _) as [f_start|]; [|discriminate].
    set (r := {| sbuf_p_start := 0;
                 sbuf_p_len := Z.of_nat p_dim;
                 sbuf_f_byte_start := f_start;
                 sbuf_f_byte_len := Z.of_nat (tile_dims_prod f_dims) * tile_dtype_bytes dt |}) in *.
    destruct (trn_lifecycle_stepb gen limit (tpas_life pas) (OpSbufAlloc tid r zeroed))
      as [life'|] eqn:Hl; [|discriminate].
    injection Hstep as <-.
    assert (Hin : In (tid, r) pl_full) by (apply Hsub; left; reflexivity).
    assert (Hlk : lookup_trn_placement pl_full tid = Some r)
      by (apply in_nodup_lookup_tid_assoc; assumption).
    cbn [tile_stmt_used_tids forallb trn_atomic_ops_static]. rewrite Hlk. cbn [trn_lifecycle_run]. rewrite Hl. reflexivity.
  - (* TsFor *)
    destruct (loop_iv_modes_pair modes iv lo body) as [[m0 mN]|]; [|discriminate].
    set (go_a := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                   : option trn_prog_alloc_state :=
                   match xs with
                   | [] => Some s0
                   | s :: r => match trn_alloc_stmt gen limit m s s0 with
                               | Some s1 => go m r s1 | None => None end
                   end) in *.
    assert (Hgo : forall m s0 s1,
              trn_pas_inv limit s0 -> go_a m body s0 = Some s1 ->
              (forall x, In x (tpas_pl_rev s1) -> In x pl_full) ->
              trn_tile_lifecycle_stmts gen limit pl_full m body (tpas_life s0) =
                Some (tpas_life s1)).
    { clear Hstep Hsub Hinv pas pas' m0 mN.
      induction body as [|hd tl IH]; intros m s0 s1 H0 Hg Hs; cbn in Hg |- *.
      - injection Hg as <-. reflexivity.
      - destruct (trn_alloc_stmt gen limit m hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd m s0 sm H0 Hhd) as [Hm _].
        assert (Htl_sub : forall x, In x (tpas_pl_rev sm) -> In x (tpas_pl_rev s1)).
        { clear IH Hhd Hs H0 s0. revert sm s1 Hm Hg.
          induction tl as [|a rs IHrs]; intros u v Hu Hgv; cbn in Hgv; [injection Hgv as <-; auto|].
          destruct (trn_alloc_stmt gen limit m a u) as [w|] eqn:Ha; [|discriminate].
          destruct (trn_alloc_stmt_inv gen limit a m u w Hu Ha) as [Hw Hsub1].
          intros x Hx. exact (IHrs w v Hw Hgv x (Hsub1 x Hx)). }
        rewrite (trn_alloc_stmt_simulates gen limit pl_full hd m s0 sm Hnd_full H0 Hhd
                   (fun x Hx => Hs x (Htl_sub x Hx))).
        exact (IH m sm s1 Hm Hg Hs). }
    destruct (go_a m0 body pas) as [pas1|] eqn:H1; [|discriminate].
    destruct (trn_tile_lifecycle_stmts gen limit (tpas_pl_rev pas1) mN body (tpas_life pas1))
      as [life2|] eqn:H2; [|discriminate].
    destruct (trn_life_compatb (tpas_life pas1) life2 &&
              (loop_guaranteed_nonemptyb lo hi step ||
               trn_life_compatb (tpas_life pas) (tpas_life pas1))) eqn:Hcond; [|discriminate].
    injection Hstep as <-.
    rewrite trn_tile_lifecycle_go_eq.
    rewrite (Hgo m0 pas pas1 Hinv H1 Hsub).
    rewrite trn_tile_lifecycle_go_eq.
    rewrite (trn_tile_lifecycle_stmts_pl_extends gen limit (tpas_pl_rev pas1) pl_full
               mN body (tpas_life pas1) life2 Hnd_full Hsub H2).
    rewrite Hcond. reflexivity.
  - (* TsIf *)
    rewrite !trn_tile_lifecycle_go_eq.
    set (go_a := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                   : option trn_prog_alloc_state :=
                   match xs with
                   | [] => Some s0
                   | s :: r => match trn_alloc_stmt gen limit m s s0 with
                               | Some s1 => go m r s1 | None => None end
                   end) in *.
    assert (Htb : forall m s0 s1,
              trn_pas_inv limit s0 -> go_a m then_b s0 = Some s1 ->
              (forall x, In x (tpas_pl_rev s1) -> In x pl_full) ->
              trn_pas_inv limit s1 /\
              (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1)) /\
              trn_tile_lifecycle_stmts gen limit pl_full m then_b (tpas_life s0) =
                Some (tpas_life s1)).
    { clear Hstep Hsub Hinv pas pas'.
      induction then_b as [|hd tl IH]; intros m s0 s1 H0 Hg Hs; cbn in Hg |- *.
      - injection Hg as <-. split; [exact H0 | split; [auto | reflexivity]].
      - destruct (trn_alloc_stmt gen limit m hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd m s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH m sm s1 Hm Hg Hs) as [H1 [Hsub2 Hrun]].
        split; [exact H1 | split; [intros x Hx; exact (Hsub2 x (Hsub1 x Hx))|]].
        rewrite (trn_alloc_stmt_simulates gen limit pl_full hd m s0 sm Hnd_full H0 Hhd
                   (fun x Hx => Hs x (Hsub2 x Hx))).
        exact Hrun. }
    assert (Heb : forall m s0 s1,
              trn_pas_inv limit s0 -> go_a m else_b s0 = Some s1 ->
              (forall x, In x (tpas_pl_rev s1) -> In x pl_full) ->
              trn_pas_inv limit s1 /\
              (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1)) /\
              trn_tile_lifecycle_stmts gen limit pl_full m else_b (tpas_life s0) =
                Some (tpas_life s1)).
    { clear Htb Hstep Hsub Hinv pas pas'.
      induction else_b as [|hd tl IH]; intros m s0 s1 H0 Hg Hs; cbn in Hg |- *.
      - injection Hg as <-. split; [exact H0 | split; [auto | reflexivity]].
      - destruct (trn_alloc_stmt gen limit m hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd m s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH m sm s1 Hm Hg Hs) as [H1 [Hsub2 Hrun]].
        split; [exact H1 | split; [intros x Hx; exact (Hsub2 x (Hsub1 x Hx))|]].
        rewrite (trn_alloc_stmt_simulates gen limit pl_full hd m s0 sm Hnd_full H0 Hhd
                   (fun x Hx => Hs x (Hsub2 x Hx))).
        exact Hrun. }
    destruct (go_a modes then_b pas) as [pas_tb|] eqn:H1; [|discriminate].
    destruct (go_a modes else_b (mk_trn_pas (tpas_life pas) (tpas_pl_rev pas_tb)))
      as [pas_eb|] eqn:H2; [|discriminate].
    destruct (trn_life_compatb (tpas_life pas_tb) (tpas_life pas_eb)) eqn:Hcmp; [|discriminate].
    injection Hstep as <-.
    assert (Hinv_tb : trn_pas_inv limit (mk_trn_pas (tpas_life pas) (tpas_pl_rev pas_tb))).
    { clear Htb Heb H2 Hcmp Hsub Hnd_full.
      revert pas pas_tb Hinv H1.
      induction then_b as [|hd tl IH]; intros s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. exact H0.
      - destruct (trn_alloc_stmt gen limit modes hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd modes s0 sm H0 Hhd) as [Hm _].
        exact (IH sm s1 Hm Hg). }
    destruct (Heb modes (mk_trn_pas (tpas_life pas) (tpas_pl_rev pas_tb)) pas_eb Hinv_tb H2 Hsub)
      as [_ [Hsub_eb Hrun_eb]].
    cbn [tpas_life] in Hrun_eb.
    destruct (Htb modes pas pas_tb Hinv H1 (fun x Hx => Hsub x (Hsub_eb x Hx))) as [_ [_ Hrun_tb]].
    rewrite Hrun_tb, Hrun_eb, Hcmp. reflexivity.
Qed.

Local Lemma trn_alloc_stmts_simulates : forall gen limit pl_full modes stmts pas pas',
  NoDup (map fst pl_full) ->
  trn_pas_inv limit pas ->
  trn_alloc_stmts gen limit modes stmts pas = Some pas' ->
  (forall x, In x (tpas_pl_rev pas') -> In x pl_full) ->
  trn_tile_lifecycle_stmts gen limit pl_full modes stmts (tpas_life pas) =
    Some (tpas_life pas').
Proof.
  intros gen limit pl_full modes stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hnd Hinv Hrun Hsub; cbn in Hrun |- *.
  - injection Hrun as <-. reflexivity.
  - destruct (trn_alloc_stmt gen limit modes s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (trn_alloc_stmt_inv gen limit s modes pas pas1 Hinv Hs) as [Hinv1 _].
    destruct (trn_alloc_stmts_inv gen limit modes rest pas1 pas' Hinv1 Hrun) as [_ Hsub_rest].
    rewrite (trn_alloc_stmt_simulates gen limit pl_full s modes pas pas1 Hnd Hinv Hs
               (fun x Hx => Hsub x (Hsub_rest x Hx))).
    exact (IH pas1 pas' Hnd Hinv1 Hrun Hsub).
Qed.

Definition trn_tile_program_sound_prop (gen : trn_nc_gen) (tp : tile_program)
    (pl : trn_tile_placement) : Prop :=
  tp_buffer_names_unique_prop tp /\
  trn_lnc_cores_legalb gen (tp_lnc_cores tp) = true /\
  trn_tile_stmts_ports_legalb gen (tp_body tp) = true /\
  NoDup (map fst pl) /\
  Forall (fun entry =>
    match entry with
    | (_, r) =>
        trn_sbuf_rect_validb (trn_sbuf_part_bytes gen) r = true /\
        Z.modulo (sbuf_f_byte_start r) 64 = 0
    end) pl /\
  (exists st_s,
     trn_tile_lifecycle_run gen (trn_sbuf_part_bytes gen) pl (tp_body tp)
       trn_lifecycle_init = Some st_s /\
     trn_psum_all_emptyb (tls_psum_banks st_s) = true) /\
  trn_all_paths_stmts gen (trn_sbuf_part_bytes gen) pl (fun _ => None)
    (tp_body tp) trn_lifecycle_init
    (fun _ st_end =>
       trn_lifecycle_inv (trn_sbuf_part_bytes gen) st_end /\
       forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty).

Theorem allocate_trn_tile_program_sound : forall gen tp pl,
  allocate_trn_tile_program gen tp = Some pl ->
  trn_tile_program_sound_prop gen tp pl.
Proof.
  intros gen tp pl Halloc.
  unfold allocate_trn_tile_program in Halloc.
  destruct (tp_alloc_names_unique_okb tp) eqn:Huniq;
  destruct (trn_lnc_cores_legalb gen (tp_lnc_cores tp)) eqn:Hlnc;
  destruct (trn_tile_stmts_ports_legalb gen (tp_body tp)) eqn:Hports;
    cbn [andb] in Halloc; try discriminate.
  destruct (trn_alloc_stmts gen (trn_sbuf_part_bytes gen) [] (tp_body tp) trn_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  destruct (trn_psum_all_emptyb (tls_psum_banks (tpas_life pas'))) eqn:Hemp;
    [|discriminate].
  injection Halloc as <-.
  destruct (trn_alloc_stmts_inv gen (trn_sbuf_part_bytes gen) [] (tp_body tp)
              trn_pas_init pas' (trn_pas_init_inv _) Hrun) as [[Hnd_rev Hval_rev] _].
  assert (Hnd : NoDup (map fst (rev (tpas_pl_rev pas'))))
    by (apply nodup_map_fst_rev; exact Hnd_rev).
  assert (Hsim :
    trn_tile_lifecycle_run gen (trn_sbuf_part_bytes gen)
      (rev (tpas_pl_rev pas')) (tp_body tp) trn_lifecycle_init =
    Some (tpas_life pas')).
  { unfold trn_tile_lifecycle_run.
    apply (trn_alloc_stmts_simulates gen (trn_sbuf_part_bytes gen)
             (rev (tpas_pl_rev pas')) [] (tp_body tp) trn_pas_init pas');
      [exact Hnd | apply trn_pas_init_inv | exact Hrun|].
    intros x Hx. rewrite <- in_rev. exact Hx. }
  split; [exact (tp_alloc_names_unique_okb_sound tp Huniq)|].
  repeat split; try assumption.
  - apply Forall_rev. exact Hval_rev.
  - exists (tpas_life pas'). split; assumption.
  - assert (Hpaths :
      trn_all_paths_stmts gen (trn_sbuf_part_bytes gen) (rev (tpas_pl_rev pas'))
        (fun _ => None) (tp_body tp) trn_lifecycle_init
        (fun env_end st_end =>
           trn_lifecycle_inv (trn_sbuf_part_bytes gen) st_end /\
           trn_life_compatb (tpas_life pas') st_end = true /\
           iv_modes_env_agree [] env_end (fun _ => None))).
    { eapply trn_tile_lifecycle_stmts_all_paths_safe;
        [exact Hsim | apply trn_life_compatb_refl | apply trn_lifecycle_init_inv|].
      intros v b Hb. discriminate. }
    eapply (proj1 (proj2 (trn_all_paths_weaken _ _ _))); [exact Hpaths|].
    intros _ st_end [Hinv_e [Hc_e _]]. split; [exact Hinv_e|].
    apply trn_psum_all_emptyb_spec.
    rewrite <- (trn_psum_all_emptyb_compat _ _ Hc_e). exact Hemp.
Qed.

Local Fixpoint trn_alloc_stmt_ncv2_to_ncv3 (l1 l2 : Z) (st : tile_stmt) {struct st} :
  l1 <= l2 ->
  forall modes pas pas',
    trn_alloc_stmt TrnNCv2 l1 modes st pas = Some pas' ->
    trn_alloc_stmt TrnNCv3 l2 modes st pas = Some pas'.
Proof.
  destruct st; intros Hle modes pas pas' Hstep;
    cbn [trn_alloc_stmt] in *;
    try (destruct (forallb (trn_sbuf_tid_liveb (tpas_life pas)) (tile_stmt_used_tids _)); [|discriminate];
         destruct (trn_atomic_ops_static [] modes _) as [ops|]; [|discriminate];
         destruct (trn_lifecycle_run TrnNCv2 l1 (tpas_life pas) ops) as [life'|] eqn:Hr;
           [|discriminate];
         rewrite (trn_lifecycle_run_ncv2_to_ncv3 l1 l2 ops _ _ Hle Hr); exact Hstep).
  - (* TsAllocTile *)
    destruct (Nat.ltb 0%nat p_dim && negb (Nat.eqb (length f_dims) 0%nat) &&
              forallb (Nat.ltb 0%nat) f_dims); [|discriminate].
    destruct (lookup_trn_placement (tpas_pl_rev pas) tid); [discriminate|].
    destruct (trn_first_fit_aligned64 l1 _ _ _) as [f_start|] eqn:Hff; [|discriminate].
    rewrite (trn_first_fit_aligned64_mono l1 l2 _ _ _ _ Hle Hff).
    destruct (trn_lifecycle_stepb TrnNCv2 l1 (tpas_life pas) _) as [life'|] eqn:Hl; [|discriminate].
    rewrite (trn_lifecycle_stepb_ncv2_to_ncv3 l1 l2 _ _ _ Hle Hl). exact Hstep.
  - (* TsFor *)
    destruct (loop_iv_modes_pair modes iv lo body) as [[m0 mN]|]; [|discriminate].
    set (go1 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                  : option trn_prog_alloc_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_alloc_stmt TrnNCv2 l1 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    set (go2 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                  : option trn_prog_alloc_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_alloc_stmt TrnNCv3 l2 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    assert (Hgo : forall m s0 s1, go1 m body s0 = Some s1 -> go2 m body s0 = Some s1).
    { clear Hstep pas pas' m0 mN.
      induction body as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_alloc_stmt TrnNCv2 l1 m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 hd Hle m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    destruct (go1 m0 body pas) as [pas1|] eqn:H1; [|discriminate].
    rewrite (Hgo m0 pas pas1 H1).
    destruct (trn_tile_lifecycle_stmts TrnNCv2 l1 (tpas_pl_rev pas1) mN body (tpas_life pas1))
      as [life2|] eqn:H2; [|discriminate].
    rewrite (trn_tile_lifecycle_stmts_ncv2_to_ncv3 l1 l2 _ mN body _ life2 Hle H2).
    exact Hstep.
  - (* TsIf *)
    set (go1 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                  : option trn_prog_alloc_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_alloc_stmt TrnNCv2 l1 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    set (go2 := fix go (m : list (string * bool)) (xs : list tile_stmt) (s0 : trn_prog_alloc_state)
                  : option trn_prog_alloc_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match trn_alloc_stmt TrnNCv3 l2 m s s0 with
                              | Some s1 => go m r s1 | None => None end
                  end) in *.
    assert (Htb : forall m s0 s1, go1 m then_b s0 = Some s1 -> go2 m then_b s0 = Some s1).
    { clear Hstep pas pas'.
      induction then_b as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_alloc_stmt TrnNCv2 l1 m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 hd Hle m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    assert (Heb : forall m s0 s1, go1 m else_b s0 = Some s1 -> go2 m else_b s0 = Some s1).
    { clear Htb Hstep pas pas'.
      induction else_b as [|hd tl IH]; intros m s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_alloc_stmt TrnNCv2 l1 m hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 hd Hle m s0 sm Hhd).
      exact (IH m sm s1 Hg). }
    destruct (go1 modes then_b pas) as [pas_tb|] eqn:H1; [|discriminate].
    rewrite (Htb modes pas pas_tb H1).
    destruct (go1 modes else_b (mk_trn_pas (tpas_life pas) (tpas_pl_rev pas_tb)))
      as [pas_eb|] eqn:H2; [|discriminate].
    rewrite (Heb modes _ pas_eb H2). exact Hstep.
Qed.

Local Lemma trn_alloc_stmts_ncv2_to_ncv3 : forall l1 l2 modes stmts pas pas',
  l1 <= l2 ->
  trn_alloc_stmts TrnNCv2 l1 modes stmts pas = Some pas' ->
  trn_alloc_stmts TrnNCv3 l2 modes stmts pas = Some pas'.
Proof.
  intros l1 l2 modes stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hle Hrun; cbn in *; [exact Hrun|].
  destruct (trn_alloc_stmt TrnNCv2 l1 modes s pas) as [pas1|] eqn:Hs; [|discriminate].
  rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 s Hle modes pas pas1 Hs).
  exact (IH pas1 pas' Hle Hrun).
Qed.

Theorem allocate_trn_tile_program_ncv2_to_ncv3 : forall tp pl,
  allocate_trn_tile_program TrnNCv2 tp = Some pl ->
  allocate_trn_tile_program TrnNCv3 tp = Some pl.
Proof.
  intros tp pl H.
  unfold allocate_trn_tile_program in *.
  destruct (tp_alloc_names_unique_okb tp) eqn:Huniq;
  destruct (trn_lnc_cores_legalb TrnNCv2 (tp_lnc_cores tp)) eqn:Hlnc;
  destruct (trn_tile_stmts_ports_legalb TrnNCv2 (tp_body tp)) eqn:Hports;
    cbn [andb] in H; try discriminate.
  destruct (trn_alloc_stmts TrnNCv2 (trn_sbuf_part_bytes TrnNCv2) [] (tp_body tp) trn_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  assert (Hlnc3 : trn_lnc_cores_legalb TrnNCv3 (tp_lnc_cores tp) = true)
    by (cbn in *; rewrite Hlnc; reflexivity).
  pose proof (trn_tile_stmts_ports_legalb_ncv2_to_ncv3 _ Hports) as Hports3.
  pose proof (trn_alloc_stmts_ncv2_to_ncv3
                (trn_sbuf_part_bytes TrnNCv2) (trn_sbuf_part_bytes TrnNCv3)
                [] (tp_body tp) trn_pas_init pas'
                ltac:(cbn; unfold trn1_sbuf_partition_bytes, trn2_sbuf_partition_bytes; lia)
                Hrun) as Hrun3.
  rewrite Hlnc3, Hports3. cbn [andb]. rewrite Hrun3. exact H.
Qed.

Lemma trn_lifecycle_inv_disjoint_live_tiles : forall limit st id1 r1 z1 id2 r2 z2,
  trn_lifecycle_inv limit st ->
  In (id1, r1, z1) (tls_sbuf_live st) ->
  In (id2, r2, z2) (tls_sbuf_live st) ->
  id1 <> id2 ->
  sbuf_rect_disjointb r1 r2 = true /\
  (forall p f, ~ (sbuf_rect_contains r1 p f /\ sbuf_rect_contains r2 p f)).
Proof.
  intros limit st id1 r1 z1 id2 r2 z2 [Hval Hord] Hin1 Hin2 Hne.
  assert (Hpair : id1 <> id2 /\ sbuf_rect_disjointb r1 r2 = true).
  { refine (ForallOrdPairs_in_distinct
              (fun e1 e2 => match e1, e2 with
                            | (i1, x1, _), (i2, x2, _) => i1 <> i2 /\ sbuf_rect_disjointb x1 x2 = true
                            end)
              (tls_sbuf_live st) (id1, r1, z1) (id2, r2, z2) _ Hord Hin1 Hin2 _).
    - intros [[a1 b1] c1] [[a2 b2] c2] [H1 H2].
      split; [congruence | rewrite sbuf_rect_disjointb_sym; exact H2].
    - intro Heq. injection Heq. congruence. }
  destruct Hpair as [_ Hdisj].
  rewrite Forall_forall in Hval.
  pose proof (Hval (id1, r1, z1) Hin1) as Hv1.
  pose proof (Hval (id2, r2, z2) Hin2) as Hv2.
  unfold trn_sbuf_rect_validb in Hv1, Hv2.
  repeat rewrite Bool.andb_true_iff in Hv1, Hv2.
  repeat rewrite Z.ltb_lt in Hv1, Hv2.
  split; [exact Hdisj|].
  apply sbuf_rect_disjointb_spec; try exact Hdisj; intuition lia.
Qed.

Theorem allocate_trn_disjoint_live_tiles : forall gen tp pl,
  allocate_trn_tile_program gen tp = Some pl ->
  trn_all_paths_stmts gen (trn_sbuf_part_bytes gen) pl (fun _ => None) (tp_body tp)
    trn_lifecycle_init
    (fun _ st_end =>
       trn_lifecycle_inv (trn_sbuf_part_bytes gen) st_end /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_end b = PsumEmpty) /\
       (forall id1 r1 z1 id2 r2 z2,
          In (id1, r1, z1) (tls_sbuf_live st_end) ->
          In (id2, r2, z2) (tls_sbuf_live st_end) ->
          id1 <> id2 ->
          sbuf_rect_disjointb r1 r2 = true /\
          (forall p f, ~ (sbuf_rect_contains r1 p f /\ sbuf_rect_contains r2 p f)))) /\
  (forall st id1 r1 z1 id2 r2 z2,
     trn_lifecycle_inv (trn_sbuf_part_bytes gen) st ->
     In (id1, r1, z1) (tls_sbuf_live st) ->
     In (id2, r2, z2) (tls_sbuf_live st) ->
     id1 <> id2 ->
     sbuf_rect_disjointb r1 r2 = true /\
     (forall p f, ~ (sbuf_rect_contains r1 p f /\ sbuf_rect_contains r2 p f))).
Proof.
  intros gen tp pl Halloc.
  destruct (allocate_trn_tile_program_sound gen tp pl Halloc)
    as [_ [_ [_ [_ [_ [_ Hpaths]]]]]].
  split.
  - eapply (proj1 (proj2 (trn_all_paths_weaken _ _ _))); [exact Hpaths|].
    intros _ st_end [Hinv Hemp]. split; [exact Hinv | split; [exact Hemp|]].
    intros id1 r1 z1 id2 r2 z2 Hin1 Hin2 Hne.
    eapply trn_lifecycle_inv_disjoint_live_tiles; eassumption.
  - intros st id1 r1 z1 id2 r2 z2 Hinv Hin1 Hin2 Hne.
    eapply trn_lifecycle_inv_disjoint_live_tiles; eassumption.
Qed.

(** ** 7. Hardened TPU Loop-Invariant Monotonic 4096B-Aligned VMEM & DMA Allocator *)

Definition tpu_vmem_buf_eqb (b1 b2 : tpu_vmem_buf) : bool :=
  Z.eqb (tvb_byte_start b1) (tvb_byte_start b2) &&
  Z.eqb (tvb_byte_len b1) (tvb_byte_len b2).

Lemma tpu_vmem_buf_eqb_eq : forall b1 b2,
  tpu_vmem_buf_eqb b1 b2 = true <-> b1 = b2.
Proof.
  intros [s1 l1] [s2 l2]. unfold tpu_vmem_buf_eqb. cbn.
  rewrite Bool.andb_true_iff, !Z.eqb_eq.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

(** Monotonic live-VMEM compatibility: exact same live [(id, buf)] entries in
    the same order, and every buffer zeroed in [l1] remains zeroed in [l2]. *)
Fixpoint tpu_vmem_live_monob (l1 l2 : list (nat * tpu_vmem_buf * bool)) : bool :=
  match l1, l2 with
  | [], [] => true
  | (i1, b1, z1) :: t1, (i2, b2, z2) :: t2 =>
      Nat.eqb i1 i2 && tpu_vmem_buf_eqb b1 b2 && implb z1 z2 &&
      tpu_vmem_live_monob t1 t2
  | _, _ => false
  end.

Definition tpu_dma_sems_eqb (s1 s2 : Z -> tpu_dma_sem_state) : bool :=
  forallb (fun sem =>
    match s1 sem, s2 sem with
    | DmaIdle, DmaIdle => true
    | DmaInFlight b1 n1, DmaInFlight b2 n2 => Nat.eqb b1 b2 && Z.eqb n1 n2
    | _, _ => false
    end) tpu_dma_sem_ids.

Definition tpu_dma_state_monob (st1 st2 : tpu_dma_state) : bool :=
  tpu_vmem_live_monob (tds_vmem_live st1) (tds_vmem_live st2) &&
  tpu_dma_sems_eqb (tds_sems st1) (tds_sems st2).

Lemma tpu_vmem_live_monob_refl : forall l, tpu_vmem_live_monob l l = true.
Proof.
  induction l as [|[[i b] z] t IH]; cbn; [reflexivity|].
  rewrite Nat.eqb_refl, (proj2 (tpu_vmem_buf_eqb_eq b b) eq_refl).
  destruct z; cbn; exact IH.
Qed.

Lemma tpu_vmem_live_monob_trans : forall l1 l2 l3,
  tpu_vmem_live_monob l1 l2 = true ->
  tpu_vmem_live_monob l2 l3 = true ->
  tpu_vmem_live_monob l1 l3 = true.
Proof.
  induction l1 as [|[[i1 b1] z1] t1 IH];
  destruct l2 as [|[[i2 b2] z2] t2];
  destruct l3 as [|[[i3 b3] z3] t3]; cbn; intros H12 H23;
    try reflexivity; try discriminate.
  repeat rewrite Bool.andb_true_iff in H12, H23 |- *.
  destruct H12 as [[[Hi12 Hb12] Hz12] Ht12].
  destruct H23 as [[[Hi23 Hb23] Hz23] Ht23].
  apply Nat.eqb_eq in Hi12, Hi23.
  apply tpu_vmem_buf_eqb_eq in Hb12, Hb23. subst.
  repeat split; [apply Nat.eqb_refl | apply tpu_vmem_buf_eqb_eq; reflexivity | | eapply IH; eassumption].
  destruct z1, z2, z3; cbn in *; try discriminate; reflexivity.
Qed.

Lemma tpu_dma_sems_eqb_refl : forall s, tpu_dma_sems_eqb s s = true.
Proof.
  intro s. unfold tpu_dma_sems_eqb. apply forallb_forall. intros sem _.
  destruct (s sem); [reflexivity | rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity].
Qed.

Lemma tpu_dma_sems_eqb_spec : forall s1 s2,
  tpu_dma_sems_eqb s1 s2 = true <->
  forall sem, tpu_dma_sem_validb sem = true -> s1 sem = s2 sem.
Proof.
  intros s1 s2. unfold tpu_dma_sems_eqb. rewrite forallb_forall. split.
  - intros H sem Hsem.
    unfold tpu_dma_sem_validb, tpu_dma_sems in Hsem.
    rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Hsem.
    assert (Hin : In sem tpu_dma_sem_ids) by (cbn; lia).
    specialize (H sem Hin).
    destruct (s1 sem), (s2 sem); try discriminate; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. congruence.
  - intros H sem Hin.
    assert (Hsem : tpu_dma_sem_validb sem = true).
    { unfold tpu_dma_sem_validb, tpu_dma_sems.
      cbn in Hin. destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; reflexivity. }
    rewrite (H sem Hsem). destruct (s2 sem); [reflexivity | rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity].
Qed.

Lemma tpu_dma_state_monob_refl : forall st, tpu_dma_state_monob st st = true.
Proof.
  intro st. unfold tpu_dma_state_monob.
  rewrite tpu_vmem_live_monob_refl, tpu_dma_sems_eqb_refl. reflexivity.
Qed.

Lemma tpu_dma_state_monob_trans : forall s1 s2 s3,
  tpu_dma_state_monob s1 s2 = true ->
  tpu_dma_state_monob s2 s3 = true ->
  tpu_dma_state_monob s1 s3 = true.
Proof.
  intros s1 s2 s3 H12 H23.
  unfold tpu_dma_state_monob in *.
  apply Bool.andb_true_iff in H12 as [Hl12 Hs12].
  apply Bool.andb_true_iff in H23 as [Hl23 Hs23].
  rewrite tpu_dma_sems_eqb_spec in Hs12, Hs23.
  apply Bool.andb_true_iff. split; [eapply tpu_vmem_live_monob_trans; eassumption|].
  apply tpu_dma_sems_eqb_spec. intros sem Hsem. rewrite Hs12, Hs23; auto.
Qed.

Local Lemma tpu_vmem_find_mono : forall id l1 l2 b z1,
  tpu_vmem_live_monob l1 l2 = true ->
  vmem_find id l1 = Some (b, z1) ->
  exists z2, vmem_find id l2 = Some (b, z2) /\ implb z1 z2 = true.
Proof.
  intros id l1. induction l1 as [|[[i1 b1] u1] t1 IH]; destruct l2 as [|[[i2 b2] u2] t2];
    intros b z1 Hm Hf; cbn in Hm, Hf; try discriminate.
  repeat rewrite Bool.andb_true_iff in Hm.
  destruct Hm as [[[Hi Hb] Hz] Ht].
  apply Nat.eqb_eq in Hi. apply tpu_vmem_buf_eqb_eq in Hb. subst.
  cbn. destruct (Nat.eqb i2 id).
  - injection Hf as <- <-. exists u2. split; [reflexivity | exact Hz].
  - exact (IH t2 b z1 Ht Hf).
Qed.

Local Lemma tpu_vmem_id_liveb_mono : forall id l1 l2,
  tpu_vmem_live_monob l1 l2 = true ->
  vmem_id_liveb id l1 = vmem_id_liveb id l2.
Proof.
  intros id l1. unfold vmem_id_liveb.
  induction l1 as [|[[i1 b1] u1] t1 IH]; destruct l2 as [|[[i2 b2] u2] t2];
    cbn; intro Hm; try reflexivity; try discriminate.
  repeat rewrite Bool.andb_true_iff in Hm. destruct Hm as [[[Hi _] _] Ht].
  apply Nat.eqb_eq in Hi. subst. rewrite (IH t2 Ht). reflexivity.
Qed.

Local Lemma tpu_vmem_disjoint_allb_mono : forall b l1 l2,
  tpu_vmem_live_monob l1 l2 = true ->
  vmem_disjoint_allb b l1 = vmem_disjoint_allb b l2.
Proof.
  intros b l1. unfold vmem_disjoint_allb.
  induction l1 as [|[[i1 b1] u1] t1 IH]; destruct l2 as [|[[i2 b2] u2] t2];
    cbn; intro Hm; try reflexivity; try discriminate.
  repeat rewrite Bool.andb_true_iff in Hm. destruct Hm as [[[_ Hb] _] Ht].
  apply tpu_vmem_buf_eqb_eq in Hb. subst. rewrite (IH t2 Ht). reflexivity.
Qed.

Local Lemma tpu_vmem_mark_zeroed_mono : forall id l1 l2,
  tpu_vmem_live_monob l1 l2 = true ->
  tpu_vmem_live_monob (vmem_mark_zeroed id l1) (vmem_mark_zeroed id l2) = true.
Proof.
  intros id l1. unfold vmem_mark_zeroed.
  induction l1 as [|[[i1 b1] u1] t1 IH]; destruct l2 as [|[[i2 b2] u2] t2];
    cbn; intro Hm; try reflexivity; try discriminate.
  repeat rewrite Bool.andb_true_iff in Hm |- *.
  destruct Hm as [[[Hi Hb] Hz] Ht]. apply Nat.eqb_eq in Hi. subst.
  repeat split; [apply Nat.eqb_refl | exact Hb | | apply IH; exact Ht].
  destruct (Nat.eqb i2 id); [reflexivity | exact Hz].
Qed.

Local Lemma tpu_vmem_remove_id_mono : forall id l1 l2,
  tpu_vmem_live_monob l1 l2 = true ->
  tpu_vmem_live_monob (vmem_remove_id id l1) (vmem_remove_id id l2) = true.
Proof.
  intros id l1. unfold vmem_remove_id.
  induction l1 as [|[[i1 b1] u1] t1 IH]; destruct l2 as [|[[i2 b2] u2] t2];
    cbn; intro Hm; try reflexivity; try discriminate.
  repeat rewrite Bool.andb_true_iff in Hm.
  destruct Hm as [[[Hi Hb] Hz] Ht]. apply Nat.eqb_eq in Hi. subst.
  destruct (negb (Nat.eqb i2 id)); cbn; [|apply IH; exact Ht].
  rewrite Nat.eqb_refl, Hb, Hz. apply IH. exact Ht.
Qed.

Local Lemma tpu_dma_buf_in_flightb_eq : forall bid s1 s2,
  tpu_dma_sems_eqb s1 s2 = true ->
  dma_buf_in_flightb bid s1 = dma_buf_in_flightb bid s2.
Proof.
  intros bid s1 s2 Hs. rewrite tpu_dma_sems_eqb_spec in Hs.
  unfold dma_buf_in_flightb, tpu_dma_sem_ids.
  assert (Hext : forall l,
    Forall (fun s => tpu_dma_sem_validb s = true) l ->
    existsb (fun s => match s1 s with DmaInFlight b _ => Nat.eqb b bid | DmaIdle => false end) l =
    existsb (fun s => match s2 s with DmaInFlight b _ => Nat.eqb b bid | DmaIdle => false end) l).
  { induction l as [|a r IH]; intro Hfa; cbn; [reflexivity|].
    inversion Hfa as [|? ? Ha Hr]; subst.
    rewrite (Hs a Ha), (IH Hr). reflexivity. }
  apply Hext. repeat constructor.
Qed.

Lemma tpu_dma_stepb_zeroed_mono : forall limit op st1 st2 st1',
  tpu_dma_state_monob st1 st2 = true ->
  tpu_dma_stepb limit st1 op = Some st1' ->
  exists st2',
    tpu_dma_stepb limit st2 op = Some st2' /\
    tpu_dma_state_monob st1' st2' = true.
Proof.
  intros limit op st1 st2 st1' Hm Hstep.
  unfold tpu_dma_state_monob in Hm.
  apply Bool.andb_true_iff in Hm as [Hl Hs].
  destruct op as [id b z | id | id req | id | sem bid bytes | sem]; cbn [tpu_dma_stepb] in Hstep |- *.
  - rewrite <- (tpu_vmem_id_liveb_mono id _ _ Hl), <- (tpu_vmem_disjoint_allb_mono b _ _ Hl).
    destruct (tpu_vmem_buf_validb limit b && negb (vmem_id_liveb id (tds_vmem_live st1)) &&
              vmem_disjoint_allb b (tds_vmem_live st1)); [|discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    unfold tpu_dma_state_monob. cbn [tds_vmem_live tds_sems tpu_vmem_live_monob].
    rewrite Nat.eqb_refl, (proj2 (tpu_vmem_buf_eqb_eq b b) eq_refl), Hl, Hs.
    destruct z; reflexivity.
  - rewrite <- (tpu_vmem_id_liveb_mono id _ _ Hl), <- (tpu_dma_buf_in_flightb_eq id _ _ Hs).
    destruct (vmem_id_liveb id (tds_vmem_live st1) && negb (dma_buf_in_flightb id (tds_sems st1)));
      [|discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    unfold tpu_dma_state_monob. cbn [tds_vmem_live tds_sems].
    rewrite (tpu_vmem_mark_zeroed_mono id _ _ Hl), Hs. reflexivity.
  - destruct (vmem_find id (tds_vmem_live st1)) as [[b z1]|] eqn:Hf1; [|discriminate].
    destruct (tpu_vmem_find_mono id _ _ b z1 Hl Hf1) as [z2 [Hf2 Hz]].
    rewrite Hf2, <- (tpu_dma_buf_in_flightb_eq id _ _ Hs).
    destruct (negb (dma_buf_in_flightb id (tds_sems st1))) eqn:Hfl; [|discriminate].
    destruct (negb req || z1) eqn:Hz1; cbn in Hstep; [|discriminate].
    assert (Hz2 : (negb req || z2) = true)
      by (destruct req, z1, z2; cbn in *; try discriminate; reflexivity).
    rewrite Hz2. injection Hstep as <-.
    exists st2. split; [reflexivity|].
    unfold tpu_dma_state_monob. rewrite Hl, Hs. reflexivity.
  - rewrite <- (tpu_vmem_id_liveb_mono id _ _ Hl), <- (tpu_dma_buf_in_flightb_eq id _ _ Hs).
    destruct (vmem_id_liveb id (tds_vmem_live st1) && negb (dma_buf_in_flightb id (tds_sems st1)));
      [|discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    unfold tpu_dma_state_monob. cbn [tds_vmem_live tds_sems].
    rewrite (tpu_vmem_remove_id_mono id _ _ Hl), Hs. reflexivity.
  - destruct (tpu_dma_sem_validb sem) eqn:Hsem; [|discriminate].
    pose proof (proj1 (tpu_dma_sems_eqb_spec _ _) Hs sem Hsem) as Hseq.
    rewrite <- Hseq.
    destruct (tds_sems st1 sem); [|discriminate].
    destruct (vmem_find bid (tds_vmem_live st1)) as [[b z1]|] eqn:Hf1; [|discriminate].
    destruct (tpu_vmem_find_mono bid _ _ b z1 Hl Hf1) as [z2 [Hf2 _]].
    rewrite Hf2, <- (tpu_dma_buf_in_flightb_eq bid _ _ Hs).
    destruct ((0 <? bytes) && (bytes <=? tvb_byte_len b) &&
              negb (dma_buf_in_flightb bid (tds_sems st1))); [|discriminate].
    injection Hstep as <-. eexists. split; [reflexivity|].
    unfold tpu_dma_state_monob. cbn [tds_vmem_live tds_sems]. rewrite Hl. cbn [andb].
    apply tpu_dma_sems_eqb_spec. intros sem' Hsem'.
    unfold dma_sem_update. destruct (Z.eqb sem' sem); [reflexivity|].
    apply (proj1 (tpu_dma_sems_eqb_spec _ _) Hs); exact Hsem'.
  - destruct (tpu_dma_sem_validb sem) eqn:Hsem; [|discriminate].
    pose proof (proj1 (tpu_dma_sems_eqb_spec _ _) Hs sem Hsem) as Hseq.
    rewrite <- Hseq.
    destruct (tds_sems st1 sem); [discriminate|].
    injection Hstep as <-. eexists. split; [reflexivity|].
    unfold tpu_dma_state_monob. cbn [tds_vmem_live tds_sems]. rewrite Hl. cbn [andb].
    apply tpu_dma_sems_eqb_spec. intros sem' Hsem'.
    unfold dma_sem_update. destruct (Z.eqb sem' sem); [reflexivity|].
    apply (proj1 (tpu_dma_sems_eqb_spec _ _) Hs); exact Hsem'.
Qed.

Lemma tpu_dma_run_zeroed_mono : forall limit ops st1 st2 st1',
  tpu_dma_state_monob st1 st2 = true ->
  tpu_dma_run limit st1 ops = Some st1' ->
  exists st2',
    tpu_dma_run limit st2 ops = Some st2' /\
    tpu_dma_state_monob st1' st2' = true.
Proof.
  intros limit ops.
  induction ops as [|op rest IH]; intros st1 st2 st1' Hm Hrun; cbn in Hrun |- *.
  - injection Hrun as <-. exists st2. split; [reflexivity | exact Hm].
  - destruct (tpu_dma_stepb limit st1 op) as [m1|] eqn:Hs1; [|discriminate].
    destruct (tpu_dma_stepb_zeroed_mono limit op st1 st2 m1 Hm Hs1) as [m2 [Hs2 Hmm]].
    rewrite Hs2. exact (IH m1 m2 st1' Hmm Hrun).
Qed.

Lemma tpu_dma_all_idleb_of_sems_eq : forall s1 s2,
  tpu_dma_sems_eqb s1 s2 = true ->
  tpu_dma_all_idleb s1 = tpu_dma_all_idleb s2.
Proof.
  intros s1 s2 Hs. rewrite tpu_dma_sems_eqb_spec in Hs.
  unfold tpu_dma_all_idleb, tpu_dma_sem_ids.
  assert (Hext : forall l,
    Forall (fun s => tpu_dma_sem_validb s = true) l ->
    forallb (fun s => match s1 s with DmaIdle => true | _ => false end) l =
    forallb (fun s => match s2 s with DmaIdle => true | _ => false end) l).
  { induction l as [|a r IH]; intro Hfa; cbn; [reflexivity|].
    inversion Hfa as [|? ? Ha Hr]; subst.
    rewrite (Hs a Ha), (IH Hr). reflexivity. }
  apply Hext. repeat constructor.
Qed.

Definition tpu_shape_validb (p_dim : nat) (f_dims : list nat) : bool :=
  Nat.ltb 0%nat p_dim &&
  Nat.leb (length f_dims) 1%nat &&
  forallb (Nat.ltb 0%nat) f_dims.

Definition tpu_mxu_dims_validb (gen : tpu_gen) (m k n : nat) : bool :=
  let mxu := tpu_mxu_dim gen in
  (1 <=? Z.of_nat m) && (Z.of_nat m <=? mxu) &&
  (1 <=? Z.of_nat k) && (Z.of_nat k <=? mxu) &&
  (1 <=? Z.of_nat n) && (Z.of_nat n <=? mxu).

Definition tile_ref_is_tileb (r : tile_ref) : bool :=
  match tr_id r with
  | TbrTile _ _ => true
  | _ => false
  end.

Definition tpu_dims_opt_validb (dims_opt : option (nat * nat)) : bool :=
  match dims_opt with
  | Some (r, c) => Nat.ltb 0%nat r && Nat.ltb 0%nat c
  | None => true
  end.

Fixpoint tpu_tile_stmt_validb (gen : tpu_gen) (top_level : bool) (st : tile_stmt)
    {struct st} : bool :=
  match st with
  | TsAllocTile _ _ p_dim f_dims _ _ =>
      top_level && tpu_shape_validb p_dim f_dims
  | TsZeroTile _ _ | TsFreeTile _ | TsAllocAccum _ _ _ _ | TsLet _ _ => true
  | TsFor _ _ _ _ _ body =>
      forallb (tpu_tile_stmt_validb gen false) body
  | TsIf _ _ _ => false
  | TsHbmLoad dst _ p_len _ _ =>
      tile_ref_is_tileb dst && Nat.ltb 0%nat p_len
  | TsHbmStore _ src p_len _ =>
      tile_ref_is_tileb src && Nat.ltb 0%nat p_len
  | TsContraction _ acc lhs rhs m k n _ _ double_row =>
      tile_ref_is_tileb acc && tile_ref_is_tileb lhs && tile_ref_is_tileb rhs &&
      tpu_mxu_dims_validb gen m k n && negb double_row
  | TsAccumDrain _ _ _ _ _ _ _ => true
  | TsTranspose _ _ _ _ rows cols _ _ =>
      Nat.ltb 0%nat rows && Nat.ltb 0%nat cols
  | TsRowReduce _ _ _ axis p f =>
      (Nat.eqb axis 0%nat || Nat.eqb axis 1%nat) &&
      Nat.ltb 0%nat p && Nat.ltb 0%nat f
  | TsBroadcastRow _ _ p f _ =>
      Nat.ltb 0%nat p && Nat.ltb 0%nat f
  | TsElemBinary _ _ _ _ dims_opt
  | TsElemScalar _ _ _ _ _ _ dims_opt
  | TsFillScalar _ _ dims_opt
  | TsElemLut _ _ _ _ _ _ dims_opt
  | TsElemUnaryExact _ _ _ _ dims_opt =>
      tpu_dims_opt_validb dims_opt
  | TsActReduce _ _ _ _ _ _ _ _ => false
  | TsCausalMask _ _ _ _ _ => false
  | TsAffineScan _ _ _ _ _ _ _ _ => false
  | TsCoreBarrier _ => false
  end.

Definition tpu_tile_stmts_validb (gen : tpu_gen) (top_level : bool)
    (stmts : list tile_stmt) : bool :=
  forallb (tpu_tile_stmt_validb gen top_level) stmts.

Local Fixpoint tpu_tile_stmt_validb_v5e_to_v6e (top_level : bool) (st : tile_stmt)
    {struct st} :
  tpu_tile_stmt_validb TpuV5e top_level st = true ->
  tpu_tile_stmt_validb TpuV6e top_level st = true.
Proof.
  destruct st; cbn; intro H; try exact H.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split;
      [apply tpu_tile_stmt_validb_v5e_to_v6e; exact H1 | apply IH; exact H2].
  - unfold tpu_mxu_dims_validb in *. cbn in *.
    repeat rewrite Bool.andb_true_iff in *.
    repeat rewrite Z.leb_le in *.
    intuition lia.
Qed.

Lemma tpu_tile_stmts_validb_v5e_to_v6e : forall top_level stmts,
  tpu_tile_stmts_validb TpuV5e top_level stmts = true ->
  tpu_tile_stmts_validb TpuV6e top_level stmts = true.
Proof.
  intros top_level stmts. unfold tpu_tile_stmts_validb.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply tpu_tile_stmt_validb_v5e_to_v6e; exact H1 | apply IH; exact H2].
Qed.

Definition tpu_invalid_buf : tpu_vmem_buf :=
  {| tvb_byte_start := 0; tvb_byte_len := 0 |}.

Definition tile_ref_tpu_use_req (require_zeroed : bool) (r : tile_ref) : list tpu_dma_op :=
  match tr_id r with
  | TbrTile tid _ => [OpVmemUse tid require_zeroed]
  | _ => []
  end.

Definition tile_ref_tpu_use (r : tile_ref) : list tpu_dma_op :=
  tile_ref_tpu_use_req false r.

Definition tile_scalar_tpu_use (sc : tile_scalar) : list tpu_dma_op :=
  match sc with
  | TscRef r => tile_ref_tpu_use r
  | _ => []
  end.

Definition tile_scalar_opt_tpu_use (o : option tile_scalar) : list tpu_dma_op :=
  match o with
  | Some sc => tile_scalar_tpu_use sc
  | None => []
  end.

Definition tpu_atomic_dma_ops (pl : tpu_tile_placement) (st : tile_stmt)
    : option (list tpu_dma_op) :=
  match st with
  | TsAllocTile tid _ _ _ _ zeroed =>
      match lookup_tpu_placement pl tid with
      | Some b => Some [OpVmemAlloc tid b zeroed]
      | None => None
      end
  | TsZeroTile tid _ => Some [OpVmemZero tid]
  | TsFreeTile tid => Some [OpVmemFree tid]
  | TsAllocAccum _ _ _ _ | TsLet _ _ => Some []
  | TsFor _ _ _ _ _ _ => None
  | TsIf _ _ _ | TsActReduce _ _ _ _ _ _ _ _ | TsCausalMask _ _ _ _ _
  | TsAffineScan _ _ _ _ _ _ _ _ | TsCoreBarrier _ => None
  | TsHbmLoad dst _ _ _ zero_pad =>
      match tr_id dst with
      | TbrTile tid _ =>
          match lookup_tpu_placement pl tid with
          | Some buf =>
              Some (if zero_pad then
                      [OpVmemZero tid; OpDmaStart 0 tid (tvb_byte_len buf); OpDmaWait 0]
                    else
                      [OpDmaStart 0 tid (tvb_byte_len buf); OpDmaWait 0])
          | None => None
          end
      | _ => None
      end
  | TsHbmStore _ src _ _ =>
      match tr_id src with
      | TbrTile tid _ =>
          match lookup_tpu_placement pl tid with
          | Some buf => Some [OpDmaStart 0 tid (tvb_byte_len buf); OpDmaWait 0]
          | None => None
          end
      | _ => None
      end
  | TsContraction _ acc lhs rhs _ _ _ _ _ _ =>
      Some (tile_ref_tpu_use_req true lhs ++ tile_ref_tpu_use_req true rhs ++ tile_ref_tpu_use_req false acc)
  | TsAccumDrain dst _ _ _ _ _ _ => Some (tile_ref_tpu_use dst)
  | TsTranspose _ _ dst src _ _ _ _ =>
      Some (tile_ref_tpu_use src ++ tile_ref_tpu_use dst)
  | TsRowReduce dst src _ _ _ _ =>
      Some (tile_ref_tpu_use src ++ tile_ref_tpu_use dst)
  | TsBroadcastRow dst src _ _ _ =>
      Some (tile_ref_tpu_use src ++ tile_ref_tpu_use dst)
  | TsElemBinary dst lhs rhs _ _ =>
      Some (tile_ref_tpu_use lhs ++ tile_ref_tpu_use rhs ++ tile_ref_tpu_use dst)
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      Some (tile_ref_tpu_use src ++ tile_scalar_tpu_use c0 ++
            (match op1_opt with Some (_, c1) => tile_scalar_tpu_use c1 | None => [] end) ++
            tile_ref_tpu_use dst)
  | TsFillScalar dst c0 _ =>
      Some (tile_scalar_tpu_use c0 ++ tile_ref_tpu_use dst)
  | TsElemLut dst src _ sc_opt dom_opt _ _ =>
      Some (tile_ref_tpu_use src ++ tile_scalar_opt_tpu_use sc_opt ++
            (match dom_opt with
             | Some (lo, hi) => tile_scalar_tpu_use lo ++ tile_scalar_tpu_use hi
             | None => []
             end) ++
            tile_ref_tpu_use dst)
  | TsElemUnaryExact dst src _ _ _ =>
      Some (tile_ref_tpu_use src ++ tile_ref_tpu_use dst)
  end.

(** Structured loop-invariant TPU DMA lifecycle checker. *)
Fixpoint tpu_tile_dma_stmt (limit : Z) (pl : tpu_tile_placement) (st : tile_stmt)
    (dma0 : tpu_dma_state) {struct st} : option tpu_dma_state :=
  let fix go (xs : list tile_stmt) (s0 : tpu_dma_state) {struct xs}
      : option tpu_dma_state :=
    match xs with
    | [] => Some s0
    | s :: rest =>
        match tpu_tile_dma_stmt limit pl s s0 with
        | Some s1 => go rest s1
        | None => None
        end
    end in
  match st with
  | TsFor _ lo hi step _ body =>
      if tpu_dma_all_idleb (tds_sems dma0) then
        match go body dma0 with
        | None => None
        | Some dma1 =>
            if tpu_dma_all_idleb (tds_sems dma1) &&
               tpu_vmem_live_monob (tds_vmem_live dma0) (tds_vmem_live dma1) then
              Some (if loop_guaranteed_nonemptyb lo hi step then dma1 else dma0)
            else None
        end
      else None
  | _ =>
      match tpu_atomic_dma_ops pl st with
      | None => None
      | Some ops => tpu_dma_run limit dma0 ops
      end
  end.

Fixpoint tpu_tile_dma_stmts (limit : Z) (pl : tpu_tile_placement)
    (stmts : list tile_stmt) (dma0 : tpu_dma_state) : option tpu_dma_state :=
  match stmts with
  | [] => Some dma0
  | s :: rest =>
      match tpu_tile_dma_stmt limit pl s dma0 with
      | Some dma1 => tpu_tile_dma_stmts limit pl rest dma1
      | None => None
      end
  end.

Local Lemma tpu_tile_dma_go_eq : forall limit pl stmts dma0,
  (fix go (xs : list tile_stmt) (s0 : tpu_dma_state) : option tpu_dma_state :=
     match xs with
     | [] => Some s0
     | s :: rest =>
         match tpu_tile_dma_stmt limit pl s s0 with
         | Some s1 => go rest s1
         | None => None
         end
     end) stmts dma0 =
  tpu_tile_dma_stmts limit pl stmts dma0.
Proof.
  intros limit pl stmts.
  induction stmts as [|s rest IH]; intro dma0; cbn; [reflexivity|].
  destruct (tpu_tile_dma_stmt limit pl s dma0); [apply IH | reflexivity].
Qed.

(** All-paths concrete DMA safety predicate for TPU programs over every concrete
    loop trip count consistent with [(lo, hi, step)], verifying every iteration
    starts and ends with all 8 DMA semaphores [DmaIdle] and preserves [tpu_dma_inv]. *)
Inductive tpu_all_paths_stmt (limit : Z) (pl : tpu_tile_placement)
    : tile_stmt -> tpu_dma_state -> (tpu_dma_state -> Prop) -> Prop :=
| TpuTapAtomic : forall st_ir st0 ops st1 P,
    tpu_atomic_dma_ops pl st_ir = Some ops ->
    tpu_dma_run limit st0 ops = Some st1 ->
    tpu_dma_inv limit st1 ->
    P st1 ->
    tpu_all_paths_stmt limit pl st_ir st0 P
| TpuTapFor : forall iv lo hi step kind body st0 P,
    (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st0 sem = DmaIdle) ->
    (forall l h s,
       tix_consistent_with lo l ->
       tix_consistent_with hi h ->
       tix_consistent_with step s ->
       0 < s ->
       tpu_all_paths_for limit pl (tile_for_trip_count l h s) body st0 P) ->
    tpu_all_paths_stmt limit pl (TsFor iv lo hi step kind body) st0 P

with tpu_all_paths_stmts (limit : Z) (pl : tpu_tile_placement)
    : list tile_stmt -> tpu_dma_state -> (tpu_dma_state -> Prop) -> Prop :=
| TpuTapNil : forall st0 P,
    tpu_dma_inv limit st0 ->
    P st0 ->
    tpu_all_paths_stmts limit pl [] st0 P
| TpuTapCons : forall s rest st0 Q P,
    tpu_all_paths_stmt limit pl s st0 Q ->
    (forall st1, Q st1 -> tpu_all_paths_stmts limit pl rest st1 P) ->
    tpu_all_paths_stmts limit pl (s :: rest) st0 P

with tpu_all_paths_for (limit : Z) (pl : tpu_tile_placement)
    : nat -> list tile_stmt -> tpu_dma_state -> (tpu_dma_state -> Prop) -> Prop :=
| TpuTapForDone : forall body st0 P,
    tpu_dma_inv limit st0 ->
    (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st0 sem = DmaIdle) ->
    P st0 ->
    tpu_all_paths_for limit pl 0%nat body st0 P
| TpuTapForStep : forall rem body st0 Q P,
    (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st0 sem = DmaIdle) ->
    tpu_all_paths_stmts limit pl body st0 Q ->
    (forall st1, Q st1 ->
       forall sem, tpu_dma_sem_validb sem = true -> tds_sems st1 sem = DmaIdle) ->
    (forall st1, Q st1 -> tpu_all_paths_for limit pl rem body st1 P) ->
    tpu_all_paths_for limit pl (S rem) body st0 P.

Local Fixpoint tpu_tile_dma_stmt_all_paths_safe (limit : Z) (pl : tpu_tile_placement)
    (st : tile_stmt) {struct st} :
  forall d_s d_s' d_d,
    tpu_tile_dma_stmt limit pl st d_s = Some d_s' ->
    tpu_dma_state_monob d_s d_d = true ->
    tpu_dma_inv limit d_d ->
    tpu_all_paths_stmt limit pl st d_d
      (fun d_end => tpu_dma_inv limit d_end /\ tpu_dma_state_monob d_s' d_end = true).
Proof.
  destruct st; intros d_s d_s' d_d Hchk Hm Hinv; cbn [tpu_tile_dma_stmt] in Hchk;
    try (destruct (tpu_atomic_dma_ops pl _) as [ops|] eqn:Hops; [|discriminate];
         destruct (tpu_dma_run_zeroed_mono limit ops d_s d_d d_s' Hm Hchk) as [d_d' [Hrun_d Hm']];
         assert (Hinv' : tpu_dma_inv limit d_d')
           by (eapply tpu_dma_run_preserves_inv; eassumption);
         eapply TpuTapAtomic; [exact Hops | exact Hrun_d | exact Hinv' | split; assumption]).
  (* TsFor *)
  destruct (tpu_dma_all_idleb (tds_sems d_s)) eqn:Hidle0; [|discriminate].
  rewrite tpu_tile_dma_go_eq in Hchk.
  destruct (tpu_tile_dma_stmts limit pl body d_s) as [d1|] eqn:Hbody; [|discriminate].
  destruct (tpu_dma_all_idleb (tds_sems d1) &&
            tpu_vmem_live_monob (tds_vmem_live d_s) (tds_vmem_live d1)) eqn:Hinv_b;
    [|discriminate].
  apply Bool.andb_true_iff in Hinv_b as [Hidle1 Hlive_m].
  injection Hchk as <-.
  assert (Hm01 : tpu_dma_state_monob d_s d1 = true).
  { unfold tpu_dma_state_monob. rewrite Hlive_m. cbn.
    apply tpu_dma_sems_eqb_spec. intros sem Hsem.
    rewrite (tpu_dma_all_idleb_spec _ Hidle0 sem Hsem),
            (tpu_dma_all_idleb_spec _ Hidle1 sem Hsem). reflexivity. }
  assert (Hidle_d : forall sem, tpu_dma_sem_validb sem = true -> tds_sems d_d sem = DmaIdle).
  { apply tpu_dma_all_idleb_spec.
    unfold tpu_dma_state_monob in Hm. apply Bool.andb_true_iff in Hm as [_ Hs].
    rewrite <- (tpu_dma_all_idleb_of_sems_eq _ _ Hs). exact Hidle0. }
  assert (Hbody_safe : forall ds ds' dd,
            tpu_tile_dma_stmts limit pl body ds = Some ds' ->
            tpu_dma_state_monob ds dd = true ->
            tpu_dma_inv limit dd ->
            tpu_all_paths_stmts limit pl body dd
              (fun d_end => tpu_dma_inv limit d_end /\ tpu_dma_state_monob ds' d_end = true)).
  { clear Hidle0 Hbody Hidle1 Hlive_m Hm01 Hidle_d Hm Hinv d_s d1 d_d.
    induction body as [|hd tl IH]; intros ds ds' dd Hrun Hmm Hinvl; cbn in Hrun.
    - injection Hrun as <-. apply TpuTapNil; [exact Hinvl | split; assumption].
    - destruct (tpu_tile_dma_stmt limit pl hd ds) as [dm|] eqn:Hhd; [|discriminate].
      eapply TpuTapCons.
      + exact (tpu_tile_dma_stmt_all_paths_safe limit pl hd ds dm dd Hhd Hmm Hinvl).
      + intros d_mid [Hinv_m Hm_m]. exact (IH dm ds' d_mid Hrun Hm_m Hinv_m). }
  apply TpuTapFor; [exact Hidle_d|].
  intros l h s Hlo Hhi Hstep Hs.
  assert (Hiter_pos : forall rem dd,
            tpu_dma_inv limit dd ->
            tpu_dma_state_monob d1 dd = true ->
            tpu_all_paths_for limit pl rem body dd
              (fun d_end =>
                 tpu_dma_inv limit d_end /\
                 tpu_dma_state_monob (if loop_guaranteed_nonemptyb lo hi step then d1 else d_s)
                   d_end = true)).
  { induction rem as [|r' IHr]; intros dd Hinv_c Hm_c.
    - assert (Hidle_c : forall sem, tpu_dma_sem_validb sem = true -> tds_sems dd sem = DmaIdle).
      { apply tpu_dma_all_idleb_spec.
        unfold tpu_dma_state_monob in Hm_c. apply Bool.andb_true_iff in Hm_c as [_ Hs'].
        rewrite <- (tpu_dma_all_idleb_of_sems_eq _ _ Hs'). exact Hidle1. }
      apply TpuTapForDone; [exact Hinv_c | exact Hidle_c | split; [exact Hinv_c|]].
      destruct (loop_guaranteed_nonemptyb lo hi step);
        [exact Hm_c | eapply tpu_dma_state_monob_trans; eassumption].
    - assert (Hidle_c : forall sem, tpu_dma_sem_validb sem = true -> tds_sems dd sem = DmaIdle).
      { apply tpu_dma_all_idleb_spec.
        unfold tpu_dma_state_monob in Hm_c. apply Bool.andb_true_iff in Hm_c as [_ Hs'].
        rewrite <- (tpu_dma_all_idleb_of_sems_eq _ _ Hs'). exact Hidle1. }
      assert (Hm0c : tpu_dma_state_monob d_s dd = true)
        by (eapply tpu_dma_state_monob_trans; eassumption).
      eapply TpuTapForStep; [exact Hidle_c | exact (Hbody_safe d_s d1 dd Hbody Hm0c Hinv_c)| |].
      + intros d_next [Hinv_n Hm_n].
        apply tpu_dma_all_idleb_spec.
        unfold tpu_dma_state_monob in Hm_n. apply Bool.andb_true_iff in Hm_n as [_ Hs'].
        rewrite <- (tpu_dma_all_idleb_of_sems_eq _ _ Hs'). exact Hidle1.
      + intros d_next [Hinv_n Hm_n]. exact (IHr d_next Hinv_n Hm_n). }
  destruct (tile_for_trip_count l h s) as [|rem] eqn:Htrip.
  - destruct (loop_guaranteed_nonemptyb lo hi step) eqn:Hne.
    + pose proof (loop_guaranteed_nonemptyb_trip_pos lo hi step l h s Hne Hlo Hhi Hstep) as Hpos.
      lia.
    + apply TpuTapForDone; [exact Hinv | exact Hidle_d | split; assumption].
  - eapply TpuTapForStep; [exact Hidle_d | exact (Hbody_safe d_s d1 d_d Hbody Hm Hinv)| |].
    + intros d_next [Hinv_n Hm_n].
      apply tpu_dma_all_idleb_spec.
      unfold tpu_dma_state_monob in Hm_n. apply Bool.andb_true_iff in Hm_n as [_ Hs'].
      rewrite <- (tpu_dma_all_idleb_of_sems_eq _ _ Hs'). exact Hidle1.
    + intros d_next [Hinv_n Hm_n]. exact (Hiter_pos rem d_next Hinv_n Hm_n).
Qed.

Theorem tpu_tile_dma_stmts_all_paths_safe : forall limit pl stmts d_s d_s' d_d,
  tpu_tile_dma_stmts limit pl stmts d_s = Some d_s' ->
  tpu_dma_state_monob d_s d_d = true ->
  tpu_dma_inv limit d_d ->
  tpu_all_paths_stmts limit pl stmts d_d
    (fun d_end => tpu_dma_inv limit d_end /\ tpu_dma_state_monob d_s' d_end = true).
Proof.
  intros limit pl stmts.
  induction stmts as [|s rest IH]; intros d_s d_s' d_d Hrun Hm Hinv; cbn in Hrun.
  - injection Hrun as <-. apply TpuTapNil; [exact Hinv | split; assumption].
  - destruct (tpu_tile_dma_stmt limit pl s d_s) as [dm|] eqn:Hs; [|discriminate].
    eapply TpuTapCons.
    + exact (tpu_tile_dma_stmt_all_paths_safe limit pl s d_s dm d_d Hs Hm Hinv).
    + intros d1 [Hinv1 Hm1]. exact (IH dm d_s' d1 Hrun Hm1 Hinv1).
Qed.

Record tpu_prog_alloc_state : Type := mk_tpu_pas {
  tpu_pas_dma : tpu_dma_state;
  tpu_pas_next_off : Z;
  tpu_pas_pl_rev : tpu_tile_placement
}.

Definition tpu_pas_init : tpu_prog_alloc_state :=
  mk_tpu_pas tpu_dma_init 0 [].

Fixpoint tpu_alloc_stmt (limit : Z) (top_level : bool) (st : tile_stmt)
    (pas : tpu_prog_alloc_state) {struct st} : option tpu_prog_alloc_state :=
  let fix go (tl : bool) (xs : list tile_stmt) (s0 : tpu_prog_alloc_state) {struct xs}
      : option tpu_prog_alloc_state :=
    match xs with
    | [] => Some s0
    | s :: rest =>
        match tpu_alloc_stmt limit tl s s0 with
        | Some s1 => go tl rest s1
        | None => None
        end
    end in
  match st with
  | TsAllocTile tid _ p_dim f_dims dt zeroed =>
      if top_level && tpu_shape_validb p_dim f_dims then
        match lookup_tpu_placement (tpu_pas_pl_rev pas) tid with
        | Some _ => None
        | None =>
            let exact_bytes :=
              Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt in
            let byte_len := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes) in
            let off := tpu_pas_next_off pas in
            let next_off := off + byte_len in
            if next_off <=? limit then
              let buf := {| tvb_byte_start := off; tvb_byte_len := byte_len |} in
              match tpu_dma_stepb limit (tpu_pas_dma pas) (OpVmemAlloc tid buf zeroed) with
              | None => None
              | Some dma' =>
                  Some (mk_tpu_pas dma' next_off ((tid, buf) :: tpu_pas_pl_rev pas))
              end
            else None
        end
      else None
  | TsFor _ lo hi step _ body =>
      if tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas)) then
        match go false body pas with
        | None => None
        | Some pas1 =>
            if tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas1)) &&
               tpu_vmem_live_monob (tds_vmem_live (tpu_pas_dma pas))
                                   (tds_vmem_live (tpu_pas_dma pas1)) then
              let dma_out :=
                if loop_guaranteed_nonemptyb lo hi step then tpu_pas_dma pas1
                else tpu_pas_dma pas in
              Some (mk_tpu_pas dma_out (tpu_pas_next_off pas1) (tpu_pas_pl_rev pas1))
            else None
        end
      else None
  | TsIf _ _ _ | TsActReduce _ _ _ _ _ _ _ _ | TsCausalMask _ _ _ _ _
  | TsAffineScan _ _ _ _ _ _ _ _ | TsCoreBarrier _ => None
  | _ =>
      match tpu_atomic_dma_ops (tpu_pas_pl_rev pas) st with
      | None => None
      | Some ops =>
          match tpu_dma_run limit (tpu_pas_dma pas) ops with
          | None => None
          | Some dma' =>
              Some (mk_tpu_pas dma' (tpu_pas_next_off pas) (tpu_pas_pl_rev pas))
          end
      end
  end.

Fixpoint tpu_alloc_stmts (limit : Z) (top_level : bool) (stmts : list tile_stmt)
    (pas : tpu_prog_alloc_state) : option tpu_prog_alloc_state :=
  match stmts with
  | [] => Some pas
  | s :: rest =>
      match tpu_alloc_stmt limit top_level s pas with
      | Some pas1 => tpu_alloc_stmts limit top_level rest pas1
      | None => None
      end
  end.

Definition allocate_tpu_tile_program (gen : tpu_gen) (tp : tile_program)
    : option tpu_tile_placement :=
  let limit := tpu_vmem_bytes_limit gen in
  if tp_alloc_names_unique_okb tp &&
     tpu_tile_stmts_validb gen true (tp_body tp) then
    match tpu_alloc_stmts limit true (tp_body tp) tpu_pas_init with
    | None => None
    | Some pas' =>
        if tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas')) then
          Some (rev (tpu_pas_pl_rev pas'))
        else None
    end
  else None.

Definition tpu_pas_inv (limit : Z) (pas : tpu_prog_alloc_state) : Prop :=
  0 <= tpu_pas_next_off pas /\
  Z.modulo (tpu_pas_next_off pas) tpu_vreg_bytes = 0 /\
  tpu_pas_next_off pas <= limit /\
  NoDup (map fst (tpu_pas_pl_rev pas)) /\
  Forall (fun entry =>
    match entry with
    | (_, b) =>
        tpu_vmem_buf_valid_prop limit b /\
        tvb_byte_start b + tvb_byte_len b <= tpu_pas_next_off pas
    end) (tpu_pas_pl_rev pas) /\
  ForallOrdPairs (fun e1 e2 =>
    match e1, e2 with
    | (i1, b1), (i2, b2) => i1 <> i2 /\ tpu_vmem_disjointb b1 b2 = true
    end) (tpu_pas_pl_rev pas).

Local Lemma tpu_pas_init_inv : forall limit,
  0 <= limit ->
  tpu_pas_inv limit tpu_pas_init.
Proof.
  intros limit Hlim.
  unfold tpu_pas_inv. cbn. repeat split; try lia; try reflexivity; constructor.
Qed.

Local Fixpoint tpu_alloc_stmt_inv (limit : Z) (top_level : bool) (st : tile_stmt)
    {struct st} :
  forall pas pas',
    tpu_pas_inv limit pas ->
    tpu_alloc_stmt limit top_level st pas = Some pas' ->
    tpu_pas_inv limit pas' /\
    (forall x, In x (tpu_pas_pl_rev pas) -> In x (tpu_pas_pl_rev pas')).
Proof.
  destruct st; intros pas pas' [Hoff_nn [Hoff_mod [Hoff_le [Hnd [Hval Hord]]]]] Hstep;
    cbn [tpu_alloc_stmt] in Hstep; try discriminate;
    try (destruct (tpu_atomic_dma_ops (tpu_pas_pl_rev pas) _) as [ops|]; [|discriminate];
         destruct (tpu_dma_run limit (tpu_pas_dma pas) ops); [|discriminate];
         injection Hstep as <-; repeat split; auto).
  - (* TsAllocTile *)
    destruct (top_level && tpu_shape_validb p_dim f_dims); [|discriminate].
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid) eqn:Hlk; [discriminate|].
    set (exact_bytes := Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt) in *.
    set (blen := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes)) in *.
    destruct (tpu_pas_next_off pas + blen <=? limit) eqn:Hlim; [|discriminate].
    set (buf := {| tvb_byte_start := tpu_pas_next_off pas; tvb_byte_len := blen |}) in *.
    destruct (tpu_dma_stepb limit (tpu_pas_dma pas) (OpVmemAlloc tid buf zeroed))
      as [dma'|]; [|discriminate].
    injection Hstep as <-.
    apply Z.leb_le in Hlim.
    pose proof (tpu_align_vreg_bytes_spec (Z.max tpu_vreg_bytes exact_bytes))
      as [Hblen_pos [_ Hblen_mod]].
    fold blen in Hblen_pos, Hblen_mod.
    assert (Hnext_mod : Z.modulo (tpu_pas_next_off pas + blen) tpu_vreg_bytes = 0)
      by (rewrite Zplus_mod, Hoff_mod, Hblen_mod; reflexivity).
    assert (Hbuf_val : tpu_vmem_buf_valid_prop limit buf)
      by (unfold tpu_vmem_buf_valid_prop, buf; cbn; repeat split; assumption).
    split; [repeat split; cbn|].
    + lia.
    + exact Hnext_mod.
    + exact Hlim.
    + constructor; [apply lookup_tid_assoc_none_not_in; exact Hlk | exact Hnd].
    + constructor.
      * split; [exact Hbuf_val | cbn; lia].
      * eapply Forall_impl; [|exact Hval].
        intros [i b] [Hb Hble]. split; [exact Hb | lia].
    + constructor; [|exact Hord].
      apply Forall_forall. intros [i2 b2] Hin2. split.
      * intro Heq. subst i2.
        pose proof (lookup_tid_assoc_none_not_in _ _ Hlk) as Hnot.
        apply Hnot. change tid with (fst (tid, b2)). apply in_map. exact Hin2.
      * rewrite Forall_forall in Hval.
        destruct (Hval (i2, b2) Hin2) as [_ Hb2le].
        unfold tpu_vmem_disjointb, buf. cbn.
        apply Bool.orb_true_iff. right. apply Z.leb_le. exact Hb2le.
    + intros x Hx. right. exact Hx.
  - (* TsFor *)
    destruct (tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas))); [|discriminate].
    assert (Hinv0 : tpu_pas_inv limit pas) by (repeat split; assumption).
    clear Hoff_nn Hoff_mod Hoff_le Hnd Hval Hord.
    set (go := fix go (tl : bool) (xs : list tile_stmt) (s0 : tpu_prog_alloc_state)
                 : option tpu_prog_alloc_state :=
                 match xs with
                 | [] => Some s0
                 | s :: r => match tpu_alloc_stmt limit tl s s0 with
                             | Some s1 => go tl r s1 | None => None end
                 end) in *.
    assert (Hgo : forall s0 s1,
              tpu_pas_inv limit s0 -> go false body s0 = Some s1 ->
              tpu_pas_inv limit s1 /\ (forall x, In x (tpu_pas_pl_rev s0) -> In x (tpu_pas_pl_rev s1))).
    { clear Hstep pas pas' Hinv0.
      induction body as [|hd tl IH]; intros s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. split; [exact H0 | auto].
      - destruct (tpu_alloc_stmt limit false hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (tpu_alloc_stmt_inv limit false hd s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH sm s1 Hm Hg) as [H1 Hsub2].
        split; [exact H1 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))]. }
    destruct (go false body pas) as [pas1|] eqn:Hb; [|discriminate].
    destruct (_ && _); [|discriminate].
    injection Hstep as <-.
    destruct (Hgo pas pas1 Hinv0 Hb) as [Hinv1 Hsub1].
    split; [exact Hinv1 | exact Hsub1].
Qed.

Local Lemma tpu_alloc_stmts_inv : forall limit top_level stmts pas pas',
  tpu_pas_inv limit pas ->
  tpu_alloc_stmts limit top_level stmts pas = Some pas' ->
  tpu_pas_inv limit pas' /\
  (forall x, In x (tpu_pas_pl_rev pas) -> In x (tpu_pas_pl_rev pas')).
Proof.
  intros limit top_level stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hinv Hrun; cbn in Hrun.
  - injection Hrun as <-. split; [exact Hinv | auto].
  - destruct (tpu_alloc_stmt limit top_level s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (tpu_alloc_stmt_inv limit top_level s pas pas1 Hinv Hs) as [Hinv1 Hsub1].
    destruct (IH pas1 pas' Hinv1 Hrun) as [Hinv' Hsub2].
    split; [exact Hinv' | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
Qed.

Local Fixpoint tpu_alloc_stmt_simulates (limit : Z) (pl_full : tpu_tile_placement)
    (top_level : bool) (st : tile_stmt) {struct st} :
  forall pas pas',
    NoDup (map fst pl_full) ->
    tpu_pas_inv limit pas ->
    tpu_alloc_stmt limit top_level st pas = Some pas' ->
    (forall x, In x (tpu_pas_pl_rev pas') -> In x pl_full) ->
    tpu_tile_dma_stmt limit pl_full st (tpu_pas_dma pas) = Some (tpu_pas_dma pas').
Proof.
  destruct st; intros pas pas' Hnd_full Hinv Hstep Hsub;
    cbn [tpu_alloc_stmt tpu_tile_dma_stmt] in Hstep |- *; try discriminate;
    try match goal with
        | |- match tpu_atomic_dma_ops pl_full ?s with _ => _ end = _ =>
            destruct (tpu_atomic_dma_ops (tpu_pas_pl_rev pas) s) as [ops|] eqn:Hops; [|discriminate];
            destruct (tpu_dma_run limit (tpu_pas_dma pas) ops) as [dma'|] eqn:Hr; [|discriminate];
            injection Hstep as <-;
            replace (tpu_atomic_dma_ops pl_full s) with (Some ops) by (symmetry; exact Hops);
            exact Hr
        end.
  - (* TsAllocTile *)
    destruct (top_level && tpu_shape_validb p_dim f_dims); [|discriminate].
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid); [discriminate|].
    set (exact_bytes := Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt) in *.
    set (blen := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes)) in *.
    destruct (tpu_pas_next_off pas + blen <=? limit); [|discriminate].
    set (buf := {| tvb_byte_start := tpu_pas_next_off pas; tvb_byte_len := blen |}) in *.
    destruct (tpu_dma_stepb limit (tpu_pas_dma pas) (OpVmemAlloc tid buf zeroed))
      as [dma'|] eqn:Hd; [|discriminate].
    injection Hstep as <-.
    assert (Hin : In (tid, buf) pl_full) by (apply Hsub; left; reflexivity).
    assert (Hlk : lookup_tpu_placement pl_full tid = Some buf)
      by (apply in_nodup_lookup_tid_assoc; assumption).
    cbn [tpu_atomic_dma_ops]. rewrite Hlk. cbn [tpu_dma_run]. rewrite Hd. reflexivity.
  - (* TsFor *)
    destruct (tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas))) eqn:Hidle0; [|discriminate].
    rewrite tpu_tile_dma_go_eq.
    set (go := fix go (tl : bool) (xs : list tile_stmt) (s0 : tpu_prog_alloc_state)
                 : option tpu_prog_alloc_state :=
                 match xs with
                 | [] => Some s0
                 | s :: r => match tpu_alloc_stmt limit tl s s0 with
                             | Some s1 => go tl r s1 | None => None end
                 end) in *.
    assert (Hgo : forall s0 s1,
              tpu_pas_inv limit s0 -> go false body s0 = Some s1 ->
              (forall x, In x (tpu_pas_pl_rev s1) -> In x pl_full) ->
              tpu_tile_dma_stmts limit pl_full body (tpu_pas_dma s0) = Some (tpu_pas_dma s1)).
    { clear Hidle0 Hstep Hsub Hinv pas pas'.
      induction body as [|hd tl IH]; intros s0 s1 H0 Hg Hs; cbn in Hg |- *.
      - injection Hg as <-. reflexivity.
      - destruct (tpu_alloc_stmt limit false hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (tpu_alloc_stmt_inv limit false hd s0 sm H0 Hhd) as [Hm _].
        assert (Htl_sub : forall x, In x (tpu_pas_pl_rev sm) -> In x (tpu_pas_pl_rev s1)).
        { clear IH Hhd Hs H0 s0. revert sm s1 Hm Hg.
          induction tl as [|a rs IHrs]; intros u v Hu Hgv; cbn in Hgv; [injection Hgv as <-; auto|].
          destruct (tpu_alloc_stmt limit false a u) as [w|] eqn:Ha; [|discriminate].
          destruct (tpu_alloc_stmt_inv limit false a u w Hu Ha) as [Hw Hsub1].
          intros x Hx. exact (IHrs w v Hw Hgv x (Hsub1 x Hx)). }
        rewrite (tpu_alloc_stmt_simulates limit pl_full false hd s0 sm Hnd_full H0 Hhd
                   (fun x Hx => Hs x (Htl_sub x Hx))).
        exact (IH sm s1 Hm Hg Hs). }
    destruct (go false body pas) as [pas1|] eqn:Hb; [|discriminate].
    destruct (tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas1)) &&
              tpu_vmem_live_monob (tds_vmem_live (tpu_pas_dma pas))
                                  (tds_vmem_live (tpu_pas_dma pas1))) eqn:Hinv_b;
      [|discriminate].
    injection Hstep as <-.
    rewrite (Hgo pas pas1 Hinv Hb Hsub), Hinv_b. reflexivity.
  - (* TsHbmLoad *)
    destruct (tpu_atomic_dma_ops (tpu_pas_pl_rev pas)
                (TsHbmLoad dst src p_len f_len zero_pad)) as [ops|] eqn:Hops; [|discriminate].
    destruct (tpu_dma_run limit (tpu_pas_dma pas) ops) as [dma'|] eqn:Hr; [|discriminate].
    injection Hstep as <-.
    cbn [tpu_atomic_dma_ops] in Hops |- *.
    unfold lookup_tpu_placement in *.
    destruct (tr_id dst) as [|tid _| |]; try discriminate.
    destruct (lookup_tid_assoc (tpu_pas_pl_rev pas) tid) as [buf|] eqn:Hlk; [|discriminate].
    rewrite (lookup_tid_assoc_extends (tpu_pas_pl_rev pas) pl_full tid buf Hnd_full Hsub Hlk).
    injection Hops as <-. exact Hr.
  - (* TsHbmStore *)
    destruct (tpu_atomic_dma_ops (tpu_pas_pl_rev pas)
                (TsHbmStore dst src p_len f_len)) as [ops|] eqn:Hops; [|discriminate].
    destruct (tpu_dma_run limit (tpu_pas_dma pas) ops) as [dma'|] eqn:Hr; [|discriminate].
    injection Hstep as <-.
    cbn [tpu_atomic_dma_ops] in Hops |- *.
    unfold lookup_tpu_placement in *.
    destruct (tr_id src) as [|tid _| |]; try discriminate.
    destruct (lookup_tid_assoc (tpu_pas_pl_rev pas) tid) as [buf|] eqn:Hlk; [|discriminate].
    rewrite (lookup_tid_assoc_extends (tpu_pas_pl_rev pas) pl_full tid buf Hnd_full Hsub Hlk).
    injection Hops as <-. exact Hr.
Qed.

Local Lemma tpu_alloc_stmts_simulates : forall limit pl_full top_level stmts pas pas',
  NoDup (map fst pl_full) ->
  tpu_pas_inv limit pas ->
  tpu_alloc_stmts limit top_level stmts pas = Some pas' ->
  (forall x, In x (tpu_pas_pl_rev pas') -> In x pl_full) ->
  tpu_tile_dma_stmts limit pl_full stmts (tpu_pas_dma pas) = Some (tpu_pas_dma pas').
Proof.
  intros limit pl_full top_level stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hnd Hinv Hrun Hsub; cbn in Hrun |- *.
  - injection Hrun as <-. reflexivity.
  - destruct (tpu_alloc_stmt limit top_level s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (tpu_alloc_stmt_inv limit top_level s pas pas1 Hinv Hs) as [Hinv1 _].
    destruct (tpu_alloc_stmts_inv limit top_level rest pas1 pas' Hinv1 Hrun) as [_ Hsub_rest].
    rewrite (tpu_alloc_stmt_simulates limit pl_full top_level s pas pas1 Hnd Hinv Hs
               (fun x Hx => Hsub x (Hsub_rest x Hx))).
    exact (IH pas1 pas' Hnd Hinv1 Hrun Hsub).
Qed.

Scheme tpu_all_paths_stmt_ind_mut := Induction for tpu_all_paths_stmt Sort Prop
  with tpu_all_paths_stmts_ind_mut := Induction for tpu_all_paths_stmts Sort Prop
  with tpu_all_paths_for_ind_mut := Induction for tpu_all_paths_for Sort Prop.

Combined Scheme tpu_all_paths_mut_ind from
  tpu_all_paths_stmt_ind_mut, tpu_all_paths_stmts_ind_mut, tpu_all_paths_for_ind_mut.

Local Lemma tpu_all_paths_weaken : forall limit pl,
  (forall st st0 P,
     tpu_all_paths_stmt limit pl st st0 P ->
     forall P', (forall s, P s -> P' s) ->
     tpu_all_paths_stmt limit pl st st0 P') /\
  (forall ss st0 P,
     tpu_all_paths_stmts limit pl ss st0 P ->
     forall P', (forall s, P s -> P' s) ->
     tpu_all_paths_stmts limit pl ss st0 P') /\
  (forall rem body st0 P,
     tpu_all_paths_for limit pl rem body st0 P ->
     forall P', (forall s, P s -> P' s) ->
     tpu_all_paths_for limit pl rem body st0 P').
Proof.
  intros limit pl.
  apply (tpu_all_paths_mut_ind limit pl
    (fun st st0 P _ => forall P', (forall s, P s -> P' s) -> tpu_all_paths_stmt limit pl st st0 P')
    (fun ss st0 P _ => forall P', (forall s, P s -> P' s) -> tpu_all_paths_stmts limit pl ss st0 P')
    (fun rem body st0 P _ => forall P', (forall s, P s -> P' s) -> tpu_all_paths_for limit pl rem body st0 P')).
  - intros st_ir st0 ops st1 P Hops Hrun Hinv Hp P' Hw.
    eapply TpuTapAtomic; [exact Hops | exact Hrun | exact Hinv | exact (Hw _ Hp)].
  - intros iv lo hi step kind body st0 P Hid Hfor IH P' Hw.
    apply TpuTapFor; [exact Hid | intros l h s Hl Hh Hs Hpos; exact (IH l h s Hl Hh Hs Hpos P' Hw)].
  - intros st0 P Hinv Hp P' Hw. apply TpuTapNil; [exact Hinv | exact (Hw _ Hp)].
  - intros s rest st0 Q P Hs _ Hrest IHr P' Hw.
    eapply TpuTapCons; [exact Hs | intros st1 Hq; exact (IHr st1 Hq P' Hw)].
  - intros body st0 P Hinv Hid Hp P' Hw.
    apply TpuTapForDone; [exact Hinv | exact Hid | exact (Hw _ Hp)].
  - intros rem body st0 Q P Hid Hb _ Hid1 Hrest IHr P' Hw.
    eapply TpuTapForStep; [exact Hid | exact Hb | exact Hid1 | intros st1 Hq; exact (IHr st1 Hq P' Hw)].
Qed.

Definition tpu_tile_program_sound_prop (gen : tpu_gen) (tp : tile_program)
    (pl : tpu_tile_placement) : Prop :=
  tp_buffer_names_unique_prop tp /\
  tpu_tile_stmts_validb gen true (tp_body tp) = true /\
  NoDup (map fst pl) /\
  Forall (fun entry =>
    match entry with
    | (_, b) => tpu_vmem_buf_valid_prop (tpu_vmem_bytes_limit gen) b
    end) pl /\
  ForallOrdPairs (fun e1 e2 =>
    match e1, e2 with
    | (i1, b1), (i2, b2) => i1 <> i2 /\ tpu_vmem_disjointb b1 b2 = true
    end) pl /\
  (exists st_s,
     tpu_tile_dma_stmts (tpu_vmem_bytes_limit gen) pl (tp_body tp) tpu_dma_init = Some st_s /\
     tpu_dma_all_idleb (tds_sems st_s) = true) /\
  tpu_all_paths_stmts (tpu_vmem_bytes_limit gen) pl (tp_body tp) tpu_dma_init
    (fun st_end =>
       tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
       forall sem, tpu_dma_sem_validb sem = true -> tds_sems st_end sem = DmaIdle).

Theorem allocate_tpu_tile_program_sound : forall gen tp pl,
  allocate_tpu_tile_program gen tp = Some pl ->
  tpu_tile_program_sound_prop gen tp pl.
Proof.
  intros gen tp pl Halloc.
  unfold allocate_tpu_tile_program in Halloc.
  destruct (tp_alloc_names_unique_okb tp) eqn:Huniq;
  destruct (tpu_tile_stmts_validb gen true (tp_body tp)) eqn:Hval;
    cbn [andb] in Halloc; try discriminate.
  destruct (tpu_alloc_stmts (tpu_vmem_bytes_limit gen) true (tp_body tp) tpu_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  destruct (tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas'))) eqn:Hidle; [|discriminate].
  injection Halloc as <-.
  assert (Hlim_nn : 0 <= tpu_vmem_bytes_limit gen) by (destruct gen; cbn; lia).
  destruct (tpu_alloc_stmts_inv (tpu_vmem_bytes_limit gen) true (tp_body tp)
              tpu_pas_init pas' (tpu_pas_init_inv _ Hlim_nn) Hrun)
    as [[_ [_ [_ [Hnd_rev [Hbufs_rev Hord_rev]]]]] _].
  assert (Hnd : NoDup (map fst (rev (tpu_pas_pl_rev pas'))))
    by (apply nodup_map_fst_rev; exact Hnd_rev).
  assert (Hsim :
    tpu_tile_dma_stmts (tpu_vmem_bytes_limit gen)
      (rev (tpu_pas_pl_rev pas')) (tp_body tp) tpu_dma_init =
    Some (tpu_pas_dma pas')).
  { apply (tpu_alloc_stmts_simulates (tpu_vmem_bytes_limit gen)
             (rev (tpu_pas_pl_rev pas')) true (tp_body tp) tpu_pas_init pas');
      [exact Hnd | apply tpu_pas_init_inv; exact Hlim_nn | exact Hrun|].
    intros x Hx. rewrite <- in_rev. exact Hx. }
  split; [exact (tp_alloc_names_unique_okb_sound tp Huniq)|].
  repeat split; try assumption.
  - apply Forall_rev. eapply Forall_impl; [|exact Hbufs_rev].
    intros [i b] [Hb _]. exact Hb.
  - apply ForallOrdPairs_rev_sym; [|exact Hord_rev].
    intros [i1 b1] [i2 b2] [Hne Hdisj].
    split; [congruence | rewrite tpu_vmem_disjointb_sym; exact Hdisj].
  - exists (tpu_pas_dma pas'). split; assumption.
  - assert (Hpaths :
      tpu_all_paths_stmts (tpu_vmem_bytes_limit gen) (rev (tpu_pas_pl_rev pas'))
        (tp_body tp) tpu_dma_init
        (fun st_end =>
           tpu_dma_inv (tpu_vmem_bytes_limit gen) st_end /\
           tpu_dma_state_monob (tpu_pas_dma pas') st_end = true)).
    { eapply tpu_tile_dma_stmts_all_paths_safe;
        [exact Hsim | apply tpu_dma_state_monob_refl | apply tpu_dma_init_inv]. }
    eapply (proj1 (proj2 (tpu_all_paths_weaken _ _))); [exact Hpaths|].
    intros st_end [Hinv_e Hm_e]. split; [exact Hinv_e|].
    unfold tpu_dma_state_monob in Hm_e. apply Bool.andb_true_iff in Hm_e as [_ Hs_e].
    apply tpu_dma_all_idleb_spec.
    rewrite <- (tpu_dma_all_idleb_of_sems_eq _ _ Hs_e). exact Hidle.
Qed.

Local Fixpoint tpu_alloc_stmt_mono (l1 l2 : Z) (top_level : bool) (st : tile_stmt)
    {struct st} :
  l1 <= l2 ->
  forall pas pas',
    tpu_alloc_stmt l1 top_level st pas = Some pas' ->
    tpu_alloc_stmt l2 top_level st pas = Some pas'.
Proof.
  destruct st; intros Hle pas pas' Hstep; cbn [tpu_alloc_stmt] in *; try discriminate;
    try (destruct (tpu_atomic_dma_ops (tpu_pas_pl_rev pas) _) as [ops|]; [|discriminate];
         destruct (tpu_dma_run l1 (tpu_pas_dma pas) ops) as [dma'|] eqn:Hr; [|discriminate];
         rewrite (tpu_dma_run_mono l1 l2 ops _ _ Hle Hr); exact Hstep).
  - (* TsAllocTile *)
    destruct (top_level && tpu_shape_validb p_dim f_dims); [|discriminate].
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid); [discriminate|].
    set (exact_bytes := Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt) in *.
    set (blen := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes)) in *.
    destruct (tpu_pas_next_off pas + blen <=? l1) eqn:Hlim1; [|discriminate].
    assert (Hlim2 : (tpu_pas_next_off pas + blen <=? l2) = true)
      by (apply Z.leb_le in Hlim1; apply Z.leb_le; lia).
    rewrite Hlim2.
    destruct (tpu_dma_stepb l1 (tpu_pas_dma pas) _) as [dma'|] eqn:Hd; [|discriminate].
    rewrite (tpu_dma_stepb_mono l1 l2 _ _ _ Hle Hd). exact Hstep.
  - (* TsFor *)
    destruct (tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas))); [|discriminate].
    set (go1 := fix go (tl : bool) (xs : list tile_stmt) (s0 : tpu_prog_alloc_state)
                  : option tpu_prog_alloc_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match tpu_alloc_stmt l1 tl s s0 with
                              | Some s1 => go tl r s1 | None => None end
                  end) in *.
    set (go2 := fix go (tl : bool) (xs : list tile_stmt) (s0 : tpu_prog_alloc_state)
                  : option tpu_prog_alloc_state :=
                  match xs with
                  | [] => Some s0
                  | s :: r => match tpu_alloc_stmt l2 tl s s0 with
                              | Some s1 => go tl r s1 | None => None end
                  end) in *.
    assert (Hgo : forall s0 s1, go1 false body s0 = Some s1 -> go2 false body s0 = Some s1).
    { clear Hstep pas pas'.
      induction body as [|hd tl IH]; intros s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (tpu_alloc_stmt l1 false hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (tpu_alloc_stmt_mono l1 l2 false hd Hle s0 sm Hhd).
      exact (IH sm s1 Hg). }
    destruct (go1 false body pas) as [pas1|] eqn:Hb; [|discriminate].
    rewrite (Hgo pas pas1 Hb). exact Hstep.
Qed.

Local Lemma tpu_alloc_stmts_mono : forall l1 l2 top_level stmts pas pas',
  l1 <= l2 ->
  tpu_alloc_stmts l1 top_level stmts pas = Some pas' ->
  tpu_alloc_stmts l2 top_level stmts pas = Some pas'.
Proof.
  intros l1 l2 top_level stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hle Hrun; cbn in *; [exact Hrun|].
  destruct (tpu_alloc_stmt l1 top_level s pas) as [pas1|] eqn:Hs; [|discriminate].
  rewrite (tpu_alloc_stmt_mono l1 l2 top_level s Hle pas pas1 Hs).
  exact (IH pas1 pas' Hle Hrun).
Qed.

Theorem allocate_tpu_tile_program_v5e_to_v6e : forall tp pl,
  allocate_tpu_tile_program TpuV5e tp = Some pl ->
  allocate_tpu_tile_program TpuV6e tp = Some pl.
Proof.
  intros tp pl H.
  unfold allocate_tpu_tile_program in *.
  destruct (tp_alloc_names_unique_okb tp) eqn:Huniq;
  destruct (tpu_tile_stmts_validb TpuV5e true (tp_body tp)) eqn:Hv;
    cbn [andb] in H; try discriminate.
  destruct (tpu_alloc_stmts (tpu_vmem_bytes_limit TpuV5e) true (tp_body tp) tpu_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  pose proof (tpu_tile_stmts_validb_v5e_to_v6e true _ Hv) as Hv6.
  pose proof (tpu_alloc_stmts_mono
                (tpu_vmem_bytes_limit TpuV5e) (tpu_vmem_bytes_limit TpuV6e)
                true (tp_body tp) tpu_pas_init pas' ltac:(cbn; lia) Hrun) as Hrun6.
  rewrite Hv6. cbn [andb]. rewrite Hrun6. exact H.
Qed.

Theorem allocate_tpu_disjoint_live_tiles : forall gen tp pl id1 b1 id2 b2,
  allocate_tpu_tile_program gen tp = Some pl ->
  In (id1, b1) pl ->
  In (id2, b2) pl ->
  id1 <> id2 ->
  tpu_vmem_disjointb b1 b2 = true /\
  (forall addr, ~ (tpu_vmem_contains b1 addr /\ tpu_vmem_contains b2 addr)).
Proof.
  intros gen tp pl id1 b1 id2 b2 Halloc Hin1 Hin2 Hne.
  destruct (allocate_tpu_tile_program_sound gen tp pl Halloc)
    as [_ [_ [_ [Hval [Hord _]]]]].
  assert (Hpair : id1 <> id2 /\ tpu_vmem_disjointb b1 b2 = true).
  { refine (ForallOrdPairs_in_distinct
              (fun e1 e2 => match e1, e2 with
                            | (i1, x1), (i2, x2) => i1 <> i2 /\ tpu_vmem_disjointb x1 x2 = true
                            end)
              pl (id1, b1) (id2, b2) _ Hord Hin1 Hin2 _).
    - intros [a1 x1] [a2 x2] [H1 H2].
      split; [congruence | rewrite tpu_vmem_disjointb_sym; exact H2].
    - intro Heq. injection Heq. congruence. }
  destruct Hpair as [_ Hdisj].
  rewrite Forall_forall in Hval.
  destruct (Hval (id1, b1) Hin1) as [_ [Hl1 _]].
  destruct (Hval (id2, b2) Hin2) as [_ [Hl2 _]].
  split; [exact Hdisj|].
  apply tpu_vmem_disjointb_spec; assumption.
Qed.

(** ** 8. Unified Target-Dispatched Allocator *)

Definition allocate_tile_program (arch : string) (tp : tile_program)
    : option tile_program_placement :=
  if String.eqb arch "nc_v2"%string then
    option_map PlTrn (allocate_trn_tile_program TrnNCv2 tp)
  else if String.eqb arch "nc_v3"%string then
    option_map PlTrn (allocate_trn_tile_program TrnNCv3 tp)
  else if String.eqb arch "tpu_v5e"%string then
    option_map PlTpu (allocate_tpu_tile_program TpuV5e tp)
  else if String.eqb arch "tpu_v6e"%string then
    option_map PlTpu (allocate_tpu_tile_program TpuV6e tp)
  else None.

Definition tile_program_alloc_sound_prop (arch : string) (tp : tile_program)
    (pl : tile_program_placement) : Prop :=
  match pl with
  | PlTrn trn_pl =>
      (arch = "nc_v2"%string /\ trn_tile_program_sound_prop TrnNCv2 tp trn_pl) \/
      (arch = "nc_v3"%string /\ trn_tile_program_sound_prop TrnNCv3 tp trn_pl)
  | PlTpu tpu_pl =>
      (arch = "tpu_v5e"%string /\ tpu_tile_program_sound_prop TpuV5e tp tpu_pl) \/
      (arch = "tpu_v6e"%string /\ tpu_tile_program_sound_prop TpuV6e tp tpu_pl)
  end.

Theorem allocate_tile_program_sound : forall arch tp pl,
  allocate_tile_program arch tp = Some pl ->
  tile_program_alloc_sound_prop arch tp pl.
Proof.
  intros arch tp pl Halloc.
  unfold allocate_tile_program in Halloc.
  destruct (String.eqb arch "nc_v2"%string) eqn:E1.
  - apply String.eqb_eq in E1.
    destruct (allocate_trn_tile_program TrnNCv2 tp) as [trn_pl|] eqn:H; [|discriminate].
    cbn in Halloc. injection Halloc as <-.
    left. split; [exact E1 | apply allocate_trn_tile_program_sound; exact H].
  - destruct (String.eqb arch "nc_v3"%string) eqn:E2.
    + apply String.eqb_eq in E2.
      destruct (allocate_trn_tile_program TrnNCv3 tp) as [trn_pl|] eqn:H; [|discriminate].
      cbn in Halloc. injection Halloc as <-.
      right. split; [exact E2 | apply allocate_trn_tile_program_sound; exact H].
    + destruct (String.eqb arch "tpu_v5e"%string) eqn:E3.
      * apply String.eqb_eq in E3.
        destruct (allocate_tpu_tile_program TpuV5e tp) as [tpu_pl|] eqn:H; [|discriminate].
        cbn in Halloc. injection Halloc as <-.
        left. split; [exact E3 | apply allocate_tpu_tile_program_sound; exact H].
      * destruct (String.eqb arch "tpu_v6e"%string) eqn:E4.
        -- apply String.eqb_eq in E4.
           destruct (allocate_tpu_tile_program TpuV6e tp) as [tpu_pl|] eqn:H; [|discriminate].
           cbn in Halloc. injection Halloc as <-.
           right. split; [exact E4 | apply allocate_tpu_tile_program_sound; exact H].
        -- discriminate.
Qed.

Theorem allocate_tile_program_rejects_cuda : forall tp,
  allocate_tile_program "sm_80"%string tp = None /\
  allocate_tile_program "sm_90a"%string tp = None.
Proof.
  intro tp. unfold allocate_tile_program. split; reflexivity.
Qed.

(** ** 9. Executable Positive & Hardened Negative Controls (Review #3 H2) *)

Local Definition mk_test_tp (arch : string) (lnc : Z) (body : list tile_stmt) : tile_program :=
  mk_tile_program "test_k"%string arch [] [] ["out"%string] [] [] [] lnc false body.

(** (1) Guaranteed-nonempty GEMM K-loop on Trainium (nc_v2 & nc_v3), exact f_byte_len
        with 64B-aligned reuse and path-sound TamOnLoopIv checking. *)
Local Definition test_trn_gemm : tile_program :=
  mk_test_tp "nc_v2"%string 1
    [ TsAllocTile 0%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 2%nat "row_stat"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
      TsAllocAccum 0 "acc"%string 128%nat 512%nat;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile"%string) (hbm_var_ref 0%nat "A"%string) 128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_tile"%string) (hbm_var_ref 1%nat "B"%string) 128%nat 512%nat false;
          TsContraction 0 (accum_var_ref 0 "acc"%string)
            (tile_var_ref 0%nat "a_tile"%string) (tile_var_ref 1%nat "b_tile"%string)
            128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
      TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "acc"%string 128%nat 512%nat None false;
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (2) Zero-trip-safe symbolic loop on Trainium with scoped loop-local tile + balanced [TsIf]. *)
Local Definition test_trn_sym_balanced : tile_program :=
  mk_test_tp "nc_v2"%string 1
    [ TsAllocTile 0%nat "x"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "y"%string 128%nat [512%nat] TileBF16 false;
      TsFor "bi"%string (TixConst 0) (TixVar "n_blocks"%string) (TixConst 1) TlkParallel
        [ TsAllocTile 2%nat "tmp"%string 128%nat [512%nat] TileF32 false;
          TsIf (TcondCmp TcmpEq (TixVar "bi"%string) (TixConst 0))
            [ TsAllocTile 3%nat "tb"%string 128%nat [64%nat] TileF32 true;
              TsFreeTile 3%nat ]
            [ TsAllocTile 4%nat "eb"%string 128%nat [64%nat] TileF32 true;
              TsFreeTile 4%nat ];
          TsContraction 0 (accum_var_ref 0 "acc"%string)
            (tile_var_ref 0%nat "x"%string) (tile_var_ref 1%nat "y"%string)
            128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
          TsAccumDrain (tile_var_ref 2%nat "tmp"%string) 0 "acc"%string 128%nat 512%nat None false;
          TsFreeTile 2%nat ];
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem pos_trn_hardened_alloc_ok :
  is_some (allocate_tile_program "nc_v2"%string test_trn_gemm) = true /\
  is_some (allocate_tile_program "nc_v3"%string test_trn_gemm) = true /\
  is_some (allocate_tile_program "nc_v2"%string test_trn_sym_balanced) = true /\
  is_some (allocate_tile_program "nc_v3"%string test_trn_sym_balanced) = true /\
  (match allocate_trn_tile_program TrnNCv2 test_trn_gemm with
   | Some pl =>
       match lookup_trn_placement pl 2%nat, lookup_trn_placement pl 3%nat with
       | Some r2, Some r3 =>
           Z.eqb (sbuf_f_byte_len r2) 4 &&
           Z.eqb (Z.modulo (sbuf_f_byte_start r3) 64) 0
       | _, _ => false
       end
   | None => false
   end) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** (3) Symbolic-bound GEMM K-loop + 1D tile on TPU (tpu_v5e & tpu_v6e) passing
        loop-invariant DMA idle & monotonic VMEM checks. *)
Local Definition test_tpu_sym_gemm : tile_program :=
  mk_test_tp "tpu_v5e"%string 1
    [ TsAllocTile 0%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "c_tile"%string 128%nat [128%nat] TileF32 true;
      TsAllocTile 3%nat "vec1d"%string 128%nat [] TileF32 false;
      TsFor "ki"%string (TixConst 0) (TixVar "n_k_tiles"%string) (TixConst 1) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile"%string) (hbm_var_ref 0%nat "A"%string) 128%nat 128%nat true;
          TsHbmLoad (tile_var_ref 1%nat "b_tile"%string) (hbm_var_ref 1%nat "B"%string) 128%nat 128%nat true;
          TsContraction 0 (tile_var_ref 2%nat "c_tile"%string)
            (tile_var_ref 0%nat "a_tile"%string) (tile_var_ref 1%nat "b_tile"%string)
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
      TsHbmLoad (tile_var_ref 3%nat "vec1d"%string) (hbm_var_ref 3%nat "V"%string) 128%nat 0%nat false;
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 2%nat "c_tile"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem pos_tpu_sym_gemm_alloc_ok :
  is_some (allocate_tile_program "tpu_v5e"%string test_tpu_sym_gemm) = true /\
  is_some (allocate_tile_program "tpu_v6e"%string test_tpu_sym_gemm) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** (4) Hardened Review #3 H2 negative controls: unbalanced [TsIf] PSUM write/drain,
        cross-branch SBUF free+overlap, loop SBUF leak, unconditional loop PSUM overwrite,
        zero-trip unsafe symbolic loop, and TPU [TsFreeTile] inside loop — ALL REJECTED! *)
Theorem neg_hardened_branch_and_loop_controls :
  (* Unbalanced TsIf: PSUM write in then_b, PSUM drain in else_b *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsIf (TcondCmp TcmpLt (TixConst 0) (TixConst 1))
          [ TsContraction 0 (accum_var_ref 0 "acc"%string)
              (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
              128%nat 128%nat 512%nat TileBF16 TamOverwrite false ]
          [ TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ] ]) = None /\
  (* Unbalanced TsIf: PSUM write in then_b, empty else_b *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsIf (TcondCmp TcmpLt (TixConst 0) (TixConst 1))
          [ TsContraction 0 (accum_var_ref 0 "acc"%string)
              (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
              128%nat 128%nat 512%nat TileBF16 TamOverwrite false ]
          [];
        TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ]) = None /\
  (* Cross-branch TsIf: SBUF free in then_b, alloc in else_b *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsAllocTile 0%nat "t0"%string 128%nat [64%nat] TileF32 false;
        TsIf (TcondCmp TcmpLt (TixConst 0) (TixConst 1))
          [ TsFreeTile 0%nat ]
          [ TsAllocTile 1%nat "t1"%string 128%nat [64%nat] TileF32 false ] ]) = None /\
  (* Loop SBUF leak: TsAllocTile without matching TsFreeTile inside loop *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsFor "i"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
          [ TsAllocTile 0%nat "leak"%string 128%nat [64%nat] TileF32 false ] ]) = None /\
  (* Loop unconditional PSUM overwrite without drain fails on iteration 1 *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsFor "i"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
          [ TsContraction 0 (accum_var_ref 0 "acc"%string)
              (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
              128%nat 128%nat 512%nat TileBF16 TamOverwrite false ];
        TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ]) = None /\
  (* Zero-trip unsafe symbolic loop seeding PSUM bank drained after loop *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsFor "ki"%string (TixConst 0) (TixVar "n_k_tiles"%string) (TixConst 1) TlkReduce
          [ TsContraction 0 (accum_var_ref 0 "acc"%string)
              (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
              128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
        TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ]) = None /\
  (* TPU TsFreeTile inside TsFor rejected by loop-invariant VMEM check *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [ TsAllocTile 0%nat "t0"%string 128%nat [128%nat] TileF32 true;
        TsFor "i"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
          [ TsFreeTile 0%nat ] ]) = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** (5) Original hardware capacity, generation, port, and structural negative controls. *)
Theorem neg_tile_program_alloc_controls :
  (* NCv2 25 MiB overflow rejected, NCv3 accepts *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1 [TsAllocTile 0%nat "big"%string 128%nat [(50 * 1024)%nat] TileF32 false; TsFreeTile 0%nat]) = None /\
  is_some (allocate_trn_tile_program TrnNCv3
    (mk_test_tp "nc_v3"%string 1 [TsAllocTile 0%nat "big"%string 128%nat [(50 * 1024)%nat] TileF32 false; TsFreeTile 0%nat])) = true /\
  (* NCv2 rejects CoreBarrier & LNC=2; NCv3 accepts *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1 [TsCoreBarrier None]) = None /\
  is_some (allocate_trn_tile_program TrnNCv3
    (mk_test_tp "nc_v3"%string 2 [TsCoreBarrier None])) = true /\
  (* Trainium rejects undrained PSUM bank *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [TsContraction 0 (accum_var_ref 0 "acc"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 128%nat 128%nat 512%nat TileBF16 TamOverwrite false]) = None /\
  (* Trainium rejects duplicate tid even after free *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [TsAllocTile 0%nat "a"%string 128%nat [64%nat] TileF32 false;
       TsFreeTile 0%nat;
       TsAllocTile 0%nat "b"%string 128%nat [64%nat] TileF32 false;
       TsFreeTile 0%nat]) = None /\
  (* Trainium rejects scaled drain with use_se = true *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [TsContraction 0 (accum_var_ref 0 "acc"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
       TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat
         (Some (TscInt 2)) true]) = None /\
  (* TPU rejects nested TsAllocTile inside TsFor *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsFor "i"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
         [TsAllocTile 0%nat "t"%string 128%nat [128%nat] TileF32 false; TsFreeTile 0%nat]]) = None /\
  (* TPU rejects TsIf, TsCoreBarrier, duplicate tid *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsIf (TcondCmp TcmpLt (TixConst 0) (TixConst 1)) [] []]) = None /\
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1 [TsCoreBarrier None]) = None /\
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileF32 false;
       TsFreeTile 0%nat;
       TsAllocTile 0%nat "b"%string 128%nat [128%nat] TileF32 false;
       TsFreeTile 0%nat]) = None /\
  (* TPU v5e rejects 17 MiB VMEM overflow, v6e accepts *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsAllocTile 0%nat "big"%string 128%nat [(34 * 1024)%nat] TileF32 false; TsFreeTile 0%nat]) = None /\
  is_some (allocate_tpu_tile_program TpuV6e
    (mk_test_tp "tpu_v6e"%string 1
      [TsAllocTile 0%nat "big"%string 128%nat [(34 * 1024)%nat] TileF32 false; TsFreeTile 0%nat])) = true /\
  (* TPU v5e rejects 256x256 MXU contraction, v6e accepts (with zeroed MXU inputs) *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsAllocTile 0%nat "a"%string 256%nat [256%nat] TileBF16 true;
       TsAllocTile 1%nat "b"%string 256%nat [256%nat] TileBF16 true;
       TsAllocTile 2%nat "c"%string 256%nat [256%nat] TileF32 true;
       TsContraction 0 (tile_var_ref 2%nat "c"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 256%nat 256%nat 256%nat TileBF16 TamOverwrite false;
       TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat]) = None /\
  is_some (allocate_tpu_tile_program TpuV6e
    (mk_test_tp "tpu_v6e"%string 1
      [TsAllocTile 0%nat "a"%string 256%nat [256%nat] TileBF16 true;
       TsAllocTile 1%nat "b"%string 256%nat [256%nat] TileBF16 true;
       TsAllocTile 2%nat "c"%string 256%nat [256%nat] TileF32 true;
       TsContraction 0 (tile_var_ref 2%nat "c"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 256%nat 256%nat 256%nat TileBF16 TamOverwrite false;
       TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat])) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** (6) Adversarial audit hardening controls ([H-1], [H-3], [M-6], [L-1a]). *)
Theorem neg_audit_hardening_controls :
  (* [H-1] TsLet shadowing active TamOnLoopIv loop variable rejected *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
          [ TsLet "ki"%string (TixConst 0);
            TsContraction 0 (accum_var_ref 0 "acc"%string)
              (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
              128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
        TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ]) = None /\
  (* [H-1] Nested TsFor shadowing active TamOnLoopIv loop variable rejected *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
          [ TsFor "ki"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkSequential [];
            TsContraction 0 (accum_var_ref 0 "acc"%string)
              (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
              128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
        TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ]) = None /\
  (* [H-3] Duplicate tile var names rejected on Trainium and TPU *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsAllocTile 0%nat "dup"%string 128%nat [64%nat] TileF32 false;
        TsFreeTile 0%nat;
        TsAllocTile 1%nat "dup"%string 128%nat [64%nat] TileF32 false;
        TsFreeTile 1%nat ]) = None /\
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [ TsAllocTile 0%nat "dup"%string 128%nat [128%nat] TileF32 true;
        TsAllocTile 1%nat "dup"%string 128%nat [128%nat] TileF32 true;
        TsFreeTile 1%nat; TsFreeTile 0%nat ]) = None /\
  (* [H-3] Tile/accum var name colliding with HBM/param name or duplicate param/HBM names rejected *)
  allocate_trn_tile_program TrnNCv2
    (mk_tile_program "k"%string "nc_v2"%string
      [mk_tile_hbm_decl 0%nat "X"%string [TixConst 128; TixConst 64] [128%nat; 64%nat] TileF32 false false]
      ["X"%string] ["X"%string] [] [] [] 1 false
      [ TsAllocTile 0%nat "X"%string 128%nat [64%nat] TileF32 false; TsFreeTile 0%nat ]) = None /\
  allocate_tpu_tile_program TpuV5e
    (mk_tile_program "k"%string "tpu_v5e"%string
      [mk_tile_hbm_decl 0%nat "X"%string [TixConst 128; TixConst 128] [128%nat; 128%nat] TileF32 false false]
      ["X"%string] ["X"%string] [] [] [] 1 false
      [ TsAllocTile 0%nat "X"%string 128%nat [128%nat] TileF32 true; TsFreeTile 0%nat ]) = None /\
  allocate_trn_tile_program TrnNCv2
    (mk_tile_program "k"%string "nc_v2"%string
      [] ["P"%string; "P"%string] ["out"%string] [] [] [] 1 false []) = None /\
  allocate_trn_tile_program TrnNCv2
    (mk_tile_program "k"%string "nc_v2"%string
      [mk_tile_hbm_decl 0%nat "H"%string [TixConst 128] [128%nat] TileF32 false false;
       mk_tile_hbm_decl 1%nat "H"%string [TixConst 128] [128%nat] TileF32 true false]
      [] ["H"%string] [] [] [] 1 false []) = None /\
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsAllocAccum 0 "acc"%string 128%nat 512%nat;
        TsAllocTile 0%nat "acc"%string 128%nat [64%nat] TileF32 false;
        TsFreeTile 0%nat ]) = None /\
  (* [M-6] TPU unzeroed MXU operands rejected on v5e and v6e *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
        TsAllocTile 1%nat "b"%string 128%nat [128%nat] TileBF16 true;
        TsAllocTile 2%nat "c"%string 128%nat [128%nat] TileF32 true;
        TsContraction 0 (tile_var_ref 2%nat "c"%string) (tile_var_ref 0%nat "a"%string)
          (tile_var_ref 1%nat "b"%string) 128%nat 128%nat 128%nat TileBF16 TamOverwrite false;
        TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ]) = None /\
  allocate_tpu_tile_program TpuV6e
    (mk_test_tp "tpu_v6e"%string 1
      [ TsAllocTile 0%nat "a"%string 256%nat [256%nat] TileBF16 false;
        TsAllocTile 1%nat "b"%string 256%nat [256%nat] TileBF16 false;
        TsAllocTile 2%nat "c"%string 256%nat [256%nat] TileF32 true;
        TsContraction 0 (tile_var_ref 2%nat "c"%string) (tile_var_ref 0%nat "a"%string)
          (tile_var_ref 1%nat "b"%string) 256%nat 256%nat 256%nat TileBF16 TamOverwrite false;
        TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ]) = None /\
  (* [L-1a] Trainium TsElemScalar with use_se=true rejects non-mul/2-op/ref, accepts mul const *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsElemScalar (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "s"%string)
          TileBinAdd (TscInt 1) None true None ]) = None /\
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsElemScalar (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "s"%string)
          TileBinMul (TscInt 2) (Some (TileBinAdd, TscInt 1)) true None ]) = None /\
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsElemScalar (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "s"%string)
          TileBinMul (TscRef (tile_var_ref 2%nat "v"%string)) None true None ]) = None /\
  is_some (allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [ TsAllocTile 0%nat "d"%string 128%nat [64%nat] TileF32 false;
        TsAllocTile 1%nat "s"%string 128%nat [64%nat] TileF32 false;
        TsElemScalar (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "s"%string)
          TileBinMul (TscInt 2) None true None;
        TsFreeTile 1%nat; TsFreeTile 0%nat ])) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
