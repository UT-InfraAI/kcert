(** * The [Tf32MmaGemm] composite kernel: a uniform choice between two persistent tile loops (KCert #1697)

    The printed [Tf32MmaGemm] kernel initialises every ring slot once per CTA, takes a barrier, and then runs one of
    two copies of its persistent tile loop, chosen by a block-uniform condition ([%vx], the 16-byte alignment of the
    A and B views: 128-bit or 32-bit copies).  A tile ([vtile]) is register work (the tile's origin), then its ring
    tile ([ring_tile], AsyncSchedBlock.v); with a triangular mask a block-uniform test first decides the machine's
    zero tile, which stores +0 at its outputs, touches no slot and ends with the tile barrier.

    - [vk_trace]: the action list of the kernel for every branch and trip-count oracle;
    - [vk_okb]: the decidable shape check;
    - [vk_one_role]: a checked kernel's action list is accepted by the epoch monitor in every schedule of its one
      role, and is settled between the threads of the role ([ring_prog_items_one_role]);
    - [print_vk]: the printed kernel, a function of the term;
    - [vk_ext_okb]: the checks of the printer extension (AsyncKernelExt.v) on the kernel as one statement
      ([vk_prog]), without the loop shapes of the counter nest, which [vk_okb] replaces.

    The trusted modelling fact is the one of AsyncSchedBlock.v, extended to the tile loop: the printed tile loop runs
    some number of tiles, each as [sb_trace] of its block from window position 0, and the [scf.if] on the declared
    uniform condition runs one of its two loops (docs/TRUST_BOUNDARY.md). *)
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncEpochBridge
  AsyncRingOneRole AsyncSchedBlock AsyncOpConsistency AsyncPrimGuard AsyncKernelExt.
Import ListNotations.
Open Scope list_scope.

(** The block vote of a guarded tile (#1706 Wave 1): every warp votes [vv_pred] into its word of the vote bank
    ([vote_bank]: buffer 2, one slot), a barrier, every thread reads the [vv_warps] words into [vv_dst], then
    register work ([vv_tail]: the uniform branch on [vv_dst] between the epilogue and the exact fallback). *)
Record vvote : Type := mk_vvote {
  vv_name : string; vv_pred : string; vv_warps : nat; vv_dst : string; vv_tail : async_mlir_stmt }.

Definition vote_bank : smem_slot_ref := mk_smem_slot_ref 2 0.

Definition vote_stmt (v : vvote) : async_mlir_stmt :=
  AsyncSeq (AsyncNvvm (NvvmVoteStore (vv_name v) vote_bank (vv_warps v) (vv_pred v)))
    (AsyncSeq sbar (AsyncSeq (AsyncNvvm (NvvmVoteRead (vv_dst v) [(vote_bank, vv_warps v)])) (vv_tail v))).

(** A tile: register work, then (with a mask) a uniform test of the zero tile, then the ring tile; with a vote,
    after the tile (the ring tile's last barrier) the vote, skipped by the zero tile. *)
Record vtile : Type := mk_vtile {
  vt_pre : async_mlir_stmt;
  vt_zero : option (string * async_mlir_stmt);
  vt_ring : ring_tile;
  vt_vote : option vvote }.

(** The statement after the tile's block: the vote, under the zero test's condition when the tile has one. *)
Definition vt_post (t : vtile) : async_mlir_stmt :=
  match vt_vote t with
  | None => AsyncSkip
  | Some v => match vt_zero t with None => vote_stmt v | Some (c, _) => AsyncBranchIf c AsyncSkip (Some (vote_stmt v)) end
  end.

Definition vt_sblock (ns : nat) (t : vtile) : sblock :=
  SbSeq (SbAt (vt_pre t))
    (match vt_zero t with
     | None => rt_sblock ns (vt_ring t)
     | Some (c, z) => SbIf c (SbAt (AsyncSeq z sbar)) (rt_sblock ns (vt_ring t))
     end).

(** A persistent tile loop [scf.for iv = lo to up step st]. *)
Record tloop : Type := mk_tloop { tl_iv : string; tl_lo : string; tl_up : string; tl_st : string; tl_tile : vtile }.

(** The kernel: the initialisation of the two slots no prologue window fills (no barrier: the first prologue
    barrier orders it), and the uniform choice between two tile loops. *)
Record vkernel : Type := mk_vkernel { vk_init : async_mlir_stmt; vk_cond : string; vk_vec : tloop; vk_sca : tloop }.

Section Trace.
Variable ns nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.

(** Tile [i]: its block from window position 0, then its vote, traced at the tile loop's iteration [i] (the vote's
    evaluation; the bank has one slot, so its slot does not depend on the iteration). *)
Definition tile_trace (p : list nat) (t : vtile) (i : nat) : list epoch_action :=
  fst (sbt ns nt bo tc (p ++ [i]) 0 (vt_sblock ns t)) ++ trs ns nt bo tc i ((p ++ [i]) ++ [2]) (vt_post t).

Definition tl_trace (p : list nat) (l : tloop) : list epoch_action :=
  concat (map (tile_trace p (tl_tile l)) (seq 0 (tc p))).

Definition vk_trace (k : vkernel) : list epoch_action :=
  trs ns nt bo tc 0 [0] (vk_init k) ++
  (if bo [2] then tl_trace [2; 0] (vk_vec k) else tl_trace [2; 1] (vk_sca k)).
End Trace.

Definition vote_okb (nt : nat) (v : vvote) : bool :=
  Nat.eqb (vv_warps v * 32) nt && scl_okb (vv_tail v).

Definition vt_okb (ns nt : nat) (t : vtile) : bool :=
  sc_okb (vt_pre t) && match vt_zero t with None => true | Some (_, z) => sc_okb z end && rt_okb ns (vt_ring t) &&
  match vt_vote t with None => true | Some v => vote_okb nt v end.

Definition vk_okb (ns nt : nat) (k : vkernel) : bool :=
  init_okb ns (vk_init k) && vt_okb ns nt (tl_tile (vk_vec k)) && vt_okb ns nt (tl_tile (vk_sca k)).

Section Shapes.
Variable ns : nat.
Hypothesis Hns : 3 <= ns.
Variable nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Notation tr := (trs ns nt bo tc).
Notation sbt := (sbt ns nt bo tc).
(** The ring program of the role's [nt] threads (a barrier of the trace counts [nt + 0]), with the vote bank. *)
Local Notation M := (S (2 * ns)).
Local Notation rbar := (AsyncRingOneRole.rbar (nt + 0)).
Local Notation item_acts := (AsyncRingOneRole.item_acts ns (nt + 0)).
Local Notation item_ok := (AsyncRingOneRole.item_ok ns (nt + 0) M).
Local Notation base_ok := (AsyncRingOneRole.base_ok ns (nt + 0)).
Local Notation ring_prog_items := (AsyncRingOneRole.ring_prog_items ns (nt + 0)).

Lemma tr_sbar : forall it p, tr it p sbar = [rbar].
Proof. reflexivity. Qed.

(** A checked block is a ring tile or a skipped tile. *)
Lemma vt_base : forall t p, vt_okb ns nt t = true ->
  exists b, base_ok b /\ fst (sbt p 0 (vt_sblock ns t)) = item_acts b /\
    (vt_zero t <> None -> bo (p ++ [1]) = true -> exists l, b = TSkip l).
Proof.
  intros t p H. unfold vt_okb in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H Hr]. apply andb_prop in H as [Hp Hz].
  unfold vt_sblock. rewrite sbt_seq, sbt_at. cbn [fst snd].
  pose proof (tr_sc ns nt bo tc (vt_pre t) 0 (p ++ [0]) Hp) as Sp.
  destruct (vt_zero t) as [[c z]|].
  - rewrite sbt_if. destruct (bo (p ++ [1])).
    + rewrite sbt_at. cbn [fst]. rewrite tr_seq, tr_sbar.
      exists (TSkip (tr 0 (p ++ [0]) (vt_pre t) ++ tr 0 (((p ++ [1]) ++ [0]) ++ [0]) z)). split; [|split].
      * cbn [base_ok]. rewrite forallb_app, Sp. exact (tr_sc ns nt bo tc z 0 _ Hz).
      * cbn [AsyncRingOneRole.item_acts]. rewrite <- !app_assoc. reflexivity.
      * intros _ _. eexists. reflexivity.
    + destruct (rt_tile ns ltac:(lia) nt bo tc Hns (vt_ring t) ((p ++ [1]) ++ [1]) _ Sp Hr) as (tt & Ht & E).
      exists (TRing tt). split; [exact Ht|]. split; [exact E|]. intros _ B. discriminate.
  - destruct (rt_tile ns ltac:(lia) nt bo tc Hns (vt_ring t) (p ++ [1]) _ Sp Hr) as (tt & Ht & E).
    exists (TRing tt). split; [exact Ht|]. split; [exact E|]. intros N _. exfalso. exact (N eq_refl).
Qed.

(** The vote of a voting tile has evaluation [i]. *)
Definition vgen (i : nat) (x : titem) : Prop :=
  match x with TVote _ _ g _ | TVoteEp _ _ g _ => g = i | _ => True end.

Lemma tr_vote : forall v i q, tr i q (vote_stmt v) =
  [ActVoteStore 0 (2 * ns) (vv_warps v) i false; rbar; ActVoteRead 0 (2 * ns) (vv_warps v) i] ++ tr i (q ++ [1; 1; 1]) (vv_tail v).
Proof. intros v i q. unfold vote_stmt. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

(** A checked tile is a ring tile, a skipped tile, or one of them followed by its vote. *)
Lemma vt_item : forall t p i, vt_okb ns nt t = true ->
  exists x, item_ok x /\ tile_trace ns nt bo tc p t i = item_acts x /\ vgen i x.
Proof.
  intros t p i H. pose proof H as H0. unfold vt_okb in H0. apply andb_prop in H0 as [_ Hv].
  destruct (vt_base t (p ++ [i]) H) as (b & Hb & Eb & Hzs).
  unfold tile_trace. rewrite Eb. unfold vt_post.
  assert (Base : exists x, item_ok x /\ item_acts b ++ [] = item_acts x /\ vgen i x).
  { exists b. rewrite app_nil_r. split; [destruct b; cbn in Hb |- *; first [exact Hb|contradiction]|split; [reflexivity|]].
    destruct b; cbn in Hb |- *; first [exact I|contradiction]. }
  destruct (vt_vote t) as [v|]; [|exact Base].
  apply andb_prop in Hv as [Hw Htl]. apply Nat.eqb_eq in Hw.
  assert (Vote : forall q, exists x, item_ok x /\ item_acts b ++ tr i q (vote_stmt v) = item_acts x /\ vgen i x).
  { intros q. rewrite tr_vote. exists (TVote b (vv_warps v) i (tr i (q ++ [1; 1; 1]) (vv_tail v))).
    split; [|split; [reflexivity|reflexivity]].
    cbn [AsyncRingOneRole.item_ok]. split; [exact Hb|]. split; [lia|]. split; [lia|]. exact (tr_scl ns nt bo tc _ i _ Htl). }
  destruct (vt_zero t) as [[c z]|]; [|apply Vote].
  rewrite tr_if. destruct (bo ((p ++ [i]) ++ [2])); [exact Base|apply Vote].
Qed.

Lemma gens_ok_mono : forall its lo lo', lo <= lo' -> gens_ok lo' its -> gens_ok lo its.
Proof.
  induction its as [|x its IH]; intros lo lo' Hl H; [exact I|].
  destruct x as [t|l|b w g tl|t w g tl]; cbn [gens_ok] in *;
    [exact (IH lo lo' Hl H)|exact (IH lo lo' Hl H)| |];
    destruct H as [H1 H2]; split; [lia|exact H2|lia|exact H2].
Qed.

Lemma concat_items : forall (F : nat -> list epoch_action) n lo,
  (forall i, exists x, item_ok x /\ F i = item_acts x /\ vgen i x) ->
  exists its, Forall item_ok its /\ gens_ok lo its /\ concat (map F (seq lo n)) = flat_map item_acts its.
Proof.
  intros F n. induction n as [|n IH]; intros lo H; [exists []; split; [constructor|split; [exact I|reflexivity]]|].
  destruct (IH (S lo) H) as (its & Hits & Hg & E). destruct (H lo) as (x & Hx & Ex & Gx).
  exists (x :: its). split; [constructor; assumption|]. split.
  - destruct x as [t|l|b w g tl|t w g tl]; cbn [gens_ok vgen] in *;
      [exact (gens_ok_mono its lo (S lo) ltac:(lia) Hg)
      |exact (gens_ok_mono its lo (S lo) ltac:(lia) Hg)
      |subst g; split; [lia|exact Hg]
      |subst g; split; [lia|exact Hg]].
  - cbn [seq map concat flat_map]. rewrite Ex, E. reflexivity.
Qed.

Lemma tl_items : forall p l, vt_okb ns nt (tl_tile l) = true ->
  exists its, Forall item_ok its /\ gens_ok 0 its /\ tl_trace ns nt bo tc p l = flat_map item_acts its.
Proof. intros p l H. apply concat_items. intros i. apply vt_item. exact H. Qed.

(** A checked kernel's action list, for every branch and trip-count oracle, is a [ring_prog_items] of an
    [init_ok] initialisation and checked tiles whose votes have increasing evaluations. *)
Theorem vk_trace_ring : forall k, vk_okb ns nt k = true ->
  exists ini its, init_ok ns ini /\ Forall item_ok its /\ gens_ok 0 its /\ vk_trace ns nt bo tc k = ring_prog_items ini its.
Proof.
  intros k H. unfold vk_okb in H. apply andb_prop in H as [H Hs]. apply andb_prop in H as [Hi Hv].
  exists (tr 0 [0] (vk_init k)).
  destruct (bo [2]) eqn:B.
  - destruct (tl_items [2; 0] (vk_vec k) Hv) as (its & Hits & Hg & E). exists its.
    split; [exact (tr_init ns nt bo tc (vk_init k) [0] Hi)|]. split; [exact Hits|]. split; [exact Hg|].
    unfold vk_trace, AsyncRingOneRole.ring_prog_items. rewrite B, E. reflexivity.
  - destruct (tl_items [2; 1] (vk_sca k) Hs) as (its & Hits & Hg & E). exists its.
    split; [exact (tr_init ns nt bo tc (vk_init k) [0] Hi)|]. split; [exact Hits|]. split; [exact Hg|].
    unfold vk_trace, AsyncRingOneRole.ring_prog_items. rewrite B, E. reflexivity.
Qed.

(** The role of [nt] threads over the two rings and the vote bank ([2 * ns + 1] slots). *)
Theorem vk_one_role : layout_okb 1 (fun _ => nt) = true -> forall k, vk_okb ns nt k = true ->
  bridge_safe (ring_st0g (S (2 * ns)) nt) (solo (vk_trace ns nt bo tc k)) /\ thread_settled (vk_trace ns nt bo tc k).
Proof.
  intros HT k H. destruct (vk_trace_ring k H) as (ini & its & Hi & Hits & Hg & E). rewrite E.
  assert (HT' : layout_okb 1 (fun _ => nt + 0) = true) by (rewrite Nat.add_0_r; exact HT).
  destruct (ring_prog_items_one_role_g ns ltac:(lia) (nt + 0) M Hns ini its HT' ltac:(lia) Hi Hits Hg) as [A B].
  replace (ring_st0g (S (2 * ns)) nt) with (ring_st0g (S (2 * ns)) (nt + 0)) by (rewrite Nat.add_0_r; reflexivity).
  split; [exact A|exact B].
Qed.
End Shapes.

(** ** The kernel as one statement, for the checks of the printer extension

    A segment is the loop it prints ([print_seg] prints its bounds [lb] and [maxui(ub, lb)] instead of [%c0] and
    [ub]); a block branch is a uniform two-armed branch. *)
Fixpoint sb_prog (b : sblock) : async_mlir_stmt :=
  match b with
  | SbAt s => s
  | SbSeg iv ub args body => AsyncFor iv "%c0"%string ub "%c1"%string args body
  | SbSegN _ iv ub _ args body => AsyncFor iv "%c0"%string ub "%c1"%string args body
  | SbSeq x y => AsyncSeq (sb_prog x) (sb_prog y)
  | SbIf c x y => AsyncBranchIf c (sb_prog x) (Some (sb_prog y))
  end.

(** The tile loop's own bounds ([tl_lo], [tl_st]: the block id and the grid) are register values, not the
    constants [0] and [1] that the extension's constant table assumes of a loop's lower bound and step; the
    epoch view does not depend on them (any number of tiles), so the validator view prints them as [%c0] and
    [%c1]. *)
Definition tl_body (ns : nat) (t : vtile) : async_mlir_stmt :=
  match vt_vote t with None => sb_prog (vt_sblock ns t) | Some _ => AsyncSeq (sb_prog (vt_sblock ns t)) (vt_post t) end.

Definition tl_prog (ns : nat) (l : tloop) : async_mlir_stmt :=
  AsyncFor (tl_iv l) "%c0"%string (tl_up l) "%c1"%string [] (tl_body ns (tl_tile l)).

Definition vk_prog (ns : nat) (k : vkernel) : async_mlir_stmt :=
  AsyncSeq (vk_init k) (AsyncBranchIf (vk_cond k) (tl_prog ns (vk_vec k)) (Some (tl_prog ns (vk_sca k)))).

(** [async_cfg_consistent] without its loop shapes ([stmt_loops_ok]): the op, slot, constant, role and branch
    checks. *)
Definition vk_cfg_okb (rs : ring_spec) (threads : role_id -> nat) (uc : list string) (prog : async_mlir_stmt) : bool :=
  let occs := prog_occs prog in
  let tbl := const_table prog in
  let ifs := stmt_role_ifs (rs_roles rs) prog in
  let preds := map fst (role_table ifs) in
  nat_list_eqb (rs_roles rs) (seq 0 (List.length (rs_roles rs))) &&
  Nat.ltb 0 (rs_mbar_depth rs) &&
  stmt_elected_ok false prog &&
  forallb (occ_okb rs) occs &&
  forallb (fun rc => slot_ref_okb rs false (fst rc)) (stmt_smem_occs None prog) &&
  slot_layout_injectiveb rs (nat_dedup (map ssr_buf (prog_slot_refs prog))) &&
  table_functional const_val_eqb tbl &&
  forallb (role_if_okb threads) ifs &&
  table_functional role_val_eqb (role_table ifs) &&
  str_disjointb preds (map fst tbl) &&
  str_disjointb (stmt_branch_conds prog) (preds ++ warp_vote_names occs) &&
  str_nodupb (parity_names occs) &&
  str_disjointb (parity_names occs) (preds ++ map fst tbl) &&
  layout_okb (List.length (rs_roles rs)) threads &&
  forallb (fun c => existsb (String.eqb c) uc) (stmt_branch_conds prog).

Lemma vk_cfg_of_cfg : forall rs threads uc prog,
  async_cfg_consistent rs threads uc prog = true -> vk_cfg_okb rs threads uc prog = true.
Proof.
  intros rs threads uc prog H. unfold async_cfg_consistent in H. unfold vk_cfg_okb.
  repeat rewrite andb_true_iff in H. repeat rewrite andb_true_iff. tauto.
Qed.

(** The checks of [async_ext_consistent] other than the loop shapes, on a program [prog]. *)
Definition vk_ext_okb (rs : ring_spec) (threads : role_id -> nat) (uc : list string)
    (sig : list (string * string)) (plan : smem_plan) (prog : async_mlir_stmt) : bool :=
  let fp := ext_flatten prog in
  let vp := ext_erase fp in
  stmt_prims_okb prog && stmt_local_ifs_ok prog && stmt_elected_ok false fp &&
  vk_cfg_okb rs threads uc vp &&
  ext_names_fastb rs sig vp prog && ext_sig_fastb rs sig vp prog && ext_plan_okb rs plan vp &&
  ext_accs_fastb prog.

Theorem vk_ext_okb_parts : forall rs threads uc sig plan prog,
  vk_ext_okb rs threads uc sig plan prog = true ->
  (forall p, In p (stmt_prims prog) -> async_prim_okb p = true) /\
  stmt_local_ifs_ok prog = true /\
  stmt_elected_ok false (ext_flatten prog) = true /\
  vk_cfg_okb rs threads uc (ext_validator_prog prog) = true /\
  ext_names_okb rs sig (ext_validator_prog prog) prog = true /\
  ext_sig_okb rs sig (ext_validator_prog prog) prog = true /\
  ext_plan_okb rs plan (ext_validator_prog prog) = true /\
  ext_accs_okb prog = true.
Proof.
  intros rs threads uc sig plan prog H. unfold vk_ext_okb in H.
  repeat (apply andb_prop in H as [H ?]).
  repeat split; try assumption;
    try (apply ext_names_fastb_okb; assumption); try (apply ext_sig_fastb_okb; assumption);
    try (apply ext_accs_fastb_okb; assumption).
  apply stmt_prims_okb_spec. assumption.
Qed.

(** The kernel's gate: the shape check and the extension's checks on [vk_prog]. *)
Definition vk_gate (ns nt : nat) (rs : ring_spec) (uc : list string)
    (sig : list (string * string)) (plan : smem_plan) (k : vkernel) : bool :=
  vk_okb ns nt k && layout_okb 1 (fun _ => nt) && vk_ext_okb rs (fun _ => nt) uc sig plan (vk_prog ns k).

Theorem vk_gate_one_role : forall ns nt rs uc sig plan k, 3 <= ns -> vk_gate ns nt rs uc sig plan k = true ->
  forall bo tc, bridge_safe (ring_st0g (S (2 * ns)) nt) (solo (vk_trace ns nt bo tc k)) /\ thread_settled (vk_trace ns nt bo tc k).
Proof.
  intros ns nt rs uc sig plan k Hns H bo tc. apply andb_prop in H as [H _]. apply andb_prop in H as [H HT].
  exact (vk_one_role ns Hns nt bo tc HT k H).
Qed.

(** ** The printed kernel *)
Section VkPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.
Variable ns : nat.

Definition print_tloop (ind : string) (l : tloop) : string :=
  ind ++ "scf.for " ++ tl_iv l ++ " = " ++ tl_lo l ++ " to " ++ tl_up l ++ " step " ++ tl_st l ++ " {" ++ nvvm_newline ++
  fst (print_sb h (ind ++ "  ") "%c0" (vt_sblock ns (tl_tile l))) ++
  match vt_vote (tl_tile l) with None => "" | Some _ => print_at h (ind ++ "  ") "%c0" (vt_post (tl_tile l)) end ++
  ind ++ "}" ++ nvvm_newline.

(** The initialisation prints outside every loop context: its slot pointers are the ones the kernel preamble
    defines ([ext_print_ref_defs] with no context), at window position [0]. *)
Definition print_vk (ind : string) (k : vkernel) : string :=
  print_async_mlir_stmt_with h None ind (vk_init k) ++
  ind ++ "scf.if " ++ vk_cond k ++ " {" ++ nvvm_newline ++
  print_tloop (ind ++ "  ") (vk_vec k) ++
  ind ++ "} else {" ++ nvvm_newline ++
  print_tloop (ind ++ "  ") (vk_sca k) ++
  ind ++ "}" ++ nvvm_newline.

(** Each tile loop prints its tile from window position [%c0]: the origin, then (with a mask) the zero tile's
    branch, then the ring tile ([print_rt]). *)
Theorem print_tloop_tile : forall ind l,
  print_tloop ind l =
  ind ++ "scf.for " ++ tl_iv l ++ " = " ++ tl_lo l ++ " to " ++ tl_up l ++ " step " ++ tl_st l ++ " {" ++ nvvm_newline ++
  (print_at h (ind ++ "  ") "%c0" (vt_pre (tl_tile l)) ++
   fst (print_sb h (ind ++ "  ") "%c0"
     (match vt_zero (tl_tile l) with
      | None => rt_sblock ns (vt_ring (tl_tile l))
      | Some (c, z) => SbIf c (SbAt (AsyncSeq z sbar)) (rt_sblock ns (vt_ring (tl_tile l)))
      end)) ++
   match vt_vote (tl_tile l) with None => "" | Some _ => print_at h (ind ++ "  ") "%c0" (vt_post (tl_tile l)) end) ++
  ind ++ "}" ++ nvvm_newline.
Proof. intros. unfold print_tloop, vt_sblock. cbn [print_sb fst snd]. rewrite !nvvm_append_assoc. reflexivity. Qed.
End VkPrint.

(** ** Multi-ring persistent tile kernel (#1706 Wave 2: phase-decomposed TF32 convolution)

    Each tile runs a non-empty sequence of ring tiles ([vtm_rings] followed by [vtm_last], one per active
    width phase) inside one persistent tile-loop iteration, ending with either a combined SMEM-reusing epilogue
    in [vtm_last] or a guarded block vote whose tail ([vv_tail]) branches between a combined SMEM-reusing
    epilogue and the exact fallback ([TVoteEp], ending with a tile barrier). *)
Definition vote_ep_stmt (v : vvote) : async_mlir_stmt := AsyncSeq (vote_stmt v) sbar.

Record vtile_m : Type := mk_vtile_m {
  vtm_pre : async_mlir_stmt;
  vtm_rings : list (async_mlir_stmt * ring_tile);
  vtm_last_pre : async_mlir_stmt;
  vtm_last : ring_tile;
  vtm_vote : option vvote }.

Definition vtm_post (t : vtile_m) : async_mlir_stmt :=
  match vtm_vote t with None => AsyncSkip | Some v => vote_ep_stmt v end.

Record tloop_m : Type := mk_tloop_m {
  tlm_iv : string; tlm_lo : string; tlm_up : string; tlm_st : string; tlm_tile : vtile_m }.

Record vkernel_m : Type := mk_vkernel_m { vkm_init : async_mlir_stmt; vkm_loop : tloop_m }.

Section TraceM.
Variable ns nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.

Definition rpair_trace (p : list nat) (pr : async_mlir_stmt * ring_tile) : list epoch_action :=
  trs ns nt bo tc 0 (p ++ [0]) (fst pr) ++ fst (sbt ns nt bo tc (p ++ [1]) 0 (rt_sblock ns (snd pr))).

Fixpoint rpairs_trace (p : list nat) (k : nat) (rs : list (async_mlir_stmt * ring_tile)) : list epoch_action :=
  match rs with
  | [] => []
  | pr :: rest => rpair_trace (p ++ [k]) pr ++ rpairs_trace p (S k) rest
  end.

Definition tile_m_trace (p : list nat) (t : vtile_m) (i : nat) : list epoch_action :=
  trs ns nt bo tc 0 ((p ++ [i]) ++ [0]) (vtm_pre t) ++
  rpairs_trace ((p ++ [i]) ++ [1]) 0 (vtm_rings t) ++
  rpair_trace ((p ++ [i]) ++ [2]) (vtm_last_pre t, vtm_last t) ++
  trs ns nt bo tc i ((p ++ [i]) ++ [3]) (vtm_post t).

Definition tlm_trace (p : list nat) (l : tloop_m) : list epoch_action :=
  concat (map (tile_m_trace p (tlm_tile l)) (seq 0 (tc p))).

Definition vkm_trace (k : vkernel_m) : list epoch_action :=
  trs ns nt bo tc 0 [0] (vkm_init k) ++ tlm_trace [2] (vkm_loop k).
End TraceM.

Definition vote_ep_okb (ns nt : nat) (v : vvote) : bool :=
  Nat.eqb (vv_warps v * 32) nt && ep_okb ns (vv_tail v).

Definition vtm_okb (ns nt : nat) (t : vtile_m) : bool :=
  sc_okb (vtm_pre t) &&
  forallb (fun pr => sc_okb (fst pr) && rt_okb ns (snd pr)) (vtm_rings t) &&
  sc_okb (vtm_last_pre t) && rt_okb ns (vtm_last t) &&
  match vtm_vote t with None => true | Some v => vote_ep_okb ns nt v end.

Definition vkm_okb (ns nt : nat) (k : vkernel_m) : bool :=
  init_okb ns (vkm_init k) && vtm_okb ns nt (tlm_tile (vkm_loop k)).

Section ShapesM.
Variable ns : nat.
Hypothesis Hns : 3 <= ns.
Variable nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Notation tr := (trs ns nt bo tc).
Notation sbt := (sbt ns nt bo tc).
Local Notation M := (S (2 * ns)).
Local Notation rbar := (AsyncRingOneRole.rbar (nt + 0)).
Local Notation item_acts := (AsyncRingOneRole.item_acts ns (nt + 0)).
Local Notation item_ok := (AsyncRingOneRole.item_ok ns (nt + 0) M).
Local Notation ring_prog_items := (AsyncRingOneRole.ring_prog_items ns (nt + 0)).

Lemma rpairs_items : forall rs p k pre,
  forallb is_sc pre = true ->
  forallb (fun pr => sc_okb (fst pr) && rt_okb ns (snd pr)) rs = true ->
  match rs with
  | [] => True
  | _ => exists ts, Forall (tile_ok ns (nt + 0)) ts /\
         pre ++ rpairs_trace ns nt bo tc p k rs = flat_map item_acts (map TRing ts)
  end.
Proof.
  induction rs as [|[rp rt] rest IH]; intros p k pre Hpre Hrs; [exact I|].
  cbn [forallb] in Hrs. apply andb_prop in Hrs as [Hpr Hrest].
  apply andb_prop in Hpr as [Hrp Hrt].
  assert (Hp2 : forallb is_sc (pre ++ tr 0 ((p ++ [k]) ++ [0]) rp) = true)
    by (rewrite forallb_app, Hpre, (tr_sc ns nt bo tc rp 0 _ Hrp); reflexivity).
  destruct (rt_tile ns ltac:(lia) nt bo tc Hns rt ((p ++ [k]) ++ [1]) _ Hp2 Hrt) as (t0 & Ht0 & E0).
  destruct rest as [|pr' rest'].
  - exists [t0]. split; [constructor; [exact Ht0|constructor]|].
    cbn [rpairs_trace map flat_map item_acts]. unfold rpair_trace; cbn [fst snd].
    rewrite !app_nil_r, app_assoc. exact E0.
  - destruct (IH p (S k) [] eq_refl Hrest) as (ts & Hts & Erest).
    cbn [app] in Erest. exists (t0 :: ts). split; [constructor; assumption|].
    change (rpairs_trace ns nt bo tc p k ((rp, rt) :: pr' :: rest'))
      with (rpair_trace ns nt bo tc (p ++ [k]) (rp, rt) ++ rpairs_trace ns nt bo tc p (S k) (pr' :: rest')).
    cbn [map flat_map item_acts]. unfold rpair_trace; cbn [fst snd].
    rewrite <- Erest, <- E0. rewrite !app_assoc. reflexivity.
Qed.

Lemma gens_ok_rings : forall ts lo tail, gens_ok lo tail -> gens_ok lo (map TRing ts ++ tail).
Proof. induction ts as [|t ts IH]; intros lo tail H; [exact H|cbn; exact (IH lo tail H)]. Qed.

Lemma tr_vote_ep : forall v i q, tr i q (vote_ep_stmt v) =
  [ActVoteStore 0 (2 * ns) (vv_warps v) i false; rbar; ActVoteRead 0 (2 * ns) (vv_warps v) i] ++
  tr i ((q ++ [0]) ++ [1; 1; 1]) (vv_tail v) ++ [rbar].
Proof.
  intros v i q. unfold vote_ep_stmt. rewrite tr_seq, (tr_vote ns nt bo tc v i (q ++ [0])), (tr_sbar ns nt bo tc), <- !app_assoc.
  reflexivity.
Qed.

Lemma vtm_items : forall t p i, vtm_okb ns nt t = true ->
  exists ts last_item,
    Forall (tile_ok ns (nt + 0)) ts /\ item_ok last_item /\ vgen i last_item /\
    tile_m_trace ns nt bo tc p t i = flat_map item_acts (map TRing ts ++ [last_item]).
Proof.
  intros t p i H. unfold vtm_okb in H.
  apply andb_prop in H as [H Hvote]. apply andb_prop in H as [H Hlast].
  apply andb_prop in H as [H Hlp]. apply andb_prop in H as [Hpre Hrs].
  pose proof (tr_sc ns nt bo tc (vtm_pre t) 0 ((p ++ [i]) ++ [0]) Hpre) as Spre.
  pose proof (tr_sc ns nt bo tc (vtm_last_pre t) 0 (((p ++ [i]) ++ [2]) ++ [0]) Hlp) as Slp.
  assert (Core : exists ts tlast,
    Forall (tile_ok ns (nt + 0)) ts /\ tile_ok ns (nt + 0) tlast /\
    tr 0 ((p ++ [i]) ++ [0]) (vtm_pre t) ++
    rpairs_trace ns nt bo tc ((p ++ [i]) ++ [1]) 0 (vtm_rings t) ++
    rpair_trace ns nt bo tc ((p ++ [i]) ++ [2]) (vtm_last_pre t, vtm_last t) =
    flat_map item_acts (map TRing ts) ++ tile_acts ns (nt + 0) tlast).
  { destruct (vtm_rings t) as [|pr rest] eqn:Ers.
    - cbn [rpairs_trace app]. unfold rpair_trace; cbn [fst snd].
      assert (Hp2 : forallb is_sc (tr 0 ((p ++ [i]) ++ [0]) (vtm_pre t) ++ tr 0 (((p ++ [i]) ++ [2]) ++ [0]) (vtm_last_pre t)) = true)
        by (rewrite forallb_app, Spre, Slp; reflexivity).
      destruct (rt_tile ns ltac:(lia) nt bo tc Hns (vtm_last t) (((p ++ [i]) ++ [2]) ++ [1]) _ Hp2 Hlast) as (tl & Htl & El).
      exists [], tl. split; [constructor|split; [exact Htl|]].
      cbn [map flat_map app]. rewrite app_assoc. exact El.
    - pose proof (rpairs_items (pr :: rest) ((p ++ [i]) ++ [1]) 0 _ Spre Hrs) as [ts [Hts Er]].
      destruct (rt_tile ns ltac:(lia) nt bo tc Hns (vtm_last t) (((p ++ [i]) ++ [2]) ++ [1]) _ Slp Hlast) as (tl & Htl & El).
      exists ts, tl. split; [exact Hts|split; [exact Htl|]].
      unfold rpair_trace; cbn [fst snd]. rewrite app_assoc, Er, El. reflexivity. }
  destruct Core as (ts & tlast & Hts & Htl & Ecore).
  unfold tile_m_trace. rewrite app_assoc, app_assoc.
  replace ((tr 0 ((p ++ [i]) ++ [0]) (vtm_pre t) ++ rpairs_trace ns nt bo tc ((p ++ [i]) ++ [1]) 0 (vtm_rings t)) ++
           rpair_trace ns nt bo tc ((p ++ [i]) ++ [2]) (vtm_last_pre t, vtm_last t))
    with (tr 0 ((p ++ [i]) ++ [0]) (vtm_pre t) ++ rpairs_trace ns nt bo tc ((p ++ [i]) ++ [1]) 0 (vtm_rings t) ++
          rpair_trace ns nt bo tc ((p ++ [i]) ++ [2]) (vtm_last_pre t, vtm_last t)) by (rewrite app_assoc; reflexivity).
  rewrite Ecore. unfold vtm_post.
  destruct (vtm_vote t) as [v|].
  - unfold vote_ep_okb in Hvote. apply andb_prop in Hvote as [Hw Hep]. apply Nat.eqb_eq in Hw.
    rewrite tr_vote_ep.
    exists ts, (TVoteEp tlast (vv_warps v) i (tr i ((((p ++ [i]) ++ [3]) ++ [0]) ++ [1; 1; 1]) (vv_tail v))).
    split; [exact Hts|split; [|split; [reflexivity|]]].
    + cbn [AsyncRingOneRole.item_ok]. split; [exact Htl|split; [lia|split; [lia|]]].
      exact (tr_ep_ok ns ltac:(lia) nt bo tc (vv_tail v) i _ Hep).
    + rewrite flat_map_app. cbn [flat_map item_acts]. rewrite app_nil_r, <- !app_assoc. reflexivity.
  - exists ts, (TRing tlast). split; [exact Hts|split; [exact Htl|split; [exact I|]]].
    cbn [trs stmt_trace]. rewrite app_nil_r, flat_map_app. cbn [flat_map item_acts]. rewrite app_nil_r. reflexivity.
Qed.

Lemma concat_items_m : forall (F : nat -> list epoch_action) n lo,
  (forall i, exists ts x, Forall (tile_ok ns (nt + 0)) ts /\ item_ok x /\ vgen i x /\
     F i = flat_map item_acts (map TRing ts ++ [x])) ->
  exists its, Forall item_ok its /\ gens_ok lo its /\ concat (map F (seq lo n)) = flat_map item_acts its.
Proof.
  intros F n. induction n as [|n IH]; intros lo H; [exists []; split; [constructor|split; [exact I|reflexivity]]|].
  destruct (IH (S lo) H) as (its & Hits & Hg & E). destruct (H lo) as (ts & x & Hts & Hx & Gx & Ex).
  exists ((map TRing ts ++ [x]) ++ its). split.
  - apply Forall_app; split; [|exact Hits]. apply Forall_app; split; [|constructor; [exact Hx|constructor]].
    clear -Hts. induction Hts as [|t0 ts0 Ht0 Hts0 IHt]; cbn [map]; [constructor|constructor; [exact Ht0|exact IHt]].
  - split.
    + rewrite <- app_assoc. apply gens_ok_rings. cbn [app].
      destruct x as [t|l|b w g tl|t w g tl]; cbn [gens_ok vgen] in *;
        [exact (gens_ok_mono ns Hns its lo (S lo) ltac:(lia) Hg)
        |exact (gens_ok_mono ns Hns its lo (S lo) ltac:(lia) Hg)
        |subst g; split; [lia|exact Hg]
        |subst g; split; [lia|exact Hg]].
    + cbn [seq map concat]. rewrite Ex, E, !flat_map_app. reflexivity.
Qed.

Theorem vkm_trace_ring : forall k, vkm_okb ns nt k = true ->
  exists ini its, init_ok ns ini /\ Forall item_ok its /\ gens_ok 0 its /\ vkm_trace ns nt bo tc k = ring_prog_items ini its.
Proof.
  intros k H. unfold vkm_okb in H. apply andb_prop in H as [Hi Ht].
  exists (tr 0 [0] (vkm_init k)).
  destruct (concat_items_m (tile_m_trace ns nt bo tc [2] (tlm_tile (vkm_loop k))) (tc [2]) 0
              (fun i => vtm_items (tlm_tile (vkm_loop k)) [2] i Ht)) as (its & Hits & Hg & E).
  exists its. split; [exact (tr_init ns nt bo tc (vkm_init k) [0] Hi)|]. split; [exact Hits|]. split; [exact Hg|].
  unfold vkm_trace, tlm_trace, AsyncRingOneRole.ring_prog_items. rewrite E. reflexivity.
Qed.

Theorem vkm_one_role : layout_okb 1 (fun _ => nt) = true -> forall k, vkm_okb ns nt k = true ->
  bridge_safe (ring_st0g (S (2 * ns)) nt) (solo (vkm_trace ns nt bo tc k)) /\ thread_settled (vkm_trace ns nt bo tc k).
Proof.
  intros HT k H. destruct (vkm_trace_ring k H) as (ini & its & Hi & Hits & Hg & E). rewrite E.
  assert (HT' : layout_okb 1 (fun _ => nt + 0) = true) by (rewrite Nat.add_0_r; exact HT).
  destruct (ring_prog_items_one_role_g ns ltac:(lia) (nt + 0) M Hns ini its HT' ltac:(lia) Hi Hits Hg) as [A B].
  replace (ring_st0g (S (2 * ns)) nt) with (ring_st0g (S (2 * ns)) (nt + 0)) by (rewrite Nat.add_0_r; reflexivity).
  split; [exact A|exact B].
Qed.
End ShapesM.

Definition rpairs_prog (ns : nat) (rs : list (async_mlir_stmt * ring_tile)) : async_mlir_stmt :=
  fold_right (fun pr acc => AsyncSeq (AsyncSeq (fst pr) (sb_prog (rt_sblock ns (snd pr)))) acc) AsyncSkip rs.

Definition tlm_body (ns : nat) (t : vtile_m) : async_mlir_stmt :=
  let core := AsyncSeq (vtm_pre t)
                (AsyncSeq (rpairs_prog ns (vtm_rings t))
                  (AsyncSeq (vtm_last_pre t) (sb_prog (rt_sblock ns (vtm_last t))))) in
  match vtm_vote t with None => core | Some _ => AsyncSeq core (vtm_post t) end.

Definition tlm_prog (ns : nat) (l : tloop_m) : async_mlir_stmt :=
  AsyncFor (tlm_iv l) "%c0"%string (tlm_up l) "%c1"%string [] (tlm_body ns (tlm_tile l)).

Definition vkm_prog (ns : nat) (k : vkernel_m) : async_mlir_stmt :=
  AsyncSeq (vkm_init k) (tlm_prog ns (vkm_loop k)).

Definition vkm_gate (ns nt : nat) (rs : ring_spec) (uc : list string)
    (sig : list (string * string)) (plan : smem_plan) (k : vkernel_m) : bool :=
  vkm_okb ns nt k && layout_okb 1 (fun _ => nt) && vk_ext_okb rs (fun _ => nt) uc sig plan (vkm_prog ns k).

Theorem vkm_gate_one_role : forall ns nt rs uc sig plan k, 3 <= ns -> vkm_gate ns nt rs uc sig plan k = true ->
  forall bo tc, bridge_safe (ring_st0g (S (2 * ns)) nt) (solo (vkm_trace ns nt bo tc k)) /\ thread_settled (vkm_trace ns nt bo tc k).
Proof.
  intros ns nt rs uc sig plan k Hns H bo tc. apply andb_prop in H as [H _]. apply andb_prop in H as [H HT].
  exact (vkm_one_role ns Hns nt bo tc HT k H).
Qed.

Section VkmPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.
Variable ns : nat.

Fixpoint print_rpairs (ind : string) (k : nat) (rs : list (async_mlir_stmt * ring_tile)) : string :=
  match rs with
  | [] => ""
  | (p, r) :: rest =>
      let lb := "%kc_mr" ++ nvvm_nat k in
      ind ++ lb ++ " = arith.constant 0 : index" ++ nvvm_newline ++
      print_at h ind lb p ++ fst (print_sb h ind lb (rt_sblock ns r)) ++ print_rpairs ind (S k) rest
  end.

Definition print_tloop_m (ind : string) (l : tloop_m) : string :=
  let t := tlm_tile l in
  let b := ind ++ "  " in
  ind ++ "scf.for " ++ tlm_iv l ++ " = " ++ tlm_lo l ++ " to " ++ tlm_up l ++ " step " ++ tlm_st l ++ " {" ++ nvvm_newline ++
  print_at h b "%c0" (vtm_pre t) ++
  print_rpairs b 0 (vtm_rings t) ++
  b ++ "%kc_mrl = arith.constant 0 : index" ++ nvvm_newline ++
  print_at h b "%kc_mrl" (vtm_last_pre t) ++
  fst (print_sb h b "%kc_mrl" (rt_sblock ns (vtm_last t))) ++
  match vtm_vote t with
  | None => ""
  | Some _ =>
      b ++ "%kc_mp = arith.constant 0 : index" ++ nvvm_newline ++
      print_at h b "%kc_mp" (vtm_post t)
  end ++
  ind ++ "}" ++ nvvm_newline.

Definition print_vkm (ind : string) (k : vkernel_m) : string :=
  print_async_mlir_stmt_with h None ind (vkm_init k) ++
  print_tloop_m ind (vkm_loop k).
End VkmPrint.
