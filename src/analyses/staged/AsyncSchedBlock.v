(** * Schedule blocks: ring segments that carry the window position (KCert #1697, review 030 Q1)

    [stmt_trace] (AsyncProjection.v) starts every [AsyncFor] at the enclosing iteration index and does not advance it
    across [AsyncSeq].  The [Tf32MmaGemm] tile body is not of that shape: its ring restarts at window 0 on every tile,
    and its windows run in consecutive loop segments (steady, then loop) followed by a peeled window at the dynamic
    position the segments end at.  A schedule block ([sblock]) is that shape:

    - [SbAt s]: a straight-line statement at the current window position [pos] (its slot references are relative
      to [pos]: stage [d] of operand [b] is ring slot [b * ns + (pos + d) mod ns]);
    - [SbSeg iv ub args body]: a window loop.  It is printed [scf.for iv = lb' to ub' step %c1] where [lb'] is
      [%c0] for the first segment and the previous segment's [ub'] after it, and [ub' = arith.maxui(ub, lb')], so a
      segment whose runtime bound is below its start runs no iteration and hands the start on unchanged;
    - [SbSeq], [SbIf] (a uniform branch; both sides start at the same position).

    [sb_trace] is the role's action list of a block for a branch and a trip-count oracle, threading the position:
    a segment runs the windows [pos, max (tc p) pos).  The trusted modelling fact (TRUST_BOUNDARY.md, with the
    [AsyncFor]/[stmt_trace] fact it extends) is that the printed segment loops execute as [sb_trace] says; the printer
    lemma [print_seg_bounds] (in the printer section) shows the bounds are printed exactly as above.  On a single
    segment from position 0, [sb_trace] is [stmt_trace] of the [AsyncFor] ([sb_trace_single_seg]). *)
From Stdlib Require Import Strings.String.
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncEpochBridge AsyncRingOneRole.
Import ListNotations.
Open Scope list_scope.

Inductive sblock : Type :=
| SbAt (s : async_mlir_stmt)
| SbSeg (iv ub : string) (args : list loop_arg) (body : async_mlir_stmt)
| SbSegN (k : nat) (iv ub st : string) (args : list loop_arg) (body : async_mlir_stmt)
| SbSeq (a b : sblock)
| SbIf (cond : string) (t e : sblock).

Section Trace.
Variable T : role_id -> nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Variable cfg : async_check_cfg.
Variable roles : list role_id.

Definition seg_trace (p : list nat) (pos e : nat) (body : async_mlir_stmt) : list epoch_action :=
  concat (map (fun w => stmt_trace T bo tc cfg roles false w (p ++ [w]) body) (seq pos (e - pos))).

Definition seg_trace_n (p : list nat) (pos k n : nat) (body : async_mlir_stmt) : list epoch_action :=
  concat (map (fun j => stmt_trace T bo tc cfg roles false (pos + k * j) (p ++ [j]) body) (seq 0 n)).

(** The action list of a block from window position [pos], and the position it ends at. *)
Fixpoint sb_trace (p : list nat) (pos : nat) (b : sblock) : list epoch_action * nat :=
  match b with
  | SbAt s => (stmt_trace T bo tc cfg roles false pos p s, pos)
  | SbSeg _ _ _ body => let e := Nat.max (tc p) pos in (seg_trace p pos e body, e)
  | SbSegN k _ _ _ _ body =>
      let n := (Nat.max (tc p) pos - pos) / k in
      (seg_trace_n p pos k n body, pos + k * n)
  | SbSeq x y =>
      let r1 := sb_trace (p ++ [0]) pos x in
      let r2 := sb_trace (p ++ [1]) (snd r1) y in
      (fst r1 ++ fst r2, snd r2)
  | SbIf _ x y => if bo p then sb_trace (p ++ [0]) pos x else sb_trace (p ++ [1]) pos y
  end.

(** Review 030 Q2 (2): on one segment from position 0 the block is the [AsyncFor] of [stmt_trace]. *)
Theorem sb_trace_single_seg : forall p iv ub args body,
  fst (sb_trace p 0 (SbSeg iv ub args body)) = stmt_trace T bo tc cfg roles false 0 p (AsyncFor iv "%c0"%string ub "%c1"%string args body).
Proof. intros. cbn. unfold seg_trace. rewrite Nat.max_0_r. reflexivity. Qed.

Lemma sb_trace_pos_le : forall b p pos, pos <= snd (sb_trace p pos b).
Proof.
  induction b as [s|iv ub args body|k iv ub st args body|x IHx y IHy|c x IHx y IHy]; intros p pos; cbn.
  - lia.
  - lia.
  - lia.
  - specialize (IHx (p ++ [0]) pos). specialize (IHy (p ++ [1]) (snd (sb_trace (p ++ [0]) pos x))). lia.
  - destruct (bo p); [apply IHx|apply IHy].
Qed.
End Trace.

(** ** The ring tile as a schedule block, and its action list *)
Section RingTile.
Variable ns : nat.
Hypothesis Hns : 3 <= ns.

(** The operand rings A (buffer 0) and B (buffer 1) of [ns] stages, and the vote bank (buffer 2, one slot: the
    ring slot after both rings, #1706 Wave 1). *)
Definition rcfg : async_check_cfg :=
  mk_async_check_cfg ns [0] (fun _ => 0)
    (fun r it => if Nat.eqb (ssr_buf r) 2 then 2 * ns else ssr_buf r * ns + (it + ssr_stage r) mod ns)
    (fun m it => mr_id m + it mod ns) (fun _ _ => false).
Definition T128 : role_id -> nat := fun _ => 128.

Definition swait (k : nat) : async_mlir_stmt := AsyncNvvm (NvvmCpAsyncWaitGroup k).
Definition sbar : async_mlir_stmt := AsyncBarrier BinNums.N0.

(** One window loop segment: single window ([RSeg1]/[RSeg1Pre]) or [k] unrolled consecutive windows
    ([RSegN]/[RSegNPre], stepping by [st]); the [Pre] variants issue [g] before [wait_group (ns - 2); bar]. *)
Inductive ring_seg : Type :=
| RSeg1 (iv ub : string) (args : list loop_arg) (rw g rn : async_mlir_stmt)
| RSegN (k : nat) (iv ub st : string) (args : list loop_arg)
        (wins : list (async_mlir_stmt * async_mlir_stmt * async_mlir_stmt))
| RSeg1Pre (iv ub : string) (args : list loop_arg) (rw g rn : async_mlir_stmt)
| RSegNPre (k : nat) (iv ub st : string) (args : list loop_arg)
           (wins : list (async_mlir_stmt * async_mlir_stmt * async_mlir_stmt)).

Definition mk_seg := RSeg1.

Definition rs_iv (rs : ring_seg) : string :=
  match rs with
  | RSeg1 iv _ _ _ _ _ | RSegN _ iv _ _ _ _
  | RSeg1Pre iv _ _ _ _ _ | RSegNPre _ iv _ _ _ _ => iv
  end.
Definition rs_ub (rs : ring_seg) : string :=
  match rs with
  | RSeg1 _ ub _ _ _ _ | RSegN _ _ ub _ _ _
  | RSeg1Pre _ ub _ _ _ _ | RSegNPre _ _ ub _ _ _ => ub
  end.
Definition rs_args (rs : ring_seg) : list loop_arg :=
  match rs with
  | RSeg1 _ _ args _ _ _ | RSegN _ _ _ _ args _
  | RSeg1Pre _ _ args _ _ _ | RSegNPre _ _ _ _ args _ => args
  end.

Definition win_stmt_p (pre : bool) (w : async_mlir_stmt * async_mlir_stmt * async_mlir_stmt) : async_mlir_stmt :=
  let '(rw, g, rn) := w in
  if pre then AsyncSeq g (AsyncSeq rw (AsyncSeq (swait (ns - 2)) (AsyncSeq sbar rn)))
  else AsyncSeq rw (AsyncSeq (swait (ns - 3)) (AsyncSeq sbar (AsyncSeq g rn))).

Definition win_stmt (w : async_mlir_stmt * async_mlir_stmt * async_mlir_stmt) : async_mlir_stmt :=
  win_stmt_p false w.

Fixpoint seg_body_n_p (pre : bool) (wins : list (async_mlir_stmt * async_mlir_stmt * async_mlir_stmt)) : async_mlir_stmt :=
  match wins with
  | [] => AsyncSkip
  | w :: rest => AsyncSeq (win_stmt_p pre w) (seg_body_n_p pre rest)
  end.

Definition seg_body_n := seg_body_n_p false.

Definition seg_body (rs : ring_seg) : async_mlir_stmt :=
  match rs with
  | RSeg1 _ _ _ rw g rn => win_stmt_p false (rw, g, rn)
  | RSegN _ _ _ _ _ wins => seg_body_n_p false wins
  | RSeg1Pre _ _ _ rw g rn => win_stmt_p true (rw, g, rn)
  | RSegNPre _ _ _ _ _ wins => seg_body_n_p true wins
  end.

(** A ring tile: the [ns - 1] prologue groups (stage [st]), the reads of window 0, the segments, the reads of the
    peeled window and the epilogue. *)
Record ring_tile : Type := mk_rtile {
  rt_pro : list async_mlir_stmt; rt_r0 : async_mlir_stmt; rt_segs : list ring_seg;
  rt_rp : async_mlir_stmt; rt_ep : async_mlir_stmt }.

Definition rt_head (rt : ring_tile) : async_mlir_stmt :=
  fold_right AsyncSeq (AsyncSeq (swait (ns - 2)) (AsyncSeq sbar (rt_r0 rt))) (rt_pro rt).
Definition rt_tail (rt : ring_tile) : async_mlir_stmt :=
  AsyncSeq (rt_rp rt) (AsyncSeq (swait 0) (AsyncSeq (rt_ep rt) sbar)).
Fixpoint segs_sb (segs : list ring_seg) : sblock :=
  match segs with
  | [] => SbAt AsyncSkip
  | RSeg1 iv ub args rw g rn :: rest => SbSeq (SbSeg iv ub args (win_stmt_p false (rw, g, rn))) (segs_sb rest)
  | RSegN k iv ub st args wins :: rest => SbSeq (SbSegN k iv ub st args (seg_body_n_p false wins)) (segs_sb rest)
  | RSeg1Pre iv ub args rw g rn :: rest => SbSeq (SbSeg iv ub args (win_stmt_p true (rw, g, rn))) (segs_sb rest)
  | RSegNPre k iv ub st args wins :: rest => SbSeq (SbSegN k iv ub st args (seg_body_n_p true wins)) (segs_sb rest)
  end.
Definition rt_sblock (rt : ring_tile) : sblock := SbSeq (SbAt (rt_head rt)) (SbSeq (segs_sb (rt_segs rt)) (SbAt (rt_tail rt))).

(** A tile body: register work, then the uniform full/edge branch between two ring tiles. *)
Record tile_body : Type := mk_tbody { tb_pre : async_mlir_stmt; tb_cond : string; tb_full : ring_tile; tb_edge : ring_tile }.
Definition tb_sblock (tb : tile_body) : sblock := SbSeq (SbAt (tb_pre tb)) (SbIf (tb_cond tb) (rt_sblock (tb_full tb)) (rt_sblock (tb_edge tb))).

(** The kernel: the initialisation (no barrier: the first prologue barrier orders it) and the persistent tile
    loop (any number of tiles). *)
Record sched_kernel : Type := mk_skernel { sk_init : async_mlir_stmt; sk_tile : tile_body }.

Section Oracles.
(** The role's [nt] threads (the block). *)
Variable nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.

Definition trs (it : nat) (p : list nat) (s : async_mlir_stmt) : list epoch_action :=
  stmt_trace (fun _ => nt) bo tc rcfg [0] false it p s.
Definition sbt (p : list nat) (pos : nat) (b : sblock) : list epoch_action * nat :=
  sb_trace (fun _ => nt) bo tc rcfg [0] p pos b.

Definition sk_trace (k : sched_kernel) : list epoch_action :=
  trs 0 [0] (sk_init k) ++ List.concat (map (fun i => fst (sbt [2; i] 0 (tb_sblock (sk_tile k)))) (seq 0 (tc [2]))).
End Oracles.

(** *** Decidable shapes of the statements *)
Definition ref_at (d : nat) (r : smem_slot_ref) : bool := Nat.eqb (ssr_stage r) d && Nat.ltb (ssr_buf r) 2.

(** Register work: primitives, [mma.sync], global pointers and vector
    stores, uniform branches, per-thread branches over register work, and
    value-yielding uniform branches over register work. *)
Fixpoint sc_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmMmaSync _ _ _ _ _ _) | AsyncNvvm (NvvmMmaSyncU _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _) | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmTmapPtr _ _)
  | AsyncNvvm (NvvmVoteSync _ _ _ _)
  | AsyncNvvm (NvvmHwExpF32 _ _) | AsyncNvvm (NvvmHwDivF32 _ _ _)
  | AsyncNvvm (NvvmShflBflyF32 _ _ _) => true
  | AsyncBranchIf _ x eo => sc_okb x && match eo with Some y => sc_okb y | None => true end
  | AsyncSeq x y => sc_okb x && sc_okb y
  | AsyncLocalIf _ x => sc_okb x
  | AsyncBranchIfV _ _ x y => sc_okb x && sc_okb y
  | _ => false
  end.

(** Register work with loops and uniform branches (#1706 Wave 1: the guarded tile's uniform choice between its
    epilogue and the exact fallback loop). *)
Fixpoint scl_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncFor _ _ _ _ _ b => scl_okb b
  | AsyncBranchIf _ x eo => scl_okb x && match eo with Some y => scl_okb y | None => true end
  | AsyncSeq x y => scl_okb x && scl_okb y
  | AsyncLocalIf _ x => scl_okb x
  | _ => sc_okb s
  end.

Fixpoint rd_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmMmaSync _ _ _ _ _ _) => true
  | AsyncNvvm (NvvmMmaSyncU _ _ _ _ _ _ _) | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmVoteSync _ _ _ _)
  | AsyncNvvm (NvvmHwExpF32 _ _) | AsyncNvvm (NvvmHwDivF32 _ _ _)
  | AsyncNvvm (NvvmShflBflyF32 _ _ _) => true
  | AsyncNvvm (NvvmLdMatrix _ r _ _) | AsyncSmemLoad _ _ r _ | AsyncNvvm (NvvmLdMatrixAt _ _ r _ _)
  | AsyncNvvm (NvvmSmemLoadAt _ _ r _) => ref_at d r
  | AsyncFor _ _ _ _ _ b => scl_okb b
  | AsyncSeq x y => rd_okb d x && rd_okb d y
  | AsyncBranchIf _ x eo => rd_okb d x && match eo with Some y => rd_okb d y | None => true end
  | AsyncLocalIf _ x => scl_okb x
  | AsyncBranchIfV _ _ x y => rd_okb d x && rd_okb d y
  | _ => false
  end.

Fixpoint gbody_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSkip | AsyncPrim _ | AsyncNvvm (NvvmGlobalPtr _ _ _ _ _) => true
  | AsyncNvvm (NvvmCpAsyncSharedGlobalN _ r _ _) | AsyncNvvm (NvvmCpAsyncSharedGlobal r _ _ _ _) => ref_at d r
  | AsyncSeq x y => gbody_okb d x && gbody_okb d y
  | AsyncBranchIf _ x eo => gbody_okb d x && match eo with Some y => gbody_okb d y | None => true end
  | _ => false
  end.

(** The most copies into operand [b] on one path. *)
Fixpoint gcnt (b : nat) (s : async_mlir_stmt) : nat :=
  match s with
  | AsyncNvvm (NvvmCpAsyncSharedGlobalN _ r _ _) | AsyncNvvm (NvvmCpAsyncSharedGlobal r _ _ _ _) =>
      if Nat.eqb (ssr_buf r) b then 1 else 0
  | AsyncSeq x y => gcnt b x + gcnt b y
  | AsyncBranchIf _ x eo => Nat.max (gcnt b x) (match eo with Some y => gcnt b y | None => 0 end)
  | _ => 0
  end.

Fixpoint grp_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncBranchIf _ x (Some y) => grp_okb d x && grp_okb d y
  | AsyncSeq x (AsyncNvvm NvvmCpAsyncCommitGroup) => gbody_okb d x && Nat.leb (gcnt 0 x) 1 && Nat.leb (gcnt 1 x) 1
  | AsyncSeq x y => sc_okb x && grp_okb d y
  | _ => false
  end.

(** Whether a copy into operand [b] is on every path of a group body: one outside every branch, or one on both
    sides of a uniform branch (the split-TF32 kernel's per-operand choice of 128-bit or 32-bit copies, #1706 Wave 1). *)
Fixpoint ghas (b : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmCpAsyncSharedGlobalN _ r _ _) | AsyncNvvm (NvvmCpAsyncSharedGlobal r _ _ _ _) => Nat.eqb (ssr_buf r) b
  | AsyncSeq x y => ghas b x || ghas b y
  | AsyncBranchIf _ x (Some y) => ghas b x && ghas b y
  | _ => false
  end.

(** A full group: no branch between groups, and copies into both operands on every path (the prologue groups, so
    every slot has a writer before its first read). *)
Fixpoint gfullb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq x (AsyncNvvm NvvmCpAsyncCommitGroup) => ghas 0 x && ghas 1 x
  | AsyncSeq x y => gfullb y
  | _ => false
  end.

(** The zero group of a prologue window past the trip count: a store into its operand-0 slot, one into its
    operand-1 slot, and the commit of an empty group. *)
Definition zgrp_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq (AsyncSmemStore _ _ r0 _) (AsyncSeq (AsyncSmemStore _ _ r1 _) (AsyncNvvm NvvmCpAsyncCommitGroup)) =>
      ref_at d r0 && ref_at d r1 && Nat.eqb (ssr_buf r0) 0 && Nat.eqb (ssr_buf r1) 1
  | _ => false
  end.

(** A prologue group: full, or a branch between a full group and the zero group, after register work. *)
Fixpoint pro_okb (d : nat) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncBranchIf _ x (Some y) => grp_okb d x && gfullb x && zgrp_okb d y
  | AsyncSeq x y => (sc_okb x && pro_okb d y) || (grp_okb d s && gfullb s)
  | _ => grp_okb d s && gfullb s
  end.

Fixpoint init_slots (s : async_mlir_stmt) : option (list slot_id) :=
  match s with
  | AsyncSkip | AsyncPrim _ => Some []
  | AsyncFor _ _ _ _ _ b => if scl_okb b then Some [] else None
  | AsyncSmemStore _ _ r _ => Some [acc_slot_index rcfg r 0]
  | AsyncSeq x y => match init_slots x, init_slots y with Some a, Some b => Some (a ++ b) | _, _ => None end
  | _ => None
  end.

Definition init_okb (s : async_mlir_stmt) : bool :=
  match init_slots s with Some l => nat_list_eqb l [ns - 1; 2 * ns - 1] | None => false end.

Definition win_okb (u : nat) (w : async_mlir_stmt * async_mlir_stmt * async_mlir_stmt) : bool :=
  let '(rw, g, rn) := w in
  rd_okb (u mod ns) rw && grp_okb ((u + ns - 1) mod ns) g && rd_okb ((u + 1) mod ns) rn.

Definition seg_okb (rs : ring_seg) : bool :=
  match rs with
  | RSeg1 _ _ _ rw g rn | RSeg1Pre _ _ _ rw g rn => rd_okb 0 rw && grp_okb (ns - 1) g && rd_okb 1 rn
  | RSegN k _ _ _ _ wins | RSegNPre k _ _ _ _ wins =>
      Nat.ltb 0 k && Nat.eqb (k mod ns) 0 && Nat.eqb (length wins) k &&
      forallb (fun x => win_okb (fst x) (snd x)) (combine (seq 0 k) wins)
  end.

Fixpoint ep_wr_slots (s : async_mlir_stmt) : list (nat * nat) :=
  match s with
  | AsyncNvvm (NvvmSmemStoreN _ r _ _) => [(ssr_buf r, ssr_stage r)]
  | AsyncSeq x y => ep_wr_slots x ++ ep_wr_slots y
  | _ => []
  end.

Fixpoint ep_wr_body_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmSmemStoreN _ r _ _) => Nat.ltb (ssr_buf r) 2 && Nat.ltb (ssr_stage r) ns
  | AsyncSeq x y => ep_wr_body_okb x && ep_wr_body_okb y
  | _ => sc_okb s
  end.

Fixpoint ep_nodup_pairs (l : list (nat * nat)) : bool :=
  match l with
  | [] => true
  | (b, st) :: r =>
      negb (existsb (fun p => Nat.eqb b (fst p) && Nat.eqb st (snd p)) r) && ep_nodup_pairs r
  end.

Definition ep_wr_okb (s : async_mlir_stmt) : bool :=
  ep_wr_body_okb s && ep_nodup_pairs (ep_wr_slots s).

Fixpoint ep_rd_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm (NvvmSmemLoadAt _ _ r _) => Nat.ltb (ssr_buf r) 2 && Nat.ltb (ssr_stage r) ns
  | AsyncFor _ _ _ _ _ x => ep_rd_okb x
  | AsyncSeq x y => ep_rd_okb x && ep_rd_okb y
  | AsyncBranchIf _ x eo => ep_rd_okb x && match eo with Some y => ep_rd_okb y | None => true end
  | AsyncLocalIf _ x => sc_okb x
  | _ => sc_okb s
  end.

Fixpoint ep_okb (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncSeq p (AsyncSeq (AsyncBarrier BinNums.N0) (AsyncSeq wr (AsyncSeq (AsyncBarrier BinNums.N0) rd))) =>
      ep_okb p && ep_wr_okb wr && ep_rd_okb rd
  | AsyncBranchIf _ x eo => ep_okb x && match eo with Some y => ep_okb y | None => true end
  | _ => scl_okb s
  end.

Definition rt_okb (rt : ring_tile) : bool :=
  Nat.eqb (length (rt_pro rt)) (ns - 1) &&
  forallb (fun x => pro_okb (fst x) (snd x)) (combine (seq 0 (ns - 1)) (rt_pro rt)) &&
  rd_okb 0 (rt_r0 rt) && forallb seg_okb (rt_segs rt) && rd_okb 0 (rt_rp rt) && ep_okb (rt_ep rt).

Definition sk_okb (k : sched_kernel) : bool :=
  init_okb (sk_init k) && sc_okb (tb_pre (sk_tile k)) && rt_okb (tb_full (sk_tile k)) && rt_okb (tb_edge (sk_tile k)).

End RingTile.

(** *** The shapes give the phases of [ring_prog] for every oracle *)
Definition sb_stmt_ind (P : async_mlir_stmt -> Prop)
  (Hprim : forall p, P (AsyncPrim p)) (Hnvvm : forall op, P (AsyncNvvm op))
  (Hld : forall d pt sl w, P (AsyncSmemLoad d pt sl w))
  (Hst : forall v pt sl w, P (AsyncSmemStore v pt sl w))
  (Hbar : forall n, P (AsyncBarrier n))
  (Hfor : forall iv lo up st ia b, P b -> P (AsyncFor iv lo up st ia b))
  (Hrole : forall p a e t eo, P t -> match eo with Some eb => P eb | None => True end ->
     P (AsyncRoleIf p a e t eo))
  (Hbr : forall c t eo, P t -> match eo with Some eb => P eb | None => True end ->
     P (AsyncBranchIf c t eo))
  (Hseq : forall a b, P a -> P b -> P (AsyncSeq a b)) (Hskip : P AsyncSkip)
  (Hlocal : forall c b, P b -> P (AsyncLocalIf c b))
  (Hbrv : forall c rs t e, P t -> P e -> P (AsyncBranchIfV c rs t e)) :
  forall s, P s :=
  fix F s := match s with
  | AsyncPrim p => Hprim p
  | AsyncNvvm op => Hnvvm op
  | AsyncSmemLoad d pt sl w => Hld d pt sl w
  | AsyncSmemStore v pt sl w => Hst v pt sl w
  | AsyncBarrier n => Hbar n
  | AsyncFor iv lo up st ia b => Hfor iv lo up st ia b (F b)
  | AsyncRoleIf p a e t eo => Hrole p a e t eo (F t)
      (match eo return match eo with Some eb => P eb | None => True end with
       | Some eb => F eb | None => I end)
  | AsyncBranchIf c t eo => Hbr c t eo (F t)
      (match eo return match eo with Some eb => P eb | None => True end with
       | Some eb => F eb | None => I end)
  | AsyncSeq a b => Hseq a b (F a) (F b)
  | AsyncSkip => Hskip
  | AsyncLocalIf c b => Hlocal c b (F b)
  | AsyncBranchIfV c rs t e => Hbrv c rs t e (F t) (F e)
  end.

Section Shapes.
Variable ns : nat.
Hypothesis Hns : 0 < ns.
(** The role's threads; a barrier of the trace counts [nt + 0] ([threads_sum]). *)
Variable nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Notation tr := (trs ns nt bo tc).
Local Notation rbar := (AsyncRingOneRole.rbar (nt + 0)).
Local Notation win_acts ns := (AsyncRingOneRole.win_acts ns (nt + 0)).
Local Notation pro_acts ns := (AsyncRingOneRole.pro_acts ns (nt + 0)).
Local Notation tile_acts ns := (AsyncRingOneRole.tile_acts ns (nt + 0)).
Local Notation tile_ok ns := (AsyncRingOneRole.tile_ok ns (nt + 0)).
Local Notation ring_prog ns := (AsyncRingOneRole.ring_prog ns (nt + 0)).

Lemma ref_slot : forall d r it, ref_at d r = true ->
  acc_slot_index (rcfg ns) r it = sa ns (it + d) /\ ssr_buf r = 0 \/ acc_slot_index (rcfg ns) r it = sb ns (it + d) /\ ssr_buf r = 1.
Proof.
  intros d r it H. unfold ref_at in H. apply andb_prop in H as [Hd Hb]. apply Nat.eqb_eq in Hd. apply Nat.ltb_lt in Hb.
  cbn [rcfg acc_slot_index]. unfold sa, sb. rewrite Hd. destruct (ssr_buf r) as [|[|b]]; [left|right|lia]; cbn [Nat.eqb];
    split; try reflexivity; lia.
Qed.

Lemma prim_sc : forall pr, forallb is_sc (lower_prim_actions [0] pr) = true.
Proof.
  intros pr. unfold lower_prim_actions. cbn. rewrite app_nil_r, forallb_app.
  apply andb_true_intro. split; apply forallb_forall; intros x Hx; apply in_map_iff in Hx as (y & <- & _); reflexivity.
Qed.

Lemma tr_seq : forall it p x y, tr it p (AsyncSeq x y) = tr it (p ++ [0]) x ++ tr it (p ++ [1]) y.
Proof. reflexivity. Qed.
Lemma tr_if : forall it p c x eo, tr it p (AsyncBranchIf c x eo) =
  if bo p then tr it (p ++ [0]) x else match eo with Some y => tr it (p ++ [1]) y | None => [] end.
Proof. reflexivity. Qed.

Lemma tr_local : forall it p c x, tr it p (AsyncLocalIf c x) = tr it (p ++ [0]) x.
Proof. reflexivity. Qed.
Lemma tr_brv : forall it p c rs x y, tr it p (AsyncBranchIfV c rs x y) =
  if bo p then tr it ((p ++ [0]) ++ [0]) x ++ lower_prim_actions [0] (brv_carry_prim br_then rs)
  else tr it ((p ++ [1]) ++ [0]) y ++ lower_prim_actions [0] (brv_carry_prim br_else rs).
Proof. reflexivity. Qed.

Lemma sc_map_rd : forall l, forallb is_sc (map (ActScalarRegRead 0) l) = true.
Proof. induction l; cbn; auto. Qed.
Lemma sc_map_wr : forall l, forallb is_sc (map (ActScalarRegWrite 0) l) = true.
Proof. induction l; cbn; auto. Qed.

Lemma sc_rd : forall l j, forallb is_sc l = true -> forallb (rd_ok ns j) l = true.
Proof.
  induction l as [|x l IH]; intros j H; [reflexivity|]. cbn in H |- *. apply andb_prop in H as [H1 H2].
  rewrite (IH j H2), andb_true_r. destruct x; try discriminate; destruct r; try discriminate; reflexivity.
Qed.

Lemma forallb_concat_map {A B : Type} : forall (q : B -> bool) (f : A -> list B) l,
  (forallb q (concat (map f l)) = true) <-> forall x, In x l -> forallb q (f x) = true.
Proof.
  intros q f l. induction l as [|x l IH]; cbn; [split; [intros _ y []|reflexivity]|].
  rewrite forallb_app, andb_true_iff, IH. split; [intros [X1 X2] y [<-|Hy]; [exact X1|exact (X2 y Hy)]|].
  intros H. split; [apply H; left; reflexivity|intros y Hy; apply H; right; exact Hy].
Qed.

Lemma tr_sc : forall s it p, sc_okb s = true -> forallb is_sc (tr it p s) = true.
Proof.
  induction s as [pr|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p H; cbn in H; try discriminate.
  - apply prim_sc.
  - destruct op; try discriminate; try reflexivity; unfold trs; cbn [stmt_trace lower_nvvm_op flat_map];
      rewrite ?app_nil_r, ?map_app, ?forallb_app, ?sc_map_rd, ?sc_map_wr; reflexivity.
  - rewrite tr_if. apply andb_prop in H as [H1 H2]. destruct (bo p); [apply IHt; exact H1|].
    destruct eo as [y|]; [apply IHe; exact H2|reflexivity].
  - rewrite tr_seq, forallb_app. apply andb_prop in H as [H1 H2]. rewrite IHa, IHb by assumption. reflexivity.
  - reflexivity.
  - rewrite tr_local. apply IHl. exact H.
  - rewrite tr_brv. apply andb_prop in H as [H1 H2].
    destruct (bo p); rewrite forallb_app, prim_sc; [rewrite IHvt by exact H1|rewrite IHve by exact H2]; reflexivity.
Qed.

Lemma tr_scl : forall s it p, scl_okb s = true -> forallb is_sc (tr it p s) = true.
Proof.
  induction s as [pr|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros it p H; cbn [scl_okb] in H;
  first
    [ apply tr_sc; exact H
    | (unfold trs; cbn [stmt_trace]; apply forallb_concat_map; intros i _; apply IH; exact H)
    | (rewrite tr_if; apply andb_prop in H as [H1 H2]; destruct (bo p); [apply IHt; exact H1|];
       destruct eo as [y|]; [apply IHe; exact H2|reflexivity])
    | (rewrite tr_seq, forallb_app; apply andb_prop in H as [H1 H2]; rewrite IHa, IHb by assumption; reflexivity)
    | (rewrite tr_local; apply IHl; exact H) ].
Qed.

Lemma tr_rd : forall s d it p, rd_okb d s = true -> forallb (rd_ok ns (it + d)) (tr it p s) = true.
Proof.
  induction s as [pr|op|dd pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d it p H; cbn in H; try discriminate.
  - pose proof (prim_sc pr) as E. unfold trs. cbn [stmt_trace]. revert E. generalize (lower_prim_actions [0] pr).
    induction l as [|x l IHl]; [reflexivity|]. cbn. intros E. apply andb_prop in E as [E1 E2].
    rewrite (IHl E2), andb_true_r. destruct x; try discriminate; destruct r; try discriminate; reflexivity.
  - destruct op; try discriminate; try reflexivity; try (apply sc_rd, tr_sc; reflexivity).
    + unfold trs. cbn [stmt_trace lower_nvvm_op]. destruct (ref_slot d src_slot it H) as [[E _]|[E _]]; rewrite E; cbn; rewrite ?Nat.eqb_refl, ?orb_true_r; reflexivity.
    + assert (W : forall l, forallb (rd_ok ns (it + d)) (map (ActScalarRegWrite 0) l) = true)
        by (intros l; apply sc_rd, sc_map_wr).
      unfold trs. cbn [stmt_trace lower_nvvm_op flat_map]. rewrite app_nil_r.
      destruct (ref_slot d src_slot it H) as [[E _]|[E _]]; rewrite E; cbn [forallb]; rewrite W; cbn;
        rewrite ?Nat.eqb_refl, ?orb_true_r; reflexivity.
    + unfold trs. cbn [stmt_trace lower_nvvm_op flat_map].
      destruct (ref_slot d src_slot it H) as [[E _]|[E _]]; rewrite E; cbn; rewrite ?Nat.eqb_refl, ?orb_true_r; reflexivity.
  - unfold trs. cbn [stmt_trace]. destruct (ref_slot d sl it H) as [[E _]|[E _]]; rewrite E; cbn; rewrite ?Nat.eqb_refl, ?orb_true_r; reflexivity.
  - apply sc_rd, tr_scl. exact H.
  - rewrite tr_if. apply andb_prop in H as [H1 H2]. destruct (bo p); [apply IHt; exact H1|].
    destruct eo as [y|]; [apply IHe; exact H2|reflexivity].
  - rewrite tr_seq, forallb_app. apply andb_prop in H as [H1 H2]. rewrite IHa, IHb by assumption. reflexivity.
  - reflexivity.
  - apply sc_rd, tr_scl. exact H.
  - rewrite tr_brv. apply andb_prop in H as [H1 H2].
    destruct (bo p); rewrite forallb_app, (sc_rd _ _ (prim_sc _)); [rewrite IHvt by exact H1|rewrite IHve by exact H2]; reflexivity.
Qed.

Definition cnt (s : slot_id) (l : list slot_id) : nat := count_occ Nat.eq_dec l s.

Lemma issued_app : forall a b, issued (a ++ b) = issued a ++ issued b.
Proof. intros a b. unfold issued. apply flat_map_app. Qed.

Lemma issued_sc : forall l, forallb is_sc l = true -> issued l = [].
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]. cbn in H. apply andb_prop in H as [Hx H].
  change (x :: l) with ([x] ++ l). rewrite issued_app, IH by exact H.
  destruct x; try discriminate; destruct r; try discriminate; reflexivity.
Qed.

Lemma tr_gbody : forall s d it p, gbody_okb d s = true ->
  (forall x, In x (tr it p s) -> is_sc x = true \/ exists t, x = ActCpAsyncIssue 0 t /\ (t = sa ns (it + d) \/ t = sb ns (it + d))) /\
  cnt (sa ns (it + d)) (issued (tr it p s)) <= gcnt 0 s /\ cnt (sb ns (it + d)) (issued (tr it p s)) <= gcnt 1 s.
Proof.
  pose proof (sa_sb ns Hns) as Hab.
  induction s as [pr|op|dd pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d it p H; cbn in H; try discriminate.
  - pose proof (prim_sc pr) as E. unfold trs. cbn [stmt_trace gcnt]. rewrite (issued_sc _ E). cbn.
    split; [|lia]. intros x Hx. left. rewrite forallb_forall in E. exact (E x Hx).
  - destruct op; try discriminate.
    + unfold trs. cbn [stmt_trace lower_nvvm_op map gcnt]. destruct (ref_slot d dst_slot it H) as [[E B]|[E B]]; rewrite E, B;
        (split; [intros x [<-|[]]; right; eexists; split; [reflexivity|auto]|]); cbn; unfold cnt; cbn;
        repeat (destruct (Nat.eq_dec _ _)); solve [lia | congruence | exfalso; eapply Hab; eauto | exfalso; eapply Hab; symmetry; eauto].
    + unfold trs. cbn [stmt_trace lower_nvvm_op map gcnt]. destruct (ref_slot d dst_slot it H) as [[E B]|[E B]]; rewrite E, B;
        (split; [intros x [<-|[]]; right; eexists; split; [reflexivity|auto]|]); cbn; unfold cnt; cbn;
        repeat (destruct (Nat.eq_dec _ _)); solve [lia | congruence | exfalso; eapply Hab; eauto | exfalso; eapply Hab; symmetry; eauto].
    + match goal with |- context [tr it p ?x] => assert (E : forallb is_sc (tr it p x) = true) by (apply tr_sc; reflexivity) end.
      cbn [gcnt]. rewrite (issued_sc _ E). split; [intros x Hx; left; rewrite forallb_forall in E; exact (E x Hx)|unfold cnt; cbn; lia].
  - rewrite tr_if. apply andb_prop in H as [H1 H2]. cbn [gcnt]. destruct (bo p).
    + destruct (IHt d it (p ++ [0]) H1) as (A & B & C). split; [exact A|lia].
    + destruct eo as [y|]; [destruct (IHe d it (p ++ [1]) H2) as (A & B & C); split; [exact A|lia]|].
      cbn. split; [intros x []|unfold cnt; cbn; lia].
  - rewrite tr_seq, issued_app. apply andb_prop in H as [H1 H2]. cbn [gcnt].
    destruct (IHa d it (p ++ [0]) H1) as (A1 & B1 & C1). destruct (IHb d it (p ++ [1]) H2) as (A2 & B2 & C2).
    unfold cnt in *. rewrite !count_occ_app. split; [|split; apply Nat.add_le_mono; assumption].
    intros x Hx. apply in_app_or in Hx as [Hx|Hx]; [exact (A1 x Hx)|exact (A2 x Hx)].
  - cbn. split; [intros x []|unfold cnt; cbn; lia].
Qed.

Lemma nodup_two : forall (x y : nat) l, x <> y -> (forall z, In z l -> z = x \/ z = y) ->
  count_occ Nat.eq_dec l x <= 1 -> count_occ Nat.eq_dec l y <= 1 -> NoDup l.
Proof.
  intros x y l Hxy. induction l as [|z l IH]; intros Hin Hx Hy; constructor.
  - intros Hz. apply (count_occ_In Nat.eq_dec) in Hz. cbn in Hx, Hy.
    destruct (Hin z (or_introl eq_refl)) as [->| ->].
    + destruct (Nat.eq_dec x x); [lia|congruence].
    + destruct (Nat.eq_dec y y); [lia|congruence].
  - apply IH; [intros w Hw; apply Hin; right; exact Hw| |]; cbn in Hx, Hy;
      [destruct (Nat.eq_dec z x)|destruct (Nat.eq_dec z y)]; lia.
Qed.

Lemma issued_elems : forall l j, (forall x, In x l -> is_sc x = true \/ exists t, x = ActCpAsyncIssue 0 t /\ (t = sa ns j \/ t = sb ns j)) ->
  forall z, In z (issued l) -> z = sa ns j \/ z = sb ns j.
Proof.
  intros l j H z Hz. apply in_issued in Hz. destruct (H _ Hz) as [E|(t & E & Ht)]; [discriminate|].
  injection E as E. subst. exact Ht.
Qed.

Lemma grp_seq_inv : forall d a b, grp_okb d (AsyncSeq a b) = true ->
  (b = AsyncNvvm NvvmCpAsyncCommitGroup /\ gbody_okb d a && Nat.leb (gcnt 0 a) 1 && Nat.leb (gcnt 1 a) 1 = true) \/
  sc_okb a && grp_okb d b = true.
Proof.
  intros d a b H. destruct b; try (right; exact H).
  match type of H with context [AsyncSeq _ (AsyncNvvm ?o)] => destruct o end; try (right; exact H).
  left. split; [reflexivity|exact H].
Qed.

(** A checked group is a [grp_ok] group of the window its stage names. *)
Lemma tr_grp : forall s d it p, grp_okb d s = true -> grp_ok ns (it + d) (tr it p s).
Proof.
  pose proof (sa_sb ns Hns) as Hab.
  induction s as [pr|op|dd pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d it p H; try (cbn in H; discriminate).
  - destruct eo as [y|]; [|discriminate H]. cbn in H. apply andb_prop in H as [H1 H2].
    rewrite tr_if. destruct (bo p); [apply IHt; exact H1|apply IHe; exact H2].
  - destruct (grp_seq_inv d a b H) as [[-> Hg]|Hg].
    + apply andb_prop in Hg as [Hg Hc1]. apply andb_prop in Hg as [Hg Hc0]. apply Nat.leb_le in Hc0, Hc1.
      destruct (tr_gbody a d it (p ++ [0]) Hg) as (A & B & C).
      exists (tr it (p ++ [0]) a). split; [reflexivity|]. split; [exact A|].
      apply (nodup_two (sa ns (it + d)) (sb ns (it + d))); [apply Hab|exact (issued_elems _ _ A)|unfold cnt in B; lia|unfold cnt in C; lia].
    + apply andb_prop in Hg as [Hs Hg]. destruct (IHb d it (p ++ [1]) Hg) as (b' & E & A & N).
      pose proof (tr_sc a it (p ++ [0]) Hs) as S.
      exists (tr it (p ++ [0]) a ++ b'). rewrite tr_seq, E, app_assoc. split; [reflexivity|]. split.
      * intros x Hx. apply in_app_or in Hx as [Hx|Hx]; [left; rewrite forallb_forall in S; exact (S x Hx)|exact (A x Hx)].
      * rewrite issued_app, (issued_sc _ S). exact N.
Qed.

Lemma tr_ghas : forall s d it p, gbody_okb d s = true ->
  (ghas 0 s = true -> In (sa ns (it + d)) (issued (tr it p s))) /\ (ghas 1 s = true -> In (sb ns (it + d)) (issued (tr it p s))).
Proof.
  induction s as [pr|op|dd pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d it p H; cbn in H; try discriminate; try (split; intros G; cbn in G; discriminate G).
  - destruct op; try discriminate; try (split; intros G; cbn in G; discriminate G);
      unfold trs; cbn [stmt_trace lower_nvvm_op map ghas]; destruct (ref_slot d dst_slot it H) as [[E B]|[E B]]; rewrite E, B;
      split; intros G; cbn in G |- *; try discriminate G; tauto.
  - destruct eo as [y|]; [|split; intros G; cbn in G; discriminate G].
    rewrite tr_if. apply andb_prop in H as [H1 H2]. cbn [ghas].
    destruct (bo p); [destruct (IHt d it (p ++ [0]) H1) as [A0 A1]|destruct (IHe d it (p ++ [1]) H2) as [A0 A1]];
      split; intros G; apply andb_prop in G as [Gx Gy]; auto.
  - rewrite tr_seq, issued_app. apply andb_prop in H as [H1 H2].
    destruct (IHa d it (p ++ [0]) H1) as [A0 A1]. destruct (IHb d it (p ++ [1]) H2) as [B0 B1]. cbn [ghas].
    split; intros G; apply orb_prop in G as [G|G]; apply in_or_app;
      [left; exact (A0 G)|right; exact (B0 G)|left; exact (A1 G)|right; exact (B1 G)].
Qed.

Lemma gfull_seq_inv : forall a b, gfullb (AsyncSeq a b) = true ->
  (b = AsyncNvvm NvvmCpAsyncCommitGroup /\ ghas 0 a && ghas 1 a = true) \/ gfullb b = true.
Proof.
  intros a b H. destruct b; try (right; exact H).
  match type of H with context [AsyncSeq _ (AsyncNvvm ?o)] => destruct o end; try (right; exact H).
  left. split; [reflexivity|exact H].
Qed.

(** A checked full group copies into both slots of its window. *)
Lemma tr_gfull : forall s d it p, grp_okb d s = true -> gfullb s = true ->
  In (sa ns (it + d)) (issued (tr it p s)) /\ In (sb ns (it + d)) (issued (tr it p s)).
Proof.
  induction s as [pr|op|dd pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d it p H F; try (cbn in F; discriminate F).
  rewrite tr_seq, issued_app. destruct (gfull_seq_inv a b F) as [[-> F']|F'].
  - cbn [grp_okb] in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
    apply andb_prop in F' as [F0 F1]. destruct (tr_ghas a d it (p ++ [0]) H) as [G0 G1].
    split; apply in_or_app; left; [exact (G0 F0)|exact (G1 F1)].
  - destruct (grp_seq_inv d a b H) as [[-> _]|Hg]; [cbn in F'; discriminate F'|].
    apply andb_prop in Hg as [_ Hg]. destruct (IHb d it (p ++ [1]) Hg F') as [A B].
    split; apply in_or_app; right; assumption.
Qed.

(** A checked zero group is the [zgrp] of its window. *)
Lemma tr_zgrp : forall s d it p, zgrp_okb d s = true -> tr it p s = zgrp ns (it + d).
Proof.
  intros s d it p H.
  destruct s; try discriminate H. destruct s1; try discriminate H. destruct s2; try discriminate H.
  destruct s2_1; try discriminate H. destruct s2_2; try discriminate H. destruct op; try discriminate H.
  cbn [zgrp_okb] in H. apply andb_prop in H as [H H1]. apply andb_prop in H as [H H0]. apply andb_prop in H as [R0 R1].
  apply Nat.eqb_eq in H0, H1.
  rewrite !tr_seq. unfold trs. cbn [stmt_trace lower_nvvm_op map].
  destruct (ref_slot d slot it R0) as [[E B]|[E B]]; [|rewrite B in H0; discriminate].
  destruct (ref_slot d slot0 it R1) as [[E' B']|[E' B']]; [rewrite B' in H1; discriminate|].
  rewrite E, E'. reflexivity.
Qed.

(** Register actions before a prologue group keep it a prologue group. *)
Lemma pro_ok_sc : forall j b l, forallb is_sc b = true -> pro_ok ns j l -> pro_ok ns j (b ++ l).
Proof.
  intros j b l Hb [((b' & -> & Hx & Hnd) & Ha & Hb2)|(b' & Hs & ->)].
  - left. split; [|rewrite issued_app, (issued_sc _ Hb); split; assumption].
    exists (b ++ b'). split; [rewrite app_assoc; reflexivity|]. split.
    + intros x Hin. apply in_app_or in Hin as [Hin|Hin]; [left; rewrite forallb_forall in Hb; exact (Hb x Hin)|exact (Hx x Hin)].
    + rewrite issued_app, (issued_sc _ Hb). exact Hnd.
  - right. exists (b ++ b'). split; [rewrite forallb_app, Hb, Hs; reflexivity|rewrite app_assoc; reflexivity].
Qed.

(** A checked prologue group is a [pro_ok] group of its window. *)
Lemma tr_pro : forall s d it p, pro_okb d s = true -> pro_ok ns (it + d) (tr it p s).
Proof.
  induction s as [pr|op|dd pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros d it p H; cbn [pro_okb] in H;
    try (apply andb_prop in H as [Hg Hf]; left; split; [exact (tr_grp _ d it p Hg)|exact (tr_gfull _ d it p Hg Hf)]).
  - destruct eo as [y|]; [|apply andb_prop in H as [Hg Hf]; left; split; [exact (tr_grp _ d it p Hg)|exact (tr_gfull _ d it p Hg Hf)]].
    apply andb_prop in H as [H Hz]. apply andb_prop in H as [Hg Hf].
    rewrite tr_if. destruct (bo p).
    + left. split; [exact (tr_grp _ d it _ Hg)|exact (tr_gfull _ d it _ Hg Hf)].
    + right. exists []. split; [reflexivity|]. exact (tr_zgrp y d it _ Hz).
  - apply orb_prop in H as [H|H].
    + apply andb_prop in H as [Hs Hp]. rewrite tr_seq. apply pro_ok_sc; [exact (tr_sc a it _ Hs)|exact (IHb d it _ Hp)].
    + apply andb_prop in H as [Hg Hf]. left. split; [exact (tr_grp _ d it p Hg)|exact (tr_gfull _ d it p Hg Hf)].
Qed.

Lemma written_app : forall a b, written (a ++ b) = written a ++ written b.
Proof. intros a b. unfold written. apply flat_map_app. Qed.

Lemma written_sc : forall l, forallb is_sc l = true -> written l = [].
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]. cbn in H. apply andb_prop in H as [Hx H].
  change (x :: l) with ([x] ++ l). rewrite written_app, IH by exact H.
  destruct x; try discriminate; destruct r; try discriminate; reflexivity.
Qed.

Lemma tr_init_slots : forall s p l, init_slots ns s = Some l ->
  (forall x, In x (tr 0 p s) -> is_sc x = true \/ exists t, x = ActGenericWrite 0 t) /\ written (tr 0 p s) = l.
Proof.
  induction s as [pr|op|dd pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using sb_stmt_ind; intros q l H; cbn in H; try discriminate.
  - injection H as <-. pose proof (tr_sc (AsyncPrim pr) 0 q eq_refl) as E. split.
    + intros x Hx. left. rewrite forallb_forall in E. exact (E x Hx).
    + exact (written_sc _ E).
  - injection H as <-. split; [intros x [<-|[]]; right; eexists; reflexivity|reflexivity].
  - destruct (scl_okb b) eqn:Eb; [injection H as <-|discriminate].
    pose proof (tr_scl (AsyncFor iv lo up st ia b) 0 q Eb) as E. split.
    + intros x Hx. left. rewrite forallb_forall in E. exact (E x Hx).
    + exact (written_sc _ E).
  - destruct (init_slots ns a) as [la|] eqn:Ea; [|discriminate]. destruct (init_slots ns b) as [lb|] eqn:Eb; [|discriminate].
    injection H as <-. destruct (IHa (q ++ [0]) la eq_refl) as [A1 W1]. destruct (IHb (q ++ [1]) lb eq_refl) as [A2 W2].
    rewrite tr_seq, written_app, W1, W2. split; [|reflexivity].
    intros x Hx. apply in_app_or in Hx as [Hx|Hx]; [exact (A1 x Hx)|exact (A2 x Hx)].
  - injection H as <-. split; [intros x []|reflexivity].
Qed.

Lemma tr_init : forall s p, init_okb ns s = true -> init_ok ns (tr 0 p s).
Proof.
  intros s p H. unfold init_okb in H. destruct (init_slots ns s) as [l|] eqn:E; [|discriminate].
  destruct (tr_init_slots s p l E) as [A B]. split; [exact A|]. rewrite B. apply nat_list_eqb_eq. exact H.
Qed.

Lemma flat_map_ext_in : forall {A B : Type} (f g : A -> list B) l, (forall x, In x l -> f x = g x) ->
  flat_map f l = flat_map g l.
Proof.
  intros A B f g l H. induction l as [|x l IH]; [reflexivity|]. cbn.
  rewrite H by (left; reflexivity). rewrite IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

(** The prologue: [ns - 1] groups at stages [k ..], each a [grp_ok] group of its window. *)
Lemma head_trace : forall l k it p z, forallb (fun x => pro_okb (fst x) (snd x)) (combine (seq k (length l)) l) = true ->
  exists f p', (forall i, k <= i < k + length l -> pro_ok ns (it + i) (f i)) /\
    tr it p (fold_right AsyncSeq z l) = flat_map f (seq k (length l)) ++ tr it p' z.
Proof.
  induction l as [|x l IH]; intros k it p z H.
  - exists (fun _ => []), p. split; [intros i Hi; cbn in Hi; lia|reflexivity].
  - cbn in H. apply andb_prop in H as [Hx H].
    destruct (IH (S k) it (p ++ [1]) z H) as (f & p' & Hf & E).
    exists (fun i => if Nat.eqb i k then tr it (p ++ [0]) x else f i), p'. split.
    + intros i Hi. destruct (Nat.eqb_spec i k) as [->|Hne]; [|apply Hf; cbn in Hi; lia].
      exact (tr_pro x k it (p ++ [0]) Hx).
    + cbn [fold_right length seq]. rewrite tr_seq, E. cbn [flat_map]. rewrite Nat.eqb_refl, <- app_assoc. do 2 f_equal.
      apply flat_map_ext_in. intros i Hi. apply in_seq in Hi. destruct (Nat.eqb_spec i k); [lia|reflexivity].
Qed.

Lemma head_z : forall k it P r0, tr it P (AsyncSeq (swait k) (AsyncSeq sbar r0)) =
  [ActCpAsyncWait 0 k; rbar] ++ tr it (P ++ [1; 1]) r0.
Proof. intros. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

Lemma tail_tr : forall rt it P, tr it P (rt_tail rt) =
  tr it (P ++ [0]) (rt_rp rt) ++ [ActCpAsyncWait 0 0] ++ tr it (P ++ [1; 1; 0]) (rt_ep rt) ++ [rbar].
Proof. intros. unfold rt_tail. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

Lemma win_stmt_tr : forall rw g rn w P, tr w P (win_stmt_p ns false (rw, g, rn)) =
  tr w (P ++ [0]) rw ++ [ActCpAsyncWait 0 (ns - 3); rbar] ++ tr w (P ++ [1; 1; 1; 0]) g ++
  tr w (P ++ [1; 1; 1; 1]) rn.
Proof. intros. unfold win_stmt_p. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

Lemma win_stmt_pre_tr : forall rw g rn w P, tr w P (win_stmt_p ns true (rw, g, rn)) =
  tr w (P ++ [0]) g ++ tr w (P ++ [1; 0]) rw ++ [ActCpAsyncWait 0 (ns - 2); rbar] ++
  tr w (P ++ [1; 1; 1; 1]) rn.
Proof. intros. unfold win_stmt_p. rewrite !tr_seq, <- !app_assoc. reflexivity. Qed.

Notation sbt := (sbt ns nt bo tc).

Lemma sbt_at : forall p pos s, sbt p pos (SbAt s) = (tr pos p s, pos).
Proof. reflexivity. Qed.
Lemma sbt_seg : forall p pos iv ub args body, sbt p pos (SbSeg iv ub args body) =
  (concat (map (fun w => tr w (p ++ [w]) body) (seq pos (Nat.max (tc p) pos - pos))), Nat.max (tc p) pos).
Proof. reflexivity. Qed.
Lemma sbt_segn : forall p pos k iv ub st args body, sbt p pos (SbSegN k iv ub st args body) =
  let n := (Nat.max (tc p) pos - pos) / k in
  (concat (map (fun j => tr (pos + k * j) (p ++ [j]) body) (seq 0 n)), pos + k * n).
Proof. reflexivity. Qed.
Lemma sbt_seq : forall p pos x y, sbt p pos (SbSeq x y) =
  (fst (sbt (p ++ [0]) pos x) ++ fst (sbt (p ++ [1]) (snd (sbt (p ++ [0]) pos x)) y),
   snd (sbt (p ++ [1]) (snd (sbt (p ++ [0]) pos x)) y)).
Proof. reflexivity. Qed.
Lemma sbt_if : forall p pos c x y, sbt p pos (SbIf c x y) = if bo p then sbt (p ++ [0]) pos x else sbt (p ++ [1]) pos y.
Proof. reflexivity. Qed.
Lemma sbt_pos_le : forall b p pos, pos <= snd (sbt p pos b).
Proof. intros. apply sb_trace_pos_le. Qed.

Definition win_l (pre : nat -> bool) (g rw rn : nat -> list epoch_action) (w : nat) : list epoch_action :=
  if pre w then g w ++ rw w ++ [ActCpAsyncWait 0 (ns - 2); rbar] ++ rn w
  else rw w ++ [ActCpAsyncWait 0 (ns - 3); rbar] ++ g w ++ rn w.
Definition win_good (g rw rn : nat -> list epoch_action) (w : nat) : Prop :=
  grp_ok ns (w + ns - 1) (g w) /\ forallb (rd_ok ns w) (rw w) = true /\ forallb (rd_ok ns (S w)) (rn w) = true.

Lemma rd_ok_mod : forall j1 j2 x, j1 mod ns = j2 mod ns -> rd_ok ns j1 x = rd_ok ns j2 x.
Proof.
  intros j1 j2 x H. destruct x; try reflexivity. destruct r; try reflexivity.
  unfold rd_ok, sa, sb. rewrite H. reflexivity.
Qed.

Lemma forallb_rd_ok_mod : forall j1 j2 l, j1 mod ns = j2 mod ns ->
  forallb (rd_ok ns j1) l = true -> forallb (rd_ok ns j2) l = true.
Proof.
  intros j1 j2 l Hm H. rewrite forallb_forall in H |- *. intros x Hx.
  rewrite <- (rd_ok_mod j1 j2 x Hm). exact (H x Hx).
Qed.

Lemma grp_ok_mod : forall j1 j2 l, j1 mod ns = j2 mod ns -> grp_ok ns j1 l -> grp_ok ns j2 l.
Proof.
  intros j1 j2 l Hm (b & E & A & N). exists b. split; [exact E|]. split; [|exact N].
  intros x Hx. destruct (A x Hx) as [Hsc|(s & -> & Hs)]; [left; exact Hsc|right; exists s; split; [reflexivity|]].
  unfold sa, sb in *. rewrite <- Hm. exact Hs.
Qed.

Lemma seg_body_n_trace : forall pre wins u0 it P,
  forallb (fun x => win_okb ns (fst x) (snd x)) (combine (seq u0 (length wins)) wins) = true ->
  exists g rw rn, (forall u, u0 <= u < u0 + length wins -> win_good g rw rn (it + u)) /\
    tr it P (seg_body_n_p ns pre wins) = flat_map (win_l (fun _ => pre) g rw rn) (seq (it + u0) (length wins)).
Proof.
  intros pre. induction wins as [|[[rw0 g0] rn0] rest IH]; intros u0 it P H.
  - exists (fun _ => []), (fun _ => []), (fun _ => []). split; [intros u Hu; cbn in Hu; lia|reflexivity].
  - cbn [length seq combine forallb] in H. apply andb_prop in H as [Hw Hrest].
    cbn [fst snd win_okb] in Hw. apply andb_prop in Hw as [Hw Hrn]. apply andb_prop in Hw as [Hrw Hgg].
    destruct (IH (S u0) it (P ++ [1]) Hrest) as (g' & rw' & rn' & Hgood & Erest).
    let gp := constr:(if pre then (P ++ [0]) ++ [0] else (P ++ [0]) ++ [1; 1; 1; 0]) in
    let rp := constr:(if pre then (P ++ [0]) ++ [1; 0] else (P ++ [0]) ++ [0]) in
    exists (fun w => if Nat.eqb w (it + u0) then tr it gp g0 else g' w),
           (fun w => if Nat.eqb w (it + u0) then tr it rp rw0 else rw' w),
           (fun w => if Nat.eqb w (it + u0) then tr it ((P ++ [0]) ++ [1; 1; 1; 1]) rn0 else rn' w).
    split.
    + intros u Hu. unfold win_good. cbv beta. destruct (Nat.eqb_spec (it + u) (it + u0)) as [Heq|Hne]; cbv iota.
      * assert (Hu0 : u = u0) by lia. subst u. split; [|split].
        -- apply (grp_ok_mod (it + (u0 + ns - 1) mod ns)).
           ++ rewrite Nat.Div0.add_mod_idemp_r. f_equal. lia.
           ++ exact (tr_grp g0 ((u0 + ns - 1) mod ns) it _ Hgg).
        -- apply (forallb_rd_ok_mod (it + u0 mod ns)).
           ++ rewrite Nat.Div0.add_mod_idemp_r. reflexivity.
           ++ exact (tr_rd rw0 (u0 mod ns) it _ Hrw).
        -- apply (forallb_rd_ok_mod (it + (u0 + 1) mod ns)).
           ++ rewrite Nat.Div0.add_mod_idemp_r. f_equal. lia.
           ++ exact (tr_rd rn0 ((u0 + 1) mod ns) it ((P ++ [0]) ++ [1; 1; 1; 1]) Hrn).
      * apply Hgood. cbn [length] in Hu. lia.
    + cbn [seg_body_n_p length seq flat_map]. rewrite tr_seq, Erest.
      destruct pre; [rewrite win_stmt_pre_tr|rewrite win_stmt_tr];
        unfold win_l; cbv beta; rewrite Nat.eqb_refl; cbv iota; rewrite <- !app_assoc;
        do 4 f_equal;
        replace (S (it + u0)) with (it + S u0) by lia;
        apply flat_map_ext_in; intros w Hw; apply in_seq in Hw;
        unfold win_l; cbv beta; destruct (Nat.eqb_spec w (it + u0)); try lia; reflexivity.
Qed.

Lemma seg_trace_n_wins : forall pre n j0 pos k wins p, 0 < k -> length wins = k ->
  forallb (fun x => win_okb ns (fst x) (snd x)) (combine (seq 0 k) wins) = true ->
  exists g rw rn, (forall w, pos + k * j0 <= w < pos + k * (j0 + n) -> win_good g rw rn w) /\
    concat (map (fun j => tr (pos + k * j) (p ++ [j]) (seg_body_n_p ns pre wins)) (seq j0 n)) =
    flat_map (win_l (fun _ => pre) g rw rn) (seq (pos + k * j0) (k * n)).
Proof.
  intros pre. induction n as [|n IH]; intros j0 pos k wins p Hk Hlen Hw.
  - exists (fun _ => []), (fun _ => []), (fun _ => []). split; [intros w Hw0; lia|].
    rewrite Nat.mul_0_r. reflexivity.
  - cbn [seq map concat].
    rewrite <- Hlen in Hw.
    destruct (seg_body_n_trace pre wins 0 (pos + k * j0) (p ++ [j0]) Hw) as (g0 & rw0 & rn0 & Hg0 & E0).
    rewrite Hlen in Hw, Hg0, E0. rewrite Nat.add_0_r in E0.
    destruct (IH (S j0) pos k wins p Hk Hlen Hw) as (g1 & rw1 & rn1 & Hg1 & E1).
    rewrite E0, E1.
    set (cut := pos + k * S j0).
    exists (fun w => if Nat.ltb w cut then g0 w else g1 w),
           (fun w => if Nat.ltb w cut then rw0 w else rw1 w),
           (fun w => if Nat.ltb w cut then rn0 w else rn1 w).
    split.
    + intros w Hw0. unfold win_good. cbv beta. destruct (Nat.ltb_spec w cut) as [Hlt|Hge]; cbv iota.
      * replace w with ((pos + k * j0) + (w - (pos + k * j0))) by lia.
        apply Hg0. unfold cut in Hlt. lia.
      * apply Hg1. unfold cut in Hge. lia.
    + replace (k * S n) with (k + k * n) by lia. rewrite seq_app, flat_map_app.
      replace (pos + k * j0 + k) with cut by (unfold cut; lia).
      f_equal.
      * apply flat_map_ext_in. intros w Hw0. apply in_seq in Hw0.
        unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_lt w cut)) by (unfold cut; lia). reflexivity.
      * apply flat_map_ext_in. intros w Hw0. apply in_seq in Hw0.
        unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_ge w cut)) by lia. reflexivity.
Qed.

(** The segments run the windows [pos ..] up to the position they end at, consecutively. *)
Lemma segs_trace : forall segs p pos, forallb (seg_okb ns) segs = true ->
  exists pre g rw rn, (forall w, pos <= w < snd (sbt p pos (segs_sb ns segs)) -> win_good g rw rn w) /\
    fst (sbt p pos (segs_sb ns segs)) = flat_map (win_l pre g rw rn) (seq pos (snd (sbt p pos (segs_sb ns segs)) - pos)).
Proof.
  induction segs as [|rs rest IH]; intros p pos H.
  - exists (fun _ => false), (fun _ => []), (fun _ => []), (fun _ => []). cbn [segs_sb]. rewrite sbt_at. cbn [fst snd].
    split; [intros w Hw; lia|]. rewrite Nat.sub_diag. reflexivity.
  - cbn [forallb] in H. apply andb_prop in H as [Hs H].
    destruct rs as [iv ub args rw0 g0 rn0 | k iv ub st args wins | iv ub args rw0 g0 rn0 | k iv ub st args wins].
    + cbn [segs_sb]. rewrite sbt_seq, sbt_seg. cbn [fst snd].
      set (e1 := Nat.max (tc (p ++ [0])) pos).
      destruct (IH (p ++ [1]) e1 H) as (pre' & g' & rw' & rn' & Hg & E). rewrite E.
      pose proof (sbt_pos_le (segs_sb ns rest) (p ++ [1]) e1) as Hle.
      set (e := snd (sbt (p ++ [1]) e1 (segs_sb ns rest))) in *.
      assert (He1 : pos <= e1) by (unfold e1; lia).
      cbn [seg_okb] in Hs. apply andb_prop in Hs as [Hs Hrn]. apply andb_prop in Hs as [Hrw Hgg].
      exists (fun w => if Nat.ltb w e1 then false else pre' w),
             (fun w => if Nat.ltb w e1 then tr w (((p ++ [0]) ++ [w]) ++ [1; 1; 1; 0]) g0 else g' w),
             (fun w => if Nat.ltb w e1 then tr w (((p ++ [0]) ++ [w]) ++ [0]) rw0 else rw' w),
             (fun w => if Nat.ltb w e1 then tr w (((p ++ [0]) ++ [w]) ++ [1; 1; 1; 1]) rn0 else rn' w).
      split.
      * intros w Hw. unfold win_good. cbv beta. destruct (Nat.ltb_spec w e1) as [Hw1|Hw1]; cbv iota.
        -- split; [|split].
           ++ pose proof (tr_grp g0 (ns - 1) w (((p ++ [0]) ++ [w]) ++ [1; 1; 1; 0]) Hgg) as R.
              replace (w + ns - 1) with (w + (ns - 1)) by lia. exact R.
           ++ pose proof (tr_rd rw0 0 w (((p ++ [0]) ++ [w]) ++ [0]) Hrw) as R. rewrite Nat.add_0_r in R. exact R.
           ++ pose proof (tr_rd rn0 1 w (((p ++ [0]) ++ [w]) ++ [1; 1; 1; 1]) Hrn) as R. rewrite Nat.add_1_r in R. exact R.
        -- exact (Hg w ltac:(lia)).
      * replace (e - pos) with ((e1 - pos) + (e - e1)) by lia. rewrite seq_app, flat_map_app.
        replace (pos + (e1 - pos)) with e1 by lia. f_equal.
        -- rewrite flat_map_concat_map. f_equal. apply map_ext_in. intros w Hw. apply in_seq in Hw.
           unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_lt w e1)) by lia. cbv iota. apply win_stmt_tr.
        -- apply flat_map_ext_in. intros w Hw. apply in_seq in Hw. unfold win_l. cbv beta.
           rewrite (proj2 (Nat.ltb_ge w e1)) by lia. reflexivity.
    + cbn [segs_sb]. rewrite sbt_seq, sbt_segn. cbn [fst snd].
      set (n1 := (Nat.max (tc (p ++ [0])) pos - pos) / k).
      set (e1 := pos + k * n1).
      destruct (IH (p ++ [1]) e1 H) as (pre' & g' & rw' & rn' & Hg & E). rewrite E.
      pose proof (sbt_pos_le (segs_sb ns rest) (p ++ [1]) e1) as Hle.
      set (e := snd (sbt (p ++ [1]) e1 (segs_sb ns rest))) in *.
      assert (He1 : pos <= e1) by (unfold e1; lia).
      cbn [seg_okb] in Hs. apply andb_prop in Hs as [Hs Hwins]. apply andb_prop in Hs as [Hs Hlen].
      apply andb_prop in Hs as [Hk _].
      apply Nat.ltb_lt in Hk. apply Nat.eqb_eq in Hlen.
      destruct (seg_trace_n_wins false n1 0 pos k wins (p ++ [0]) Hk Hlen Hwins) as (g0 & rw0 & rn0 & Hg0 & E0).
      rewrite Nat.mul_0_r, Nat.add_0_r in Hg0, E0. rewrite Nat.add_0_l in Hg0. rewrite E0.
      exists (fun w => if Nat.ltb w e1 then false else pre' w),
             (fun w => if Nat.ltb w e1 then g0 w else g' w),
             (fun w => if Nat.ltb w e1 then rw0 w else rw' w),
             (fun w => if Nat.ltb w e1 then rn0 w else rn' w).
      split.
      * intros w Hw. unfold win_good. cbv beta. destruct (Nat.ltb_spec w e1) as [Hw1|Hw1]; cbv iota.
        -- exact (Hg0 w ltac:(unfold e1 in Hw1; lia)).
        -- exact (Hg w ltac:(lia)).
      * replace (e - pos) with ((e1 - pos) + (e - e1)) by lia. rewrite seq_app, flat_map_app.
        replace (pos + (e1 - pos)) with e1 by lia. replace (e1 - pos) with (k * n1) by (unfold e1; lia).
        f_equal.
        -- apply flat_map_ext_in. intros w Hw. apply in_seq in Hw.
           unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_lt w e1)) by (unfold e1; lia). reflexivity.
        -- apply flat_map_ext_in. intros w Hw. apply in_seq in Hw.
           unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_ge w e1)) by lia. reflexivity.
    + cbn [segs_sb]. rewrite sbt_seq, sbt_seg. cbn [fst snd].
      set (e1 := Nat.max (tc (p ++ [0])) pos).
      destruct (IH (p ++ [1]) e1 H) as (pre' & g' & rw' & rn' & Hg & E). rewrite E.
      pose proof (sbt_pos_le (segs_sb ns rest) (p ++ [1]) e1) as Hle.
      set (e := snd (sbt (p ++ [1]) e1 (segs_sb ns rest))) in *.
      assert (He1 : pos <= e1) by (unfold e1; lia).
      cbn [seg_okb] in Hs. apply andb_prop in Hs as [Hs Hrn]. apply andb_prop in Hs as [Hrw Hgg].
      exists (fun w => if Nat.ltb w e1 then true else pre' w),
             (fun w => if Nat.ltb w e1 then tr w (((p ++ [0]) ++ [w]) ++ [0]) g0 else g' w),
             (fun w => if Nat.ltb w e1 then tr w (((p ++ [0]) ++ [w]) ++ [1; 0]) rw0 else rw' w),
             (fun w => if Nat.ltb w e1 then tr w (((p ++ [0]) ++ [w]) ++ [1; 1; 1; 1]) rn0 else rn' w).
      split.
      * intros w Hw. unfold win_good. cbv beta. destruct (Nat.ltb_spec w e1) as [Hw1|Hw1]; cbv iota.
        -- split; [|split].
           ++ pose proof (tr_grp g0 (ns - 1) w (((p ++ [0]) ++ [w]) ++ [0]) Hgg) as R.
              replace (w + ns - 1) with (w + (ns - 1)) by lia. exact R.
           ++ pose proof (tr_rd rw0 0 w (((p ++ [0]) ++ [w]) ++ [1; 0]) Hrw) as R. rewrite Nat.add_0_r in R. exact R.
           ++ pose proof (tr_rd rn0 1 w (((p ++ [0]) ++ [w]) ++ [1; 1; 1; 1]) Hrn) as R. rewrite Nat.add_1_r in R. exact R.
        -- exact (Hg w ltac:(lia)).
      * replace (e - pos) with ((e1 - pos) + (e - e1)) by lia. rewrite seq_app, flat_map_app.
        replace (pos + (e1 - pos)) with e1 by lia. f_equal.
        -- rewrite flat_map_concat_map. f_equal. apply map_ext_in. intros w Hw. apply in_seq in Hw.
           unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_lt w e1)) by lia. cbv iota. apply win_stmt_pre_tr.
        -- apply flat_map_ext_in. intros w Hw. apply in_seq in Hw. unfold win_l. cbv beta.
           rewrite (proj2 (Nat.ltb_ge w e1)) by lia. reflexivity.
    + cbn [segs_sb]. rewrite sbt_seq, sbt_segn. cbn [fst snd].
      set (n1 := (Nat.max (tc (p ++ [0])) pos - pos) / k).
      set (e1 := pos + k * n1).
      destruct (IH (p ++ [1]) e1 H) as (pre' & g' & rw' & rn' & Hg & E). rewrite E.
      pose proof (sbt_pos_le (segs_sb ns rest) (p ++ [1]) e1) as Hle.
      set (e := snd (sbt (p ++ [1]) e1 (segs_sb ns rest))) in *.
      assert (He1 : pos <= e1) by (unfold e1; lia).
      cbn [seg_okb] in Hs. apply andb_prop in Hs as [Hs Hwins]. apply andb_prop in Hs as [Hs Hlen].
      apply andb_prop in Hs as [Hk _].
      apply Nat.ltb_lt in Hk. apply Nat.eqb_eq in Hlen.
      destruct (seg_trace_n_wins true n1 0 pos k wins (p ++ [0]) Hk Hlen Hwins) as (g0 & rw0 & rn0 & Hg0 & E0).
      rewrite Nat.mul_0_r, Nat.add_0_r in Hg0, E0. rewrite Nat.add_0_l in Hg0. rewrite E0.
      exists (fun w => if Nat.ltb w e1 then true else pre' w),
             (fun w => if Nat.ltb w e1 then g0 w else g' w),
             (fun w => if Nat.ltb w e1 then rw0 w else rw' w),
             (fun w => if Nat.ltb w e1 then rn0 w else rn' w).
      split.
      * intros w Hw. unfold win_good. cbv beta. destruct (Nat.ltb_spec w e1) as [Hw1|Hw1]; cbv iota.
        -- exact (Hg0 w ltac:(unfold e1 in Hw1; lia)).
        -- exact (Hg w ltac:(lia)).
      * replace (e - pos) with ((e1 - pos) + (e - e1)) by lia. rewrite seq_app, flat_map_app.
        replace (pos + (e1 - pos)) with e1 by lia. replace (e1 - pos) with (k * n1) by (unfold e1; lia).
        f_equal.
        -- apply flat_map_ext_in. intros w Hw. apply in_seq in Hw.
           unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_lt w e1)) by (unfold e1; lia). reflexivity.
        -- apply flat_map_ext_in. intros w Hw. apply in_seq in Hw.
           unfold win_l. cbv beta. rewrite (proj2 (Nat.ltb_ge w e1)) by lia. reflexivity.
Qed.

Lemma grp_pre : forall pre j l, forallb is_sc pre = true -> grp_ok ns j l -> grp_ok ns j (pre ++ l).
Proof.
  intros pre j l Hp (b & E & A & N). exists (pre ++ b). split; [rewrite E, app_assoc; reflexivity|]. split.
  - intros x Hx. apply in_app_or in Hx as [Hx|Hx]; [left; rewrite forallb_forall in Hp; exact (Hp x Hx)|exact (A x Hx)].
  - rewrite issued_app, (issued_sc _ Hp). exact N.
Qed.

Lemma pro_pre : forall pre j l, forallb is_sc pre = true -> pro_ok ns j l -> pro_ok ns j (pre ++ l).
Proof.
  intros pre j l Hp [(G & A & B)|(b & Hb & ->)].
  - left. split; [exact (grp_pre pre j l Hp G)|]. rewrite issued_app, (issued_sc _ Hp). split; [exact A|exact B].
  - right. exists (pre ++ b). split; [rewrite forallb_app, Hp, Hb; reflexivity|rewrite app_assoc; reflexivity].
Qed.

Lemma grp_commit : forall j, grp_ok ns j [ActCpAsyncCommit 0].
Proof. intros j. exists []. split; [reflexivity|]. split; [intros x []|constructor]. Qed.

Lemma ep_slot_inj : forall it b1 s1 b2 s2, b1 < 2 -> s1 < ns -> b2 < 2 -> s2 < ns ->
  b1 * ns + (it + s1) mod ns = b2 * ns + (it + s2) mod ns -> b1 = b2 /\ s1 = s2.
Proof.
  intros it b1 s1 b2 s2 Hb1 Hs1 Hb2 Hs2 E.
  pose proof (Nat.mod_upper_bound (it + s1) ns ltac:(lia)) as M1.
  pose proof (Nat.mod_upper_bound (it + s2) ns ltac:(lia)) as M2.
  assert (Hb : b1 = b2) by (destruct b1 as [|[|]]; destruct b2 as [|[|]]; lia). subst b2.
  assert (Hm : (it + s1) mod ns = (it + s2) mod ns) by lia.
  split; [reflexivity|].
  destruct (Nat.lt_trichotomy s1 s2) as [Hlt|[Heq|Hgt]]; [|exact Heq|].
  - exfalso. apply (mod_off ns Hns (it + s1) (s2 - s1) ltac:(lia)).
    replace (it + s1 + (s2 - s1)) with (it + s2) by lia. symmetry; exact Hm.
  - exfalso. apply (mod_off ns Hns (it + s2) (s1 - s2) ltac:(lia)).
    replace (it + s2 + (s1 - s2)) with (it + s1) by lia. exact Hm.
Qed.

Lemma ep_wr_body_tr : forall s it P, ep_wr_body_okb ns s = true ->
  (forall x, In x (tr it P s) -> is_sc x = true \/ exists sl, x = ActGenericWrite 0 sl /\ sl < 2 * ns) /\
  written (tr it P s) = map (fun p => fst p * ns + (it + snd p) mod ns) (ep_wr_slots s) /\
  Forall (fun p => fst p < 2 /\ snd p < ns) (ep_wr_slots s).
Proof.
  induction s as [|op| | | | | | |x IHx y IHy| | |]; intros it P H;
    try (cbn [ep_wr_body_okb] in H; pose proof (tr_sc _ it P H) as Hsc;
         split; [intros act Hact; left; rewrite forallb_forall in Hsc; exact (Hsc act Hact)|split; [cbn [ep_wr_slots map]; exact (written_sc _ Hsc)|cbn [ep_wr_slots]; constructor]]).
  - destruct op; try (cbn [ep_wr_body_okb] in H; pose proof (tr_sc (AsyncNvvm _) it P H) as Hsc;
                      split; [intros act Hact; left; rewrite forallb_forall in Hsc; exact (Hsc act Hact)|split; [cbn [ep_wr_slots map]; exact (written_sc _ Hsc)|cbn [ep_wr_slots]; constructor]]).
    cbn [ep_wr_body_okb] in H. apply andb_prop in H as [Hb Hs]. apply Nat.ltb_lt in Hb. apply Nat.ltb_lt in Hs.
    unfold tr, trs. cbn. rewrite app_nil_r.
    pose proof (Nat.mod_upper_bound (it + ssr_stage dst_slot) ns ltac:(lia)) as Hm.
    split.
    + intros act [<-|Ha]; [left; reflexivity|]. apply in_app_or in Ha as [Ha|[<-|[]]].
      * left. apply in_map_iff in Ha as (? & <- & _). reflexivity.
      * right. eexists. split; [reflexivity|]. destruct (Nat.eqb_spec (ssr_buf dst_slot) 2); [lia|].
        destruct (ssr_buf dst_slot) as [|[|]]; lia.
    + split.
      * clear Hm. destruct (Nat.eqb_spec (ssr_buf dst_slot) 2); [lia|].
        induction ws as [|u us IH]; [reflexivity|cbn; exact IH].
      * constructor; [split; assumption|constructor].
  - cbn [ep_wr_body_okb] in H. apply andb_prop in H as [Hx Hy].
    destruct (IHx it (P ++ [0]) Hx) as (Ax & Wx & Fx).
    destruct (IHy it (P ++ [1]) Hy) as (Ay & Wy & Fy).
    rewrite tr_seq. split.
    + intros a Ha. apply in_app_or in Ha as [Ha|Ha]; [exact (Ax a Ha)|exact (Ay a Ha)].
    + split; [cbn [ep_wr_slots]; rewrite written_app, map_app, Wx, Wy; reflexivity|apply Forall_app; split; assumption].
Qed.

Lemma ep_nodup_map : forall it l, Forall (fun p => fst p < 2 /\ snd p < ns) l -> ep_nodup_pairs l = true ->
  NoDup (map (fun p => fst p * ns + (it + snd p) mod ns) l).
Proof.
  intros it. induction l as [|[b st] r IH]; intros Hf Hnd; [constructor|].
  inversion Hf as [|? ? [Hb Hst] Hfr]; subst. cbn [ep_nodup_pairs] in Hnd.
  apply andb_prop in Hnd as [Hni Hndr]. cbn [map]. constructor; [|exact (IH Hfr Hndr)].
  intro Hin. apply in_map_iff in Hin as ([b2 s2] & Heq & Hin2).
  rewrite Forall_forall in Hfr. destruct (Hfr _ Hin2) as [Hb2 Hs2]. cbn [fst snd] in *.
  destruct (ep_slot_inj it b2 s2 b st Hb2 Hs2 Hb Hst Heq) as [-> ->].
  apply negb_true_iff in Hni.
  assert (E : existsb (fun p => Nat.eqb b (fst p) && Nat.eqb st (snd p)) r = true).
  { apply existsb_exists. exists (b, st). split; [exact Hin2|rewrite !Nat.eqb_refl; reflexivity]. }
  congruence.
Qed.

Fixpoint tr_ep_rd (s : async_mlir_stmt) : forall it P, ep_rd_okb ns s = true -> ep_rd_ok ns (tr it P s).
Proof.
  destruct s as [|op| | | |iv lo up st ia b| |c tb eb|x y| | |]; intros it P H;
    try (cbn [ep_rd_okb] in H; unfold ep_rd_ok; pose proof (tr_sc _ it P H) as Hsc;
         apply forallb_forall; intros act Hact; rewrite forallb_forall in Hsc; rewrite (Hsc act Hact); reflexivity).
  - destruct op; try (cbn [ep_rd_okb] in H; unfold ep_rd_ok; pose proof (tr_sc (AsyncNvvm _) it P H) as Hsc;
                      apply forallb_forall; intros act Hact; rewrite forallb_forall in Hsc; rewrite (Hsc act Hact); reflexivity).
    cbn [ep_rd_okb] in H. apply andb_prop in H as [Hb Hs]. apply Nat.ltb_lt in Hb. apply Nat.ltb_lt in Hs.
    unfold ep_rd_ok. change (tr it P (AsyncNvvm (NvvmSmemLoadAt tag dst src_slot line)))
      with [ActGenericRead 0 (acc_slot_index (rcfg ns) src_slot it); ActScalarRegWrite 0 dst].
    cbn [forallb is_sc orb andb acc_slot_index rcfg].
    destruct (Nat.eqb_spec (ssr_buf src_slot) 2); [lia|].
    rewrite !andb_true_r. apply Nat.ltb_lt.
    pose proof (Nat.mod_upper_bound (it + ssr_stage src_slot) ns ltac:(lia)) as Hm.
    destruct (ssr_buf src_slot) as [|[|]]; lia.
  - cbn [ep_rd_okb] in H. unfold tr, trs, ep_rd_ok. cbn [stmt_trace].
    apply forallb_concat_map. intros i _. exact (tr_ep_rd b i (P ++ [i]) H).
  - cbn [ep_rd_okb] in H. apply andb_prop in H as [Hb He].
    unfold tr, trs. cbn [stmt_trace]. destruct (bo P).
    + exact (tr_ep_rd tb it (P ++ [0]) Hb).
    + destruct eb as [e|]; [exact (tr_ep_rd e it (P ++ [1]) He)|reflexivity].
  - cbn [ep_rd_okb] in H. apply andb_prop in H as [Hx Hy].
    rewrite tr_seq. unfold ep_rd_ok. rewrite forallb_app, (tr_ep_rd x it (P ++ [0]) Hx), (tr_ep_rd y it (P ++ [1]) Hy). reflexivity.
  - cbn [ep_rd_okb] in H. unfold ep_rd_ok. pose proof (tr_sc (AsyncLocalIf cond s) it P H) as Hsc.
    apply forallb_forall; intros act Hact; rewrite forallb_forall in Hsc; rewrite (Hsc act Hact); reflexivity.
Qed.

Fixpoint tr_ep_ok (s : async_mlir_stmt) : forall it P, ep_okb ns s = true -> ep_ok ns (nt + 0) (tr it P s).
Proof.
  destruct s as [| | | | | | |c tb eo|p1 s2| | |]; intros it P H;
    try (apply EpSc; exact (tr_scl _ it P H)).
  - cbn [ep_okb] in H. apply andb_prop in H as [Ht He].
    unfold tr, trs. cbn [stmt_trace]. destruct (bo P).
    + exact (tr_ep_ok tb it (P ++ [0]) Ht).
    + destruct eo as [eb|]; [exact (tr_ep_ok eb it (P ++ [1]) He)|apply EpSc; reflexivity].
  - destruct s2 as [| | | | | | | |b1 r1| | |]; try (apply EpSc; exact (tr_scl _ it P H)).
    destruct b1 as [| | | |st1| | | | | | |]; try (apply EpSc; exact (tr_scl _ it P H)).
    destruct st1; try (apply EpSc; exact (tr_scl _ it P H)).
    destruct r1 as [| | | | | | | |wr r2| | |]; try (apply EpSc; exact (tr_scl _ it P H)).
    destruct r2 as [| | | | | | | |b2 rd| | |]; try (apply EpSc; exact (tr_scl _ it P H)).
    destruct b2 as [| | | |st2| | | | | | |]; try (apply EpSc; exact (tr_scl _ it P H)).
    destruct st2; try (apply EpSc; exact (tr_scl _ it P H)).
    cbn [ep_okb] in H. apply andb_prop in H as [H Hrd]. apply andb_prop in H as [Hp Hwr].
    unfold ep_wr_okb in Hwr. apply andb_prop in Hwr as [Hwrb Hnd].
    rewrite !tr_seq, <- !app_assoc.
    apply EpReuse.
    + exact (tr_ep_ok p1 it (P ++ [0]) Hp).
    + match goal with
      | |- ep_wr_ok _ (tr _ ?q _) =>
          destruct (ep_wr_body_tr wr it q Hwrb) as (Aw & Ww & Fw);
          split; [exact Aw|rewrite Ww; exact (ep_nodup_map it _ Fw Hnd)]
      end.
    + match goal with
      | |- ep_rd_ok _ (tr _ ?q _) => exact (tr_ep_rd rd it q Hrd)
      end.
Qed.

(** A checked ring tile, after register actions [pre], is a [tile_ok] tile of [ring_prog]. *)
Lemma rt_tile : 3 <= ns -> forall rt p pre, forallb is_sc pre = true -> rt_okb ns rt = true ->
  exists t, tile_ok ns t /\ pre ++ fst (sbt p 0 (rt_sblock ns rt)) = tile_acts ns t.
Proof.
  intros H3 rt p pre Hpre H. unfold rt_okb in H.
  apply andb_prop in H as [H Hep]. apply andb_prop in H as [H Hrp]. apply andb_prop in H as [H Hsegs].
  apply andb_prop in H as [H Hr0]. apply andb_prop in H as [Hlen Hpro].
  apply Nat.eqb_eq in Hlen.
  rewrite <- Hlen in Hpro.
  unfold rt_sblock. rewrite sbt_seq, sbt_at. cbn [fst snd]. rewrite sbt_seq, sbt_at. cbn [fst snd].
  unfold rt_head.
  destruct (head_trace (rt_pro rt) 0 0 (p ++ [0]) (AsyncSeq (swait (ns - 2)) (AsyncSeq sbar (rt_r0 rt))) Hpro)
    as (f & p' & Hf & Eh).
  rewrite Eh, head_z, tail_tr. rewrite Hlen in Hf |- *.
  destruct (segs_trace (rt_segs rt) ((p ++ [1]) ++ [0]) 0 Hsegs) as (wpre & g & rw & rn & Hg & Es). rewrite Es.
  set (np := snd (sbt ((p ++ [1]) ++ [0]) 0 (segs_sb ns (rt_segs rt)))) in *.
  rewrite Nat.sub_0_r.
  pose (t := {| tc_pro := fun st => if Nat.eqb st 0 then pre ++ f 0 else if Nat.ltb st (ns - 1) then f st else [ActCpAsyncCommit 0];
                tc_r0 := tr 0 (p' ++ [1; 1]) (rt_r0 rt); tc_np := np;
                tc_g := fun w => if Nat.ltb w np then g w else [ActCpAsyncCommit 0];
                tc_rw := fun w => if Nat.ltb w np then rw w else [];
                tc_rn := fun w => if Nat.ltb w np then rn w else [];
                tc_rp := tr np (p ++ [1; 1; 0]) (rt_rp rt);
                tc_ep := tr np (p ++ [1; 1; 1; 1; 0]) (rt_ep rt);
                tc_pre := fun w => if Nat.ltb w np then wpre w else false |}).
  exists t. split.
  - unfold tile_ok. split; [|split; [|split; [|split]]].
    + intros st Hst. change (tc_pro t st) with (if Nat.eqb st 0 then pre ++ f 0 else if Nat.ltb st (ns - 1) then f st else [ActCpAsyncCommit 0]).
      rewrite (proj2 (Nat.ltb_lt st (ns - 1)) Hst).
      destruct (Nat.eqb_spec st 0) as [->|H0]; [apply pro_pre; [exact Hpre|exact (Hf 0 ltac:(lia))]|exact (Hf st ltac:(lia))].
    + exact (tr_rd (rt_r0 rt) 0 0 (p' ++ [1; 1]) Hr0).
    + intros w. change (tc_g t w) with (if Nat.ltb w np then g w else [ActCpAsyncCommit 0]).
      change (tc_rw t w) with (if Nat.ltb w np then rw w else []).
      change (tc_rn t w) with (if Nat.ltb w np then rn w else []).
      destruct (Nat.ltb_spec w np); [exact (Hg w ltac:(lia))|]. split; [apply grp_commit|split; reflexivity].
    + pose proof (tr_rd (rt_rp rt) 0 np (p ++ [1; 1; 0]) Hrp) as R. rewrite Nat.add_0_r in R. exact R.
    + exact (tr_ep_ok (rt_ep rt) np _ Hep).
  - assert (Ep : flat_map (tc_pro t) (seq 0 (ns - 1)) = pre ++ flat_map f (seq 0 (ns - 1))).
    { replace (ns - 1) with (S (ns - 2)) by lia. cbn [seq flat_map].
      change (tc_pro t 0) with (pre ++ f 0). rewrite <- app_assoc. do 2 f_equal.
      apply flat_map_ext_in. intros i Hi. apply in_seq in Hi.
      change (tc_pro t i) with (if Nat.eqb i 0 then pre ++ f 0 else if Nat.ltb i (ns - 1) then f i else [ActCpAsyncCommit 0]).
      destruct (Nat.eqb_spec i 0); [lia|]. rewrite (proj2 (Nat.ltb_lt i (ns - 1))) by lia. reflexivity. }
    assert (Ew : flat_map (win_acts ns t) (seq 0 np) = flat_map (win_l wpre g rw rn) (seq 0 np)).
    { apply flat_map_ext_in. intros w Hw. apply in_seq in Hw. unfold win_acts, win_l.
      change (tc_g t w) with (if Nat.ltb w np then g w else [ActCpAsyncCommit 0]).
      change (tc_rw t w) with (if Nat.ltb w np then rw w else []).
      change (tc_rn t w) with (if Nat.ltb w np then rn w else []).
      change (tc_pre t w) with (if Nat.ltb w np then wpre w else false).
      rewrite (proj2 (Nat.ltb_lt w np)) by lia. reflexivity. }
    unfold tile_acts, pro_acts. change (tc_np t) with np. rewrite Ep, Ew. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma tb_tile : 3 <= ns -> forall tb p, sc_okb (tb_pre tb) = true -> rt_okb ns (tb_full tb) = true -> rt_okb ns (tb_edge tb) = true ->
  exists t, tile_ok ns t /\ fst (sbt p 0 (tb_sblock ns tb)) = tile_acts ns t.
Proof.
  intros H3 tb p Hp Hf He. unfold tb_sblock. rewrite sbt_seq, sbt_at. cbn [fst snd]. rewrite sbt_if.
  destruct (bo (p ++ [1])); apply rt_tile; first [exact H3|exact (tr_sc _ _ _ Hp)|assumption].
Qed.

Lemma concat_tiles : forall (F : nat -> list epoch_action) l, (forall i, exists t, tile_ok ns t /\ F i = tile_acts ns t) ->
  exists ts, Forall (tile_ok ns) ts /\ concat (map F l) = flat_map (tile_acts ns) ts.
Proof.
  intros F l H. induction l as [|i l IH]; [exists []; split; [constructor|reflexivity]|].
  destruct IH as (ts & Hts & E). destruct (H i) as (t & Ht & Ei). exists (t :: ts). split; [constructor; assumption|].
  cbn [concat map flat_map]. rewrite Ei, E. reflexivity.
Qed.

(** Review 030 Q1: a checked schedule kernel's action list, for every branch and trip-count oracle, is a
    [ring_prog] of [init_ok] initialisation and [tile_ok] tiles. *)
Theorem sk_trace_ring : 3 <= ns -> forall k, sk_okb ns k = true ->
  exists ini ts, init_ok ns ini /\ Forall (tile_ok ns) ts /\ sk_trace ns nt bo tc k = ring_prog ns ini ts.
Proof.
  intros H3 k H. unfold sk_okb in H.
  apply andb_prop in H as [H He]. apply andb_prop in H as [H Hf]. apply andb_prop in H as [Hi Hp].
  destruct (concat_tiles (fun i => fst (sbt [2; i] 0 (tb_sblock ns (sk_tile k)))) (seq 0 (tc [2]))) as (ts & Hts & E).
  { intros i. apply tb_tile; assumption. }
  exists (tr 0 [0] (sk_init k)), ts. split; [apply tr_init; exact Hi|]. split; [exact Hts|].
  unfold sk_trace, ring_prog. rewrite <- E. reflexivity.
Qed.

Theorem sk_one_role : 3 <= ns -> layout_okb 1 (fun _ => nt + 0) = true -> forall k, sk_okb ns k = true ->
  bridge_safe (ring_st0g (2 * ns) (nt + 0)) (solo (sk_trace ns nt bo tc k)) /\ thread_settled (sk_trace ns nt bo tc k).
Proof.
  intros H3 HT k H. destruct (sk_trace_ring H3 k H) as (ini & ts & Hi & Ht & E). rewrite E.
  apply ring_prog_one_role_g; [exact Hns|exact H3|exact HT|lia|exact Hi|exact Ht].
Qed.
End Shapes.

(** ** The printed schedule block (review 030 Q2 (1))

    [print_sb h ind lb b] prints block [b] starting at the window position named [lb] and returns the name of the
    position it ends at.  A segment [SbSeg iv ub args body] prints

      [iv_ub = arith.maxui ub, lb : index]
      [scf.for iv = lb to iv_ub step %c1 ...]

    so segment 0 of a tile (printed from [%c0]) has lower bound [%c0], segment [i + 1] has lower bound [ub'_i], the
    upper bound is [ub'_i = maxui(ub_i, lb_i)], the step is [%c1], and the statements after the segments are printed
    in the context of the final [ub'] (the peel position).  [print_segs], [print_rt] and [segs_end_pos] state this. *)
Section SbPrint.
Local Open Scope string_scope.
Variable h : async_print_hook.

Definition seg_ub (iv : string) : string := iv ++ "_ub".

Definition print_seg (ind lb iv ub : string) (args : list loop_arg) (body : async_mlir_stmt) : string :=
  ind ++ seg_ub iv ++ " = arith.maxui " ++ ub ++ ", " ++ lb ++ " : index" ++ nvvm_newline ++
  print_async_mlir_stmt_with h None ind (AsyncFor iv lb (seg_ub iv) "%c1" args body).

(** A multi-window segment whose unroll factor [k] is a multiple of [ns]: [(iv + d) mod ns = (lb + d) mod ns]
    at every iteration, so its slot pointers are defined once before the loop at [sctx = lb + 0] and reused
    statically inside the loop body without per-iteration stage-modulo arithmetic. *)
Definition print_seg_static (ind lb iv ub st : string) (args : list loop_arg) (body : async_mlir_stmt) : string :=
  let sctx := iv ++ "_s" in
  ind ++ seg_ub iv ++ " = arith.maxui " ++ ub ++ ", " ++ lb ++ " : index" ++ nvvm_newline ++
  ind ++ sctx ++ " = arith.addi " ++ lb ++ ", %c0 : index" ++ nvvm_newline ++
  aph_loop_pre h ind sctx body ++
  loop_head (aph_ty h) ind iv lb (seg_ub iv) st args ++
  print_async_mlir_stmt_with h (Some sctx) (ind ++ "  ") body ++
  (match args with
   | [] => ""
   | _ => ind ++ "  scf.yield " ++ nvvm_join ", " (acc_yields args) ++ " : " ++
            nvvm_join ", " (map (la_type (aph_ty h)) args) ++ nvvm_newline
   end) ++
  ind ++ "}" ++ nvvm_newline.

(** Print a statement at fixed ring position [pos], preserving [pos] across local [AsyncFor _ _ _ _ [] _]
    loops (e.g. rolled heavy epilogue loops reading already-defined SMEM slots). *)
Fixpoint print_at_stmt (pos ind : string) (s : async_mlir_stmt) : string :=
  match s with
  | AsyncSeq x y => print_at_stmt pos ind x ++ print_at_stmt pos ind y
  | AsyncBranchIf c t None =>
      ind ++ "scf.if " ++ c ++ " {" ++ nvvm_newline ++
      print_at_stmt pos (ind ++ "  ") t ++
      ind ++ "}" ++ nvvm_newline
  | AsyncBranchIf c t (Some e) =>
      ind ++ "scf.if " ++ c ++ " {" ++ nvvm_newline ++
      print_at_stmt pos (ind ++ "  ") t ++
      ind ++ "} else {" ++ nvvm_newline ++
      print_at_stmt pos (ind ++ "  ") e ++
      ind ++ "}" ++ nvvm_newline
  | AsyncLocalIf c b =>
      ind ++ "scf.if " ++ c ++ " {" ++ nvvm_newline ++
      print_at_stmt pos (ind ++ "  ") b ++
      ind ++ "}" ++ nvvm_newline
  | AsyncFor iv lo up st [] body =>
      ind ++ "scf.for " ++ iv ++ " = " ++ lo ++ " to " ++ up ++ " step " ++ st ++ " {" ++ nvvm_newline ++
      print_at_stmt pos (ind ++ "  ") body ++
      ind ++ "}" ++ nvvm_newline
  | _ => print_async_mlir_stmt_with h (Some pos) ind s
  end.

Definition print_at (ind pos : string) (s : async_mlir_stmt) : string :=
  aph_loop_pre h ind pos s ++ print_at_stmt pos ind s.

Fixpoint print_sb (ind lb : string) (b : sblock) : string * string :=
  match b with
  | SbAt s => (print_at ind lb s, lb)
  | SbSeg iv ub args body => (print_seg ind lb iv ub args body, seg_ub iv)
  | SbSegN _ iv ub st args body => (print_seg_static ind lb iv ub st args body, seg_ub iv)
  | SbSeq x y =>
      let r1 := print_sb ind lb x in
      let r2 := print_sb ind (snd r1) y in
      (fst r1 ++ fst r2, snd r2)
  | SbIf c x y =>
      (ind ++ "scf.if " ++ c ++ " {" ++ nvvm_newline ++ fst (print_sb (ind ++ "  ") lb x) ++
       ind ++ "} else {" ++ nvvm_newline ++ fst (print_sb (ind ++ "  ") lb y) ++ ind ++ "}" ++ nvvm_newline, lb)
  end.

Definition print_rs (ns : nat) (ind lb : string) (rs : ring_seg) : string :=
  match rs with
  | RSeg1 iv ub args rw g rn => print_seg ind lb iv ub args (win_stmt_p ns false (rw, g, rn))
  | RSegN _ iv ub st args wins => print_seg_static ind lb iv ub st args (seg_body_n_p ns false wins)
  | RSeg1Pre iv ub args rw g rn => print_seg ind lb iv ub args (win_stmt_p ns true (rw, g, rn))
  | RSegNPre _ iv ub st args wins => print_seg_static ind lb iv ub st args (seg_body_n_p ns true wins)
  end.

Fixpoint segs_text (ns : nat) (ind lb : string) (segs : list ring_seg) : string :=
  match segs with
  | [] => ""
  | rs :: rest => print_rs ns ind lb rs ++ segs_text ns ind (seg_ub (rs_iv rs)) rest
  end.

Fixpoint segs_end (lb : string) (segs : list ring_seg) : string :=
  match segs with [] => lb | rs :: rest => segs_end (seg_ub (rs_iv rs)) rest end.

(** The segments of a tile print one after the other, each from the previous one's [ub']. *)
Theorem print_segs : forall ns ind segs lb,
  print_sb ind lb (segs_sb ns segs) = (segs_text ns ind lb segs ++ print_at ind (segs_end lb segs) AsyncSkip, segs_end lb segs).
Proof.
  intros ns ind. induction segs as [|rs rest IH]; intros lb; [reflexivity|].
  destruct rs; cbn [segs_sb print_sb fst snd]; rewrite IH; cbn [fst snd segs_text print_rs segs_end rs_iv];
    rewrite nvvm_append_assoc; reflexivity.
Qed.

(** A ring tile prints its head at [%c0], its segments from [%c0], and its tail at the final [ub']. *)
Theorem print_rt : forall ns ind rt,
  fst (print_sb ind "%c0" (rt_sblock ns rt)) =
  print_at ind "%c0" (rt_head ns rt) ++
  ((segs_text ns ind "%c0" (rt_segs rt) ++ print_at ind (segs_end "%c0" (rt_segs rt)) AsyncSkip) ++
   print_at ind (segs_end "%c0" (rt_segs rt)) (rt_tail rt)).
Proof. intros. unfold rt_sblock. cbn [print_sb fst snd]. rewrite print_segs. reflexivity. Qed.
End SbPrint.

(** The printed bounds give [sb_trace]'s positions: if every [ub'_i] holds [max(ub_i, lb_i)] and the trip-count
    oracle reads the runtime value of [ub_i], the segments end at the value of the final [ub'] (the peel
    position), and segment [i] runs the windows [[lb_i, ub'_i)] ([sbt_seg]). *)
Section PrintBounds.
Variable ns nt : nat.
Variable bo : list nat -> bool.
Variable tc : list nat -> nat.
Variable env : string -> nat.

Fixpoint segs_env_ok (lb : string) (segs : list ring_seg) : Prop :=
  match segs with
  | [] => True
  | RSeg1 iv ub _ _ _ _ :: rest | RSeg1Pre iv ub _ _ _ _ :: rest =>
      env (seg_ub iv) = Nat.max (env ub) (env lb) /\ segs_env_ok (seg_ub iv) rest
  | RSegN k iv ub _ _ _ :: rest | RSegNPre k iv ub _ _ _ :: rest =>
      env (seg_ub iv) = env lb + k * ((Nat.max (env ub) (env lb) - env lb) / k) /\ segs_env_ok (seg_ub iv) rest
  end.

Fixpoint segs_tc_ok (p : list nat) (segs : list ring_seg) : Prop :=
  match segs with
  | [] => True
  | rs :: rest => tc (p ++ [0]) = env (rs_ub rs) /\ segs_tc_ok (p ++ [1]) rest
  end.

Theorem segs_end_pos : forall segs p lb pos, env lb = pos -> segs_env_ok lb segs -> segs_tc_ok p segs ->
  snd (sbt ns nt bo tc p pos (segs_sb ns segs)) = env (segs_end lb segs).
Proof.
  induction segs as [|rs rest IH]; intros p lb pos Hlb He Ht; [symmetry; exact Hlb|].
  destruct rs as [iv ub args rw g rn | k iv ub st args wins | iv ub args rw g rn | k iv ub st args wins];
    destruct He as [He1 He]; destruct Ht as [Ht1 Ht];
    cbn [segs_sb segs_end rs_iv rs_ub] in *;
    [| | |];
    first [
      change (snd (sbt ns nt bo tc (p ++ [1]) (Nat.max (tc (p ++ [0])) pos) (segs_sb ns rest)) = env (segs_end (seg_ub iv) rest));
      apply IH; [rewrite He1, Ht1, Hlb; reflexivity | exact He | exact Ht]
    | change (snd (sbt ns nt bo tc (p ++ [1]) (pos + k * ((Nat.max (tc (p ++ [0])) pos - pos) / k)) (segs_sb ns rest)) =
              env (segs_end (seg_ub iv) rest));
      apply IH; [rewrite He1, Ht1, Hlb; reflexivity | exact He | exact Ht] ].
Qed.
End PrintBounds.
