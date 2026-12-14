(** * The [Tf32MmaGemm] composite term (KCert #1697)

    [tc_kernel cfg] builds the guard-free single-pass TF32 GEMM kernel of emit/Tf32MmaGemmPrinter.v
    ([tm_native_body_free]) as a [vkernel] (AsyncVxKernel.v) for the configurations the composite covers: a
    row-major A (optionally batched A rows [tc_ab], [tc_sab] words per batch) or an unbatched transposed A ([tc_at],
    staged [k][m] in K rows of [BM+8] words and loaded by 32-bit shared loads), a row-major (NN) or transposed (TN,
    [tc_bt], pitch [tc_q]) B (optionally batched B slices), batches tiled per batch ([tc_shift]) or not, [128 x 128]
    tiles of four [64 x 64] warps or [128 x 64] tiles of four [64 x 32] warps ([tc_wn]; 128 threads), [64 x 64] tiles of
    two [64 x 32] warps side by side (64 threads, small-64x64w2; [tc_bm], [tc_nt]), the thread identities and copy
    roles computed once or at the top of each path's tile loop (tile-setup, [tc_local]), K windows of 16
    or 32 positions ([tc_bk]), four ring stages, and no mask or a triangular one.  Each layout prints the legacy
    kernel's schedule for it: the same stage layout (rows of [BK] words with the legacy chunk swizzle, or [k][n] rows
    of [BN+8] words), the same copy roles, fragment loads and instruction order.

    The term is the legacy kernel's text with these differences (review 034 Q3):
    - every shared address is a clamped line of a typed op ([NvvmCpAsyncSharedGlobalN], [NvvmLdMatrixAt],
      [NvvmSmemLoadAt]) at a slot of the ring ([%kc_rb<b> + ((pos + stage) mod 4) * %kc_sb<b>] from the
      1024-aligned base), so the legacy stage arithmetic is gone;
    - each copy line reads through its own [NvvmGlobalPtr]; the 32-bit path copies split lines (review 034);
    - the tile counts and the window counts ([kt], [kf], [any], [peel_end]) are computed once, before the tile
      loops;
    - the initialisation stores one zero word into each slot of stage [ns - 1] (review 030, #1706 Wave 1: no barrier
      of its own), and a prologue window past [kt], which the legacy kernel skips, stores one zero word into each of
      its two slots and commits an empty group;
    - the unused magnitude folds of the guard-free kernel are not printed, so the window loops carry the
      accumulators and the prefetched fragments only;
    - an edge output pair stores as three flat per-thread branches ([pair], [!pair & ok0], [!pair & ok1]).

    The monad and primitives are AsyncGenMonad.v, the configuration and its layout parameters Tf32MmaLayout.v.
    Everything here is the term; its checks are [tc_gate] ([vk_gate] with the extension's checks) and the
    one-role theorem is [vk_gate_one_role]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref LaunchContext EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncGenMonad Tf32MmaLayout Tf32MmaEpilogueGen.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** The ring depth: four stages, or three for the 256-column tile (legacy [tm_tile_stages]). *)
Definition tc_ns (c : tcc) : nat := if Nat.eqb (tc_bn c) 256 then 3 else 4.
Lemma tc_ns_ge3 : forall c, 3 <= tc_ns c.
Proof. intros c; unfold tc_ns; destruct (Nat.eqb (tc_bn c) 256); auto. Qed.

(** A [f32] constant of raw word [w]. *)
Definition kf32 (w : Z) : M nat := op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral w f32t))].

(** ** The values computed once per CTA *)
Record tinit : Type := mk_tinit {
  i_c0 : nat; i_tid : nat; i_bid : nat; i_t : nat; i_g : nat; i_wm : nat; i_wn : nat;
  i_aob : list nat; i_bob : list nat;      (* the fragment line offsets (bytes, i64): per K step for A and a
                                              transposed B; the one offset of a row-major B *)
  i_cvec : nat; i_vx : nat; i_true : nat;
  i_cpar0 : nat; i_cpao : nat; i_cpak : nat; i_cpbcn : nat; i_cpbo : nat; i_cpbkr : list nat;
  i_cpt : list nat;                        (* the A copy roles of a [k][m] stage: K row, row offset, slot offset *)
  i_fz : nat; i_whalf : nat; i_wzero : nat; i_cp16 : nat; i_cp4 : nat; i_cgrid : nat;
  i_trows : nat; i_tiles : nat;
  i_kt : nat; i_kf : nat; i_ktm : nat; i_any : nat; i_peel : nat; i_c4 : nat; i_peel4 : nat; i_pl : list nat;
  i_gk : list nat; i_gra : nat }.          (* the guard's constants ([gk_*]; none when unguarded) and lean-guard role *)

(** The constants of the guarded kernel: [wmag], [wsubr], [ginf] ([+inf]), [glim] ([0x5B7FF000] as [f32]),
    [winf], [wnan], [wkeep] (legacy [tm_constants]). *)
Definition gk_wmag (iv : tinit) : nat := nth 0 (i_gk iv) 0.
Definition gk_wsubr (iv : tinit) : nat := nth 1 (i_gk iv) 0.
Definition gk_ginf (iv : tinit) : nat := nth 2 (i_gk iv) 0.
Definition gk_glim (iv : tinit) : nat := nth 3 (i_gk iv) 0.
Definition gk_winf (iv : tinit) : nat := nth 4 (i_gk iv) 0.
Definition gk_wnan (iv : tinit) : nat := nth 5 (i_gk iv) 0.
Definition gk_wkeep (iv : tinit) : nat := nth 6 (i_gk iv) 0.

Definition align_vec (c : tcc) (p : nat) (bytes : nat) (static : bool) (c0 : nat) : M nat :=
  r <- imm "arith.andi" p (bytes - 1) ;;
  if static then cmp Eq idx r c0 else cmp Ne idx c0 c0.

(** The per-lane [ldmatrix] offset of K step [ks] of a [row][k] stage whose lane row is [rw = row * BK]: chunk
    [ch + 2 ks] swizzled by [swz], in bytes. *)
Definition ldm_off (rw ch swz ks : nat) : M nat :=
  h <- imm "arith.addi" ch (2 * ks) ;; x <- ib "arith.xori" h swz ;;
  w <- imm "arith.muli" x 4 ;; o <- ib "arith.addi" rw w ;;
  b <- imm "arith.muli" o 4 ;; icast b i64t.

(** The lane identities of thread [tid]: [t], [g], the warp's first row and column, the fragment offsets, and the
    lean-guard role predicate ([wr = wq] when [BM = 128] and [WQ >= 2] on a guarded kernel). *)
Definition gen_lanes (c : tcc) (tid : nat) : M (nat * nat * nat * nat * list nat * list nat * nat) :=
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
  wq <- imm "arith.divui" warp (tc_wq c) ;; wr <- imm "arith.remui" warp (tc_wq c) ;;
  gra <- (if tc_guard c && Nat.eqb (tc_bm c) 128 && Nat.leb 2 (tc_wq c) then cmp Eq idx wr wq else ret 0) ;;
  wm <- imm "arith.muli" wq 64 ;; wn <- imm "arith.muli" wr (tc_wn c) ;;
  lj <- imm "arith.divui" lane 8 ;; lr <- imm "arith.remui" lane 8 ;;
  lj1 <- imm "arith.remui" lj 2 ;; lj2 <- imm "arith.divui" lj 2 ;;
  (* the chunk swizzle: [(row / 2) mod 4] for rows of 64 bytes, [row mod 8] for rows of 128 bytes *)
  swz <- (if Nat.eqb (tc_bk c) 16 then imm "arith.divui" lr 2 else ret lr) ;;
  ar8 <- imm "arith.muli" lj1 8 ;; ar0 <- ib "arith.addi" ar8 lr ;;
  arow <- ib "arith.addi" wm ar0 ;; arw <- imm "arith.muli" arow (tc_bk c) ;;
  aob <- (if tc_at c then
            (* transposed A, [k][m]: the lane's first word is K row t, row wm + g *)
            atr <- imm "arith.muli" t (tc_amp c) ;; awg <- ib "arith.addi" wm g ;; aoffu <- ib "arith.addi" atr awg ;;
            ab <- imm "arith.muli" aoffu 4 ;; aoff <- icast ab i64t ;; ret [aoff]
          else mmap (ldm_off arw lj2 swz) (seq 0 (tc_ksn c))) ;;
  bob <- (if tc_bt c then
            (* transposed B: row wn + 8 lj2 + lr, chunk 2 ks + lj1 *)
            br8 <- imm "arith.muli" lj2 8 ;; br0 <- ib "arith.addi" br8 lr ;;
            brow <- ib "arith.addi" wn br0 ;; brw <- imm "arith.muli" brow (tc_bk c) ;;
            mmap (ldm_off brw lj1 swz) (seq 0 (tc_ksn c))
          else
            btr <- imm "arith.muli" t (tc_bnp c) ;; bwg <- ib "arith.addi" wn g ;; boffu <- ib "arith.addi" btr bwg ;;
            bb <- imm "arith.muli" boffu 4 ;; bob <- icast bb i64t ;; ret [bob]) ;;
  ret (t, g, wm, wn, aob, bob, gra).

(** The copy roles of thread [tid]: the first stage row and its slot offset, the chunk's first K position, and
    the B copy roles of a [k][n] stage. *)
Definition gen_roles (c : tcc) (tid c0 : nat) : M (nat * nat * nat * nat * nat * list nat * list nat) :=
  cpar0 <- imm "arith.divui" tid (tc_cpr c) ;; cpac0 <- imm "arith.remui" tid (tc_cpr c) ;;
  cpasw <- (if Nat.eqb (tc_bk c) 16 then cpasw2 <- imm "arith.divui" cpar0 2 ;; imm "arith.remui" cpasw2 4
            else imm "arith.remui" cpar0 8) ;;
  cpacs <- ib "arith.xori" cpac0 cpasw ;; cpadr <- imm "arith.muli" cpar0 (tc_bk c) ;; cpadc <- imm "arith.muli" cpacs 4 ;;
  cpadw <- ib "arith.addi" cpadr cpadc ;; cpab <- imm "arith.muli" cpadw 4 ;; cpao <- icast cpab i64t ;;
  cpak <- imm "arith.muli" cpac0 4 ;;
  cpb <- (if tc_bt c then ret (c0, cpao, [])   (* a transposed B is copied with A's roles *)
          else
            cpbkr0 <- imm "arith.divui" tid (tc_bq c) ;; cpbc <- imm "arith.remui" tid (tc_bq c) ;;
            cpbdr <- imm "arith.muli" cpbkr0 (tc_bnp c) ;; cpbcn <- imm "arith.muli" cpbc 4 ;;
            cpbdw <- ib "arith.addi" cpbdr cpbcn ;; cpbb <- imm "arith.muli" cpbdw 4 ;; cpbo <- icast cpbb i64t ;;
            ret (cpbcn, cpbo, [cpbkr0])) ;;
  let '(cpbcn, cpbo, cpbkr) := cpb in
  (* a [k][m] A stage: chunk [tid + NT i] is K row [tid / (BM/4) + AKR i], rows [4 (tid mod (BM/4)) ..+3] *)
  cpt <- (if tc_at c then
            cptkr0 <- imm "arith.divui" tid (tc_bm c / 4) ;; cptc <- imm "arith.remui" tid (tc_bm c / 4) ;;
            cptdr <- imm "arith.muli" cptkr0 (tc_amp c) ;; cptcm <- imm "arith.muli" cptc 4 ;;
            cptdw <- ib "arith.addi" cptdr cptcm ;; cptb <- imm "arith.muli" cptdw 4 ;; cpto <- icast cptb i64t ;;
            ret [cptkr0; cptcm; cpto]
          else ret []) ;;
  ret (cpar0, cpao, cpak, cpbcn, cpbo, cpbkr, cpt).

(** [iv] with the identities and roles of thread [tid]. *)
Definition tinit_with (iv : tinit) (tid : nat) (ln : nat * nat * nat * nat * list nat * list nat * nat)
    (rl : nat * nat * nat * nat * nat * list nat * list nat) : tinit :=
  let '(t, g, wm, wn, aob, bob, gra) := ln in
  let '(cpar0, cpao, cpak, cpbcn, cpbo, cpbkr, cpt) := rl in
  mk_tinit (i_c0 iv) tid (i_bid iv) t g wm wn aob bob (i_cvec iv) (i_vx iv) (i_true iv) cpar0 cpao cpak cpbcn cpbo cpbkr cpt
    (i_fz iv) (i_whalf iv) (i_wzero iv) (i_cp16 iv) (i_cp4 iv) (i_cgrid iv) (i_trows iv) (i_tiles iv)
    (i_kt iv) (i_kf iv) (i_ktm iv) (i_any iv) (i_peel iv) (i_c4 iv) (i_peel4 iv) (i_pl iv) (i_gk iv) gra.

(** The tile-setup schedule ([tc_local], legacy [tm_tile_local]) computes the thread's identities and roles at the
    top of each path's tile loop; every other kernel computes them once, before the paths. *)
Definition gen_ids (c : tcc) (c0 : nat) : M (nat * (nat * nat * nat * nat * list nat * list nat * nat) * (nat * nat * nat * nat * nat * list nat * list nat)) :=
  tid <- gpuid "gpu.thread_id" ;; ln <- gen_lanes c tid ;; rl <- gen_roles c tid c0 ;; ret (tid, ln, rl).

(** Whether to unroll the vectorized steady loop by [tc_ns] with static stage pointers.
    Unrolling eliminates dynamic stage-modulo arithmetic (including [remui 3] on 3-stage
    wide-128x256 tiles) and hoisted slot pointers, while avoiding code bloat on small-K tiles
    ([tc_p < 16 * tc_bk]) and high-pressure TN 4-stage multi-wave grids. *)
Definition tc_use_seg4 (c : tcc) : bool :=
  negb (tc_pred c) &&
  negb (tc_guard c) &&
  ((Nat.eqb (tc_ns c) 4 &&
    (negb (tc_bt c) || (Nat.eqb (tc_bk c) 32 && Nat.leb (tc_grid c) 108))) ||
   (Nat.eqb (tc_ns c) 3 && Nat.eqb (tc_nt c) 256)) &&
  (tc_at c || Nat.leb (16 * tc_bk c) (tc_p c)).

Definition gen_init (c : tcc) : M tinit :=
  c0 <- kidx 0 ;;
  ids <- (if tc_local c then bid <- gpuid "gpu.block_id" ;; ret (bid, None)
          else tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;; ln <- gen_lanes c tid ;;
               ret (bid, Some (tid, ln))) ;;
  let '(bid, tl) := ids in
  avec <- align_vec c (tc_pa c) 16 (tc_astatic c) c0 ;;
  bvec <- align_vec c (tc_pb c) 16 (tc_bstatic c) c0 ;;
  cvec <- align_vec c (tc_pc c) 8 (tc_cstatic c) c0 ;;
  vx <- bin "arith.andi" i1t avec bvec ;;
  tru <- cmp Eq idx c0 c0 ;;
  rls <- (match tl with
          | Some (tid, ln) => rl <- gen_roles c tid c0 ;; ret (tid, ln, rl)
          | None => ret (c0, (c0, c0, c0, c0, [], [], c0), (c0, c0, c0, c0, c0, [], []))
          end) ;;
  let '(tid, ln, rl) := rls in
  fz <- kf32z ;; whalf <- kconst i32t 4096 ;; wzero <- kconst i32t 0 ;;
  cp16 <- kconst i32t 16 ;; cp4 <- kconst i32t 4 ;; cgrid <- kidx (tc_grid c) ;;
  trows <- (if tc_shift c then
              (* scheduled tile rows: ceil(rows / RB) batches of TPB tile rows *)
              rows1 <- imm "arith.addi" (tc_rows c) (tc_rb c - 1) ;; rbat <- imm "arith.divui" rows1 (tc_rb c) ;;
              imm "arith.muli" rbat (tc_tpb c)
            else rows1 <- imm "arith.addi" (tc_rows c) (tc_bm c - 1) ;; imm "arith.divui" rows1 (tc_bm c)) ;;
  tiles <- imm "arith.muli" trows (tc_tn c) ;;
  kp <- imm "arith.addi" (tc_count c) (tc_bk c - 1) ;; kt <- imm "arith.divui" kp (tc_bk c) ;;
  kf <- imm "arith.divui" (tc_count c) (tc_bk c) ;;
  kt1 <- imm "arith.maxui" kt 1 ;; ktm <- imm "arith.subi" kt1 1 ;; any <- cmp UGt idx kt c0 ;;
  kff <- imm "arith.maxui" kf (tc_ns c - 1) ;; peel <- imm "arith.subi" kff (tc_ns c - 1) ;;
  p4 <- (if tc_use_seg4 c then c4 <- kidx (tc_ns c) ;; pq <- ib "arith.divui" peel c4 ;; peel4 <- ib "arith.muli" pq c4 ;; ret (c4, peel4)
         else ret (c0, c0)) ;;
  let '(c4, peel4) := p4 in
  pl <- mmap (fun st => cmpimm UGt kt st) (seq 0 (tc_ns c - 1)) ;;
  gk <- (if tc_guard c then
           wmag <- kconst i32t 2147483647 ;; wsubr <- kconst i32t 8380416 ;; ginf <- kf32 2139095040 ;;
           glim <- kf32 1535111168 ;; winf <- kconst i32t 2139095040 ;; wnan <- kconst i32t 2143289344 ;;
           wkeep <- kconst i32t (-8192) ;; ret [wmag; wsubr; ginf; glim; winf; wnan; wkeep]
         else ret []) ;;
  (* one store into each slot of stage [ns - 1], the two slots no prologue window fills; no barrier: the first
     prologue barrier orders the stores before any copy into or read of those slots ([init_ok]) *)
  mfor 2 (fun b => emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref b (tc_ns c - 1)) 4)) ;;;
  let iv0 := mk_tinit c0 c0 bid c0 c0 c0 c0 [] [] cvec vx tru c0 c0 c0 c0 c0 [] []
         fz whalf wzero cp16 cp4 cgrid trows tiles kt kf ktm any peel c4 peel4 pl gk c0 in
  ret (tinit_with iv0 tid ln rl).

(** ** The values of one tile *)
Record ttile : Type := mk_ttile { t_row0 : nat; t_rowb : nat; t_rend : nat; t_col0 : nat; t_colb : nat;
  t_cpagb : list nat; t_cpbgb : list nat; t_zero : option nat }.   (* the copy bases of A and B (one each) *)

(** The first B word of batch [bq]'s slice: [(bq / tc_bgroup) SBB] (a slice serves [tc_bgroup] batches). *)
Definition bslice (c : tcc) (bq : nat) : M nat :=
  if Nat.leb (tc_bgroup c) 1 then imm "arith.muli" bq (tc_sbb c)
  else bqg <- imm "arith.divui" bq (tc_bgroup c) ;; imm "arith.muli" bqg (tc_sbb c).

Definition gen_tile_pre (c : tcc) (iv : tinit) (tile : nat) : M ttile :=
  let gt := tc_group c * tc_tn c in
  gq <- imm "arith.divui" tile gt ;; gin <- imm "arith.remui" tile gt ;;
  gfirst <- imm "arith.muli" gq (tc_group c) ;; grem <- ib "arith.subi" (i_trows iv) gfirst ;;
  gsize <- imm "arith.minui" grem (tc_group c) ;; gtr0 <- ib "arith.remui" gin gsize ;;
  tr <- ib "arith.addi" gfirst gtr0 ;; tcn <- ib "arith.divui" gin gsize ;;
  rr <- (if tc_pred c then
           if tc_shift c then
             tbq <- imm "arith.divui" tr (tc_tpb c) ;; tbl <- imm "arith.remui" tr (tc_tpb c) ;;
             tbo <- imm "arith.muli" tbq (tc_rb c) ;; tlo <- imm "arith.muli" tbl (tc_bm c) ;;
             row0 <- ib "arith.addi" tbo tlo ;;
             bend <- imm "arith.addi" tbo (tc_rb c) ;;
             rend <- ib "arith.minui" bend (tc_rows c) ;;
             ret (row0, row0, rend)
           else row0 <- imm "arith.muli" tr (tc_bm c) ;; ret (row0, row0, tc_rows c)
         else if tc_shift c then
           (* local tile row [tr mod TPB] of batch [tr / TPB], its origin shifted inside the batch *)
           tbq <- imm "arith.divui" tr (tc_tpb c) ;; tbl <- imm "arith.remui" tr (tc_tpb c) ;;
           tbo <- imm "arith.muli" tbq (tc_rb c) ;; tlo <- imm "arith.muli" tbl (tc_bm c) ;;
           row0 <- ib "arith.addi" tbo tlo ;;
           tls <- imm "arith.minui" tlo (tc_rb c - tc_bm c) ;; tbs <- ib "arith.addi" tbo tls ;;
           rowb <- imm "arith.minui" tbs (tc_cap c - tc_bm c) ;; ret (row0, rowb, tc_rows c)
         else row0 <- imm "arith.muli" tr (tc_bm c) ;; rowb <- imm "arith.minui" row0 (tc_cap c - tc_bm c) ;; ret (row0, rowb, tc_rows c)) ;;
  let '(row0, rowb, rend) := rr in
  col0 <- imm "arith.muli" tcn (tc_bn c) ;;
  colb <- (if tc_pred c then ret col0 else imm "arith.minui" col0 (tc_n c - tc_bn c)) ;;
  (* a batched tile lies inside the batch [bq] of its staged origin: its A rows start [bq SAB] words on (a
     batched A), its B words [bq SBB] words on *)
  bat <- (if negb (Nat.eqb (tc_rb c) 0) && (tc_ab c || tc_bt c) then
            bq <- imm "arith.divui" rowb (tc_rb c) ;; bqr <- imm "arith.muli" bq (tc_rb c) ;;
            bqb <- bslice c bq ;;
            bqa <- (if tc_ab c then imm "arith.muli" bq (tc_sab c) else ret 0) ;; ret (Some (bqr, bqb, bqa))
          else ret None) ;;
  cpagb0 <- (if tc_at c then
             (* a transposed A: the thread's chunk starts at row rowb + 4 (tid mod (BM/4)) of K row 0, of the
                batch's A ([bqa] words on, at the row [rowb - bqr] of the batch) when A is batched *)
             match bat with
             | Some (bqr, _, bqa) =>
                 if tc_ab c then cptrl <- ib "arith.subi" rowb bqr ;; cptrb <- ib "arith.addi" bqa cptrl ;;
                   ib "arith.addi" cptrb (nth 1 (i_cpt iv) 0)
                 else ib "arith.addi" rowb (nth 1 (i_cpt iv) 0)
             | None => ib "arith.addi" rowb (nth 1 (i_cpt iv) 0)
             end else
             cparow <- ib "arith.addi" rowb (i_cpar0 iv) ;;
             match bat with
             | Some (bqr, _, bqa) =>
                 if tc_ab c then cpalr <- ib "arith.subi" cparow bqr ;; cpagr <- imm "arith.muli" cpalr (tc_p c) ;;
                   ib "arith.addi" bqa cpagr
                 else imm "arith.muli" cparow (tc_p c)
             | None => imm "arith.muli" cparow (tc_p c)
             end) ;;
  cpbgb <- (if tc_bt c then
              cpbrow <- ib "arith.addi" colb (i_cpar0 iv) ;;
              cpbgb0 <- (match bat with
                         | Some (_, bqb, _) => cpbgr <- imm "arith.muli" cpbrow (tc_q c) ;; ib "arith.addi" bqb cpbgr
                         | None => imm "arith.muli" cpbrow (tc_q c)
                         end) ;;
              ret [cpbgb0]
            else
              cpbgc <- ib "arith.addi" colb (i_cpbcn iv) ;;
              b <- (match bat with
                    | Some (_, bqb, _) => ib "arith.addi" bqb cpbgc
                    | None => if Nat.eqb (tc_rb c) 0 then ret cpbgc else
                        bq <- imm "arith.divui" rowb (tc_rb c) ;; bqb <- bslice c bq ;; ib "arith.addi" bqb cpbgc
                    end) ;; ret [b]) ;;
  zt <- (match tc_mask c with
         | 1 => zl <- imm "arith.addi" col0 (tc_bn c) ;; z <- cmp ULe idx zl row0 ;; ret (Some z)
         | 2 => zl <- imm "arith.addi" row0 (tc_bm c) ;; z <- cmp ULe idx zl col0 ;; ret (Some z)
         | _ => ret None
         end) ;;
  ret (mk_ttile row0 rowb rend col0 colb [cpagb0] cpbgb zt).

(** Whether to use element-typed [f32] GEP for global copy pointers instead of byte-scaled [i8] GEP.
    Element GEP lets LLVM hoist loop-invariant base+offset expressions on 128/256-thread tiles,
    while 64-thread ([small-64x64w2]) tiles schedule better with byte-scaled [i8] GEP. *)
Definition tc_use_elem_gep (c : tcc) : bool :=
  negb (Nat.eqb (tc_nt c) 64).

(** ** Copies of one window *)
Definition gptr (c : tcc) (mref : nat) (mty : normalized_type) (mtext : string) (elem : nat) : M nat :=
  off <- (if tc_use_elem_gep c then ret elem else imm "arith.muli" elem 4) ;;
  e64 <- icast off i64t ;; d <- fresh ;;
  emit (AsyncNvvm (NvvmGlobalPtr d mref mty mtext e64)) ;;; ret d.

(** [b + v], or [b] when [v = 0]: the copy lines of a window address from one base per operand plus constants,
    as the legacy kernel's lean copies do ([tm_issue_lean]), so the backend folds the constants into the
    instructions and keeps one base live. *)
Definition coff (b v : nat) : M nat := if Nat.eqb v 0 then ret b else imm "arith.addi" b v.

(** The words of one 16-byte chunk at global element [gsrc] on the 32-bit path: when [full], every K position in
    the window is below [kact], so every word copies four bytes unconditionally from [gsrc + u] (matching the
    vectorized path's full copies). Otherwise word [u] is valid when [kin u < kact], and copies four bytes or none;
    in the window loops ([lean]) each word addresses [gsrc + u] directly (without the source select that caused
    spills in #1706 Wave 1), while the prologue groups keep the source selects. *)
Definition chunk_words_pred (c : tcc) (iv : tinit) (mref : nat) (mty : normalized_type) (mtext : string)
    (full lean : bool) (gsrc : nat) (kin : nat -> M nat) (pred : nat -> M (option nat)) : M (list (string * option string)) :=
  mmap (fun u =>
    wg <- coff gsrc u ;;
    po <- pred u ;;
    match po with
    | None =>
        if full then
          p <- gptr c mref mty mtext wg ;; ret (vreg p, Some (vreg (i_cp4 iv)))
        else
          k <- kin u ;; inb <- cmp ULt idx k (tc_count c) ;;
          sx <- (if lean then ret wg else sel idx inb wg (i_c0 iv)) ;;
          sz <- sel i32t inb (i_cp4 iv) (i_wzero iv) ;;
          p <- gptr c mref mty mtext sx ;; ret (vreg p, Some (vreg sz))
    | Some lok =>
        inb <- (if full then ret lok
                else k <- kin u ;; kinb <- cmp ULt idx k (tc_count c) ;; bin "arith.andi" i1t lok kinb) ;;
        sx <- sel idx inb wg (i_c0 iv) ;;
        sz <- sel i32t inb (i_cp4 iv) (i_wzero iv) ;;
        p <- gptr c mref mty mtext sx ;; ret (vreg p, Some (vreg sz))
    end) [0; 1; 2; 3].

Definition cpline (off : nat) (base span : nat) (src : string) (pred : option string)
    (ws : list (string * option string)) : cp_line :=
  mk_cp_line (vreg off) base span src 16 pred ws.

(** The A and B copy ops of window [win] into stage [st], with the zero-fill sizes of a partial window unless
    [full]; [vec]: 128-bit copies, else split lines of four 32-bit copies. *)
(** A chunk whose four words run along K from position [ka] (the rows of a [row][k] stage): line [i] of
    [span] bytes at offset [off], from global element [gi]. *)
Definition along_line (c : tcc) (iv : tinit) (mref : nat) (mty : normalized_type) (mtext : string) (vec full lean : bool)
    (off base span : nat) (ka gi : nat) (line_ok : option nat) : M cp_line :=
  if vec then
    match line_ok with
    | None =>
      (if full then
        p <- gptr c mref mty mtext gi ;;
        ret (cpline off base span (vreg p) (Some (vreg (i_cp16 iv))) [])
       else
        inb <- cmp ULt idx ka (tc_count c) ;; rem0 <- ib "arith.subi" (tc_count c) ka ;;
        rem1 <- imm "arith.minui" rem0 4 ;; rem <- sel idx inb rem1 (i_c0 iv) ;;
        by4 <- imm "arith.muli" rem 4 ;; sz <- icast by4 i32t ;; sx <- sel idx inb gi (i_c0 iv) ;;
        p <- gptr c mref mty mtext sx ;;
        ret (cpline off base span (vreg p) (Some (vreg sz)) []))
    | Some lok =>
      (if full then
        sz <- sel i32t lok (i_cp16 iv) (i_wzero iv) ;; sx <- sel idx lok gi (i_c0 iv) ;;
        p <- gptr c mref mty mtext sx ;;
        ret (cpline off base span (vreg p) (Some (vreg sz)) [])
       else
        kinb <- cmp ULt idx ka (tc_count c) ;; inb <- bin "arith.andi" i1t lok kinb ;;
        rem0 <- ib "arith.subi" (tc_count c) ka ;;
        rem1 <- imm "arith.minui" rem0 4 ;; rem <- sel idx inb rem1 (i_c0 iv) ;;
        by4 <- imm "arith.muli" rem 4 ;; sz <- icast by4 i32t ;; sx <- sel idx inb gi (i_c0 iv) ;;
        p <- gptr c mref mty mtext sx ;;
        ret (cpline off base span (vreg p) (Some (vreg sz)) []))
    end
  else
    ws <- chunk_words_pred c iv mref mty mtext full lean gi (fun u => coff ka u) (fun _ => ret line_ok) ;;
    ret (cpline off base span ""%string None ws).

(** The lines of a [k][x] stage of rows of [pitch] words read from rows of [gpitch] global words: the thread's
    first K row [k0 + kr0] from global element [base + (k0 + kr0) gpitch], its [cnt] copies [kr] K rows apart, at
    slot offset [off]; each chunk's four words share their K row. *)
Definition across_lines (c : tcc) (iv : tinit) (mref : nat) (mty : normalized_type) (mtext : string) (vec full lean : bool)
    (off k0 kr0 base gpitch kr pitch cnt : nat) (col_base : option (nat * nat)) : M (list cp_line) :=
  let bl := 4 * kr * pitch in
  kb <- ib "arith.addi" k0 kr0 ;; kn <- imm "arith.muli" kb gpitch ;;
  gb <- ib "arith.addi" base kn ;;
  mmap (fun i =>
    gi <- coff gb (kr * i * gpitch) ;;
    ki <- (if full then ret kb else coff kb (kr * i)) ;;
    if vec then
      match col_base with
      | None =>
        (if full then
          p <- gptr c mref mty mtext gi ;;
          ret (cpline off (i * bl) bl (vreg p) (Some (vreg (i_cp16 iv))) [])
         else
          inb <- cmp ULt idx ki (tc_count c) ;; sz <- sel i32t inb (i_cp16 iv) (i_wzero iv) ;;
          sx <- sel idx inb gi (i_c0 iv) ;; p <- gptr c mref mty mtext sx ;;
          ret (cpline off (i * bl) bl (vreg p) (Some (vreg sz)) []))
      | Some (cbase, climit) =>
        cok <- cmpimm ULt cbase climit ;;
        inb <- (if full then ret cok
                else kinb <- cmp ULt idx ki (tc_count c) ;; bin "arith.andi" i1t cok kinb) ;;
        sz <- sel i32t inb (i_cp16 iv) (i_wzero iv) ;;
        sx <- sel idx inb gi (i_c0 iv) ;; p <- gptr c mref mty mtext sx ;;
        ret (cpline off (i * bl) bl (vreg p) (Some (vreg sz)) [])
      end
    else
      ws <- chunk_words_pred c iv mref mty mtext full lean gi (fun _ => ret ki)
              (fun u => match col_base with
                        | None => ret None
                        | Some (cbase, climit) => cu <- coff cbase u ;; cok <- cmpimm ULt cu climit ;; ret (Some cok)
                        end) ;;
      ret (cpline off (i * bl) bl ""%string None ws)) (seq 0 cnt).

Definition gen_copies (c : tcc) (iv : tinit) (tt : ttile) (vec full lean : bool) (win st : nat)
    : M (async_mlir_stmt * async_mlir_stmt) :=
  k0 <- imm "arith.muli" win (tc_bk c) ;; ka <- ib "arith.addi" k0 (i_cpak iv) ;;
  la <- (if tc_at c then
    (* a transposed A: the rows of a [k][m] stage *)
    across_lines c iv (tc_a c) (tc_aty c) (tc_atext c) vec full lean (nth 2 (i_cpt iv) 0) k0 (nth 0 (i_cpt iv) 0)
      (nth 0 (t_cpagb tt) 0) (tc_p c) (tc_akr c) (tc_amp c) (tc_acp c) None
   else
    ga <- ib "arith.addi" (nth 0 (t_cpagb tt) 0) ka ;;
    ra_base <- (if tc_pred c then ib "arith.addi" (t_rowb tt) (i_cpar0 iv) else ret 0) ;;
    mmap (fun i =>
    gi <- coff ga (i * tc_rstep c * tc_p c) ;;
    lok <- (if tc_pred c then ri <- coff ra_base (i * tc_rstep c) ;; rok <- cmp ULt idx ri (t_rend tt) ;; ret (Some rok) else ret None) ;;
    along_line c iv (tc_a c) (tc_aty c) (tc_atext c) vec full lean (i_cpao iv) (i * tc_rbytes c) (tc_rbytes c) ka gi lok) (seq 0 (tc_acp c))) ;;
  lb <- (if tc_bt c then
    (* a transposed B: the rows of a [row][k] stage, copied as A's *)
    gb <- ib "arith.addi" (nth 0 (t_cpbgb tt) 0) ka ;;
    cb_base <- (if tc_pred c then ib "arith.addi" (t_colb tt) (i_cpar0 iv) else ret 0) ;;
    mmap (fun i =>
      gi <- coff gb (i * tc_rstep c * tc_q c) ;;
      lok <- (if tc_pred c then ci <- coff cb_base (i * tc_rstep c) ;; cok <- cmpimm ULt ci (tc_n c) ;; ret (Some cok) else ret None) ;;
      along_line c iv (tc_b c) (tc_bty c) (tc_btext c) vec full lean (i_cpao iv) (i * tc_rbytes c) (tc_rbytes c) ka gi lok) (seq 0 (tc_bcp c))
   else
    cb <- (if tc_pred c then cb0 <- ib "arith.addi" (t_colb tt) (i_cpbcn iv) ;; ret (Some (cb0, tc_n c)) else ret None) ;;
    across_lines c iv (tc_b c) (tc_bty c) (tc_btext c) vec full lean (i_cpbo iv) k0 (nth 0 (i_cpbkr iv) 0)
      (nth 0 (t_cpbgb tt) 0) (tc_n c) (tc_bkr c) (tc_bnp c) (tc_bcp c) cb) ;;
  ta <- fresh ;; tb <- fresh ;;
  let cache := if vec then "cg"%string else "ca"%string in
  ret (AsyncNvvm (NvvmCpAsyncSharedGlobalN ("%q" ++ nvvm_nat ta)%string (mk_smem_slot_ref 0 st) la cache),
       AsyncNvvm (NvvmCpAsyncSharedGlobalN ("%q" ++ nvvm_nat tb)%string (mk_smem_slot_ref 1 st) lb cache)).

Definition commit : async_mlir_stmt := AsyncNvvm NvvmCpAsyncCommitGroup.
Definition empty_group : async_mlir_stmt := AsyncSeq AsyncSkip commit.
Definition zero_group (wzero st : nat) : async_mlir_stmt :=
  AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 st) 4)
    (AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 st) 4) commit).

(** One commit group: its register work, then the two copy ops, then the commit ([grp_okb]). *)
Definition gen_group (c : tcc) (iv : tinit) (tt : ttile) (vec full lean : bool) (win : M nat) (st : nat)
    : M async_mlir_stmt :=
  r <- region (w <- win ;; gen_copies c iv tt vec full lean w st) ;;
  let '((ca, cb), sc) := r in
  ret (AsyncSeq sc (AsyncSeq (AsyncSeq ca cb) commit)).

(** ** Fragments and instructions *)

(** An [ldmatrix.x4] of slot [b] of stage [st] at the lane offset [off] plus [base], rounded ([w + 0x1000]). *)
Definition ldm4 (iv : tinit) (b st off base span : nat) : M (list (nat * nat)) :=
  ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
  emit (AsyncNvvm (NvvmLdMatrixAt tg ds (mk_smem_slot_ref b st)
          (mk_cp_line (vreg off) base span ""%string 16 None []) false)) ;;;
  mmap (fun d => r <- bin "arith.addi" i32t d (i_whalf iv) ;; ret (d, r)) ds.

(** The rounded word [d + 0x1000], with the loaded word [d]. *)
Definition rnd (iv : tinit) (d : nat) : M (nat * nat) := r <- bin "arith.addi" i32t d (i_whalf iv) ;; ret (d, r).

(** The [NFRAG] rounded fragment words of K step [ks] of stage [st]: the A words [(i, r)] at [4 i + r], then the
    B words [(j, h)] at [16 + 2 j + h]; each is [w + 0x1000] of the loaded word.  A (and a transposed B, two n8
    tiles per [ldmatrix]) by [ldmatrix.x4] from a [row][k] stage, m16 tile [i] [64 BK] bytes on; a row-major B
    by 32-bit loads of K row [8 ks + t + 4 h], column [wn + 8 j + g]. *)
Definition gen_frags_r (c : tcc) (iv : tinit) (ks st : nat) : M (list (nat * nat) * list (nat * nat)) :=
  fa <- (if tc_at c then
           (* transposed A: register r of m16 tile i is row 16 i + g + 8 (r mod 2), K position 8 ks + t + 4 (r / 2) *)
           let span := tc_sa_bytes c - ((8 * (tc_ksn c - 1) + 4) * tc_amp c + 56) * 4 in
           ws <- mmap (fun x =>
             let i := x / 4 in let r := x mod 4 in
             d <- fresh ;; tg <- tagq ;;
             emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 0 st)
                     (mk_cp_line (vreg (nth 0 (i_aob iv) 0)) (((8 * ks + 4 * (r / 2)) * tc_amp c + 16 * i + 8 * (r mod 2)) * 4)
                        span ""%string 4 None []))) ;;;
             rnd iv d) (seq 0 16) ;;
           ret [ws]
         else mmap (fun i => ldm4 iv 0 st (nth ks (i_aob iv) 0) (64 * tc_bk c * i) (tc_sa_bytes c - 3 * 64 * tc_bk c))
          [0; 1; 2; 3]) ;;
  fb <- (if tc_bt c then
           bs <- mmap (fun jj => ldm4 iv 1 st (nth ks (i_bob iv) 0) (64 * tc_bk c * jj)
                                   (tc_sb_bytes c - (tc_ntl c / 2 - 1) * 64 * tc_bk c)) (seq 0 (tc_ntl c / 2)) ;;
           ret (concat bs)
         else
           let span := tc_sb_bytes c - ((8 * (tc_ksn c - 1) + 4) * tc_bnp c + 8 * (tc_ntl c - 1)) * 4 in
           mmap (fun x =>
             let j := x / 2 in let hh := x mod 2 in
             d <- fresh ;; tg <- tagq ;;
             emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 st)
                     (mk_cp_line (vreg (nth 0 (i_bob iv) 0)) (((8 * ks + 4 * hh) * tc_bnp c + 8 * j) * 4) span ""%string 4 None []))) ;;;
             rnd iv d) (seq 0 (2 * tc_ntl c))) ;;
  ret (concat fa, fb).

(** ** The machine guard (legacy [tm_word], [tm_fold]): the magnitude of a loaded word [d], [+inf] when its
    rounding is subnormal ([(d & 0x7fffffff) - 0x1000 <u 0x7FE000]), and a tree of NaN-propagating maxima of the
    magnitudes of a fragment set, folded into [gin]. *)
Definition gen_mag (iv : tinit) (d : nat) : M nat :=
  f <- op1 "arith.bitcast" f32t [(d, i32t)] [] ;; a0 <- op1 "math.absf" f32t [(f, f32t)] [] ;;
  m <- bin "arith.andi" i32t d (gk_wmag iv) ;; dd <- bin "arith.subi" i32t m (i_whalf iv) ;;
  u <- cmp ULt i32t dd (gk_wsubr iv) ;; sel f32t u (gk_ginf iv) a0.

Fixpoint max_pairs (vals : list nat) : M (list nat) :=
  match vals with
  | a :: b :: r => t <- bin "arith.maximumf" f32t a b ;; rest <- max_pairs r ;; ret (t :: rest)
  | l => ret l
  end.

Fixpoint max_tree (fuel : nat) (vals : list nat) : M nat :=
  match fuel with
  | 0 => ret (hd 0 vals)
  | S f => match vals with [a] => ret a | _ => n <- max_pairs vals ;; max_tree f n end
  end.

Definition gen_fold (iv : tinit) (raws : list nat) (gin : nat) : M nat :=
  ms <- mmap (gen_mag iv) raws ;; top <- max_tree 8 ms ;; bin "arith.maximumf" f32t gin top.

(** The fragments of K step [ks] of stage [st]; with a guard [Some gin], their magnitudes folded into it.
    On 2-warp-row tiles ([BM = 128], [WQ >= 2]) each warp folds only A when [wr = wq] and only B otherwise
    (selecting the 16 words via [i_gra], covering every staged A row and B column without warp-divergent control
    flow, mirroring legacy [tm_lean_guard_coverage]). *)
Definition gen_frags_g (c : tcc) (iv : tinit) (ks st : nat) (g : option nat) : M (list nat * option nat) :=
  p <- gen_frags_r c iv ks st ;;
  let '(fa, fb) := p in
  let rnds := map snd fa ++ map snd fb in
  match g with
  | None => ret (rnds, None)
  | Some gin =>
      raws <- (if Nat.eqb (tc_bm c) 128 && Nat.leb 2 (tc_wq c) then
                 let ra := map fst fa in
                 let rb := map fst fb in
                 let nb := List.length rb in
                 mmap (fun k => sel i32t (i_gra iv) (nth k ra 0) (nth (k mod nb) rb 0)) (seq 0 (List.length ra))
               else ret (map fst fa ++ map fst fb)) ;;
      go <- gen_fold iv raws gin ;; ret (rnds, Some go)
  end.

Definition gen_frags (c : tcc) (iv : tinit) (ks st : nat) : M (list nat) :=
  p <- gen_frags_r c iv ks st ;; ret (map snd (fst p) ++ map snd (snd p)).

Definition olist (o : option nat) : list nat := match o with Some x => [x] | None => [] end.

Fixpoint assoc_nat (k : nat) (l : list (nat * list nat)) : list nat :=
  match l with [] => [] | (k', v) :: r => if Nat.eqb k k' then v else assoc_nat k r end.

(** The [4 NTL] instructions of one K step from the fragments [F] and the accumulators [acc] (index
    [(NTL i + j) 4 + r]); the n8 tiles of odd m16 rows are visited in reverse. *)
Definition gen_mma (c : tcc) (F acc : list nat) : M (list nat) :=
  let ntl := tc_ntl c in
  rows <- mmap (fun i =>
    row <- mmap (fun j0 =>
      let j := if Nat.odd i then ntl - 1 - j0 else j0 in
      ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
      emit (AsyncNvvm (NvvmMmaSyncU tg ds (map (fun r => nth (4 * i + r) F 0) [0; 1; 2; 3])
              (map (fun h => nth (16 + 2 * j + h) F 0) [0; 1])
              (map (fun r => nth ((ntl * i + j) * 4 + r) acc 0) [0; 1; 2; 3]) "m = 16, n = 8, k = 8" "tf32")) ;;;
      ret (j, ds)) (seq 0 ntl) ;;
    ret (concat (map (fun j => assoc_nat j row) (seq 0 ntl)))) [0; 1; 2; 3] ;;
  ret (concat rows).

(** The first C word of row [row]: [row N], plus [bq tc_cgap] for C slices spaced wider than [RB N] words
    ([bq] the batch of the tile's staged origin). *)
Definition crow (c : tcc) (tt : ttile) (row : nat) : M nat :=
  if Nat.eqb (tc_cgap c) 0 then imm "arith.muli" row (tc_n c)
  else r <- imm "arith.muli" row (tc_n c) ;; bq <- imm "arith.divui" (t_rowb tt) (tc_rb c) ;;
    g <- imm "arith.muli" bq (tc_cgap c) ;; ib "arith.addi" r g.

(** ** The epilogue: the owned outputs of the thread's accumulators [vals] ([None]: the zero tile's [+0]).
    When [tc_cstatic] holds (even [N] and even C slice stride), [i_cvec] is block-uniform and every pair's two
    columns share the same ownership predicate ([col >= col0 <-> col + 1 >= col0]), so a single uniform branch on
    [i_cvec] separates the 64-bit vector-store path from the scalar fallback without executing predicated scalar
    stores on the vectorized path. *)
Definition gen_plain_epilogue_body (c : tcc) (iv : tinit) (tt : ttile) (vals : option (list nat)) (use_vec : bool) : M unit :=
  t2 <- imm "arith.muli" (i_t iv) 2 ;; wmg <- ib "arith.addi" (i_wm iv) (i_g iv) ;;
  let row_scope := negb (Nat.eqb (tc_nt c) 64) in
  mfor 4 (fun i => mfor 2 (fun hh =>
    rl <- imm "arith.addi" wmg (16 * i + 8 * hh) ;; row <- ib "arith.addi" (t_rowb tt) rl ;;
    r0 <- cmp UGe idx row (t_row0 tt) ;; r1 <- cmp ULt idx row (t_rend tt) ;; rok <- bin "arith.andi" i1t r0 r1 ;;
    go <- crow c tt row ;;
    let emit_cols :=
      mfor (tc_ntl c) (fun j =>
        cl <- imm "arith.addi" (i_wn iv) (8 * j) ;; cl2 <- ib "arith.addi" cl t2 ;;
        col <- ib "arith.addi" (t_colb tt) cl2 ;; gi <- ib "arith.addi" go col ;;
        cok0 <- (if tc_pred c then c0l <- cmp UGe idx col (t_col0 tt) ;; c0h <- cmpimm ULt col (tc_n c) ;; bin "arith.andi" i1t c0l c0h
                 else cmp UGe idx col (t_col0 tt)) ;;
        ok0 <- (if row_scope then ret cok0 else bin "arith.andi" i1t rok cok0) ;;
        vs <- mmap (fun e =>
          match vals with
          | None => ret (i_fz iv)
          | Some acc =>
              let a := nth ((tc_ntl c * i + j) * 4 + 2 * hh + e) acc 0 in
              match tc_mask c with
              | 1 => ce <- coff col e ;; k <- cmp UGe idx ce row ;; sel f32t k a (i_fz iv)
              | 2 => ce <- coff col e ;; k <- cmp ULe idx ce row ;; sel f32t k a (i_fz iv)
              | _ => ret a
              end
          end) [0; 1] ;;
        let v0 := nth 0 vs 0 in let v1 := nth 1 vs 0 in
        if use_vec then
          tg <- tagq ;;
          emit (AsyncLocalIf (vreg ok0) (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1] (tc_c c) (tc_cty c) (tc_ctext c) gi 8)))
        else
          ce1 <- imm "arith.addi" col 1 ;;
          cok1 <- (if tc_pred c then c1l <- cmp UGe idx ce1 (t_col0 tt) ;; c1h <- cmpimm ULt ce1 (tc_n c) ;; bin "arith.andi" i1t c1l c1h
                   else cmp UGe idx ce1 (t_col0 tt)) ;;
          ok1 <- (if row_scope then ret cok1 else bin "arith.andi" i1t rok cok1) ;;
          emit (AsyncLocalIf (vreg ok0) (AsyncPrim (mkp "memref.store" [(v0, f32t); (tc_c c, tc_cty c); (gi, idx)] [] []))) ;;;
          st1 <- region (gi1 <- imm "arith.addi" gi 1 ;;
                         emit (AsyncPrim (mkp "memref.store" [(v1, f32t); (tc_c c, tc_cty c); (gi1, idx)] [] []))) ;;
          emit (AsyncLocalIf (vreg ok1) (snd st1))) in
    if row_scope then
      row_body <- region emit_cols ;;
      emit (AsyncLocalIf (vreg rok) (snd row_body))
    else
      emit_cols)).

Definition gen_plain_epilogue (c : tcc) (iv : tinit) (tt : ttile) (vals : option (list nat)) : M unit :=
  if tc_cstatic c then
    th <- region (gen_plain_epilogue_body c iv tt vals true) ;;
    el <- region (gen_plain_epilogue_body c iv tt vals false) ;;
    emit (AsyncBranchIf (vreg (i_cvec iv)) (snd th) (Some (snd el)))
  else
    gen_plain_epilogue_body c iv tt vals false.

(** Full-warp [f32] butterfly shuffle via [NvvmShflBflyF32]. *)
Definition gen_bfly_f32 (src delta : nat) : M nat :=
  r <- fresh ;; emit (AsyncNvvm (NvvmShflBflyF32 r src delta)) ;;; ret r.

(** GroupNorm moment partials over the prepared epilogue words (emit/Tf32MmaGemmPartialsPlan.v, #1343, #1701).
    Uses a 2-butterfly quad-leader broadcast ([bfly 1] + [select] + [bfly 2] + [select]) instead of [shfl.sync idx],
    followed by the thread-local moment fold and two butterfly reductions ([delta = 1, 2]) on [a] and [b]. *)
Definition gen_partials (c : tcc) (tp : tc_partials) (iv : tinit) (tt : ttile)
    (prep : list (list (nat * nat * list (nat * list (nat * nat * nat))))) : M unit :=
  let W := tp_width tp in
  let G := tc_n c / W in
  let jw := W / 8 in
  let groups := 64 / W in
  tb0_a <- imm "arith.andi" (i_t iv) 1 ;; tb0 <- cmp Ne idx tb0_a (i_c0 iv) ;;
  tb1_a <- imm "arith.andi" (i_t iv) 2 ;; tb1 <- cmp Ne idx tb1_a (i_c0 iv) ;;
  pt0 <- cmp Eq idx (i_t iv) (i_c0 iv) ;;
  pcw <- ib "arith.addi" (t_colb tt) (i_wn iv) ;;
  pgw <- imm "arith.divui" pcw W ;;
  mfor 4 (fun i =>
    let row_i := nth i prep [] in
    mfor 2 (fun hh =>
      let '(row, rok, js) := nth hh row_i (0, 0, []) in
      let word_at j ee :=
        let '(_, ws) := nth j js (0, []) in
        snd (nth ee ws (0, 0, 0)) in
      mfor groups (fun q =>
        let w0 := word_at (q * jw) 0 in
        (* 2-bfly quad-leader broadcast: exact lane (t = 0) value to every lane t in {0,1,2,3} *)
        x1 <- gen_bfly_f32 w0 1 ;;
        y <- sel f32t tb0 x1 w0 ;;
        y2 <- gen_bfly_f32 y 2 ;;
        shift <- sel f32t tb1 y2 y ;;
        (* Fold thread's 2*jw words in increasing column order from (0.0, 0.0) *)
        ab <- fold_left (fun m k =>
          p <- m ;;
          let '(a, b) := p in
          let w := word_at (q * jw + k / 2) (k mod 2) in
          d <- bin "arith.subf" f32t w shift ;;
          sq <- bin "arith.mulf" f32t d d ;;
          a' <- bin "arith.addf" f32t a d ;;
          b' <- bin "arith.addf" f32t b sq ;;
          ret (a', b')) (seq 0 (2 * jw)) (ret (i_fz iv, i_fz iv)) ;;
        let '(alast, blast) := ab in
        xa1o <- gen_bfly_f32 alast 1 ;;
        xb1o <- gen_bfly_f32 blast 1 ;;
        xa1 <- bin "arith.addf" f32t alast xa1o ;;
        xb1 <- bin "arith.addf" f32t blast xb1o ;;
        xa2o <- gen_bfly_f32 xa1 2 ;;
        xb2o <- gen_bfly_f32 xb1 2 ;;
        xa2 <- bin "arith.addf" f32t xa1 xa2o ;;
        xb2 <- bin "arith.addf" f32t xb1 xb2o ;;
        g <- imm "arith.addi" pgw q ;;
        g2 <- imm "arith.muli" g 2 ;;
        r2 <- imm "arith.muli" row (2 * G) ;;
        ia <- ib "arith.addi" r2 g2 ;;
        ib_ix <- imm "arith.addi" ia 1 ;;
        ok <- bin "arith.andi" i1t rok pt0 ;;
        st <- region (
          emit (AsyncPrim (mkp "memref.store" [(xa2, f32t); (tp_p tp, tp_pty tp); (ia, idx)] [] [])) ;;;
          emit (AsyncPrim (mkp "memref.store" [(xb2, f32t); (tp_p tp, tp_pty tp); (ib_ix, idx)] [] []))) ;;
        emit (AsyncLocalIf (vreg ok) (snd st))))).

(** The stores with a scalar epilogue [e] (emit/Tf32MmaGemmEpiloguePrinter.v, [tme_guarded]): the root literals,
    then every owned output of the thread prepared (its row, column and output index, and the epilogue on its
    accumulator), then the prepared words stored as the plain stores store the accumulators, followed by
    optional GroupNorm moment partials ([tc_part c]). *)
Definition gen_epi_epilogue (c : tcc) (e : tc_epilogue) (iv : tinit) (tt : ttile) (acc : list nat) : M unit :=
  t2 <- imm "arith.muli" (i_t iv) 2 ;; wmg <- ib "arith.addi" (i_wm iv) (i_g iv) ;;
  lits <- te_lit_vals e ;;
  prep <- mmap (fun i => mmap (fun hh =>
    rl <- imm "arith.addi" wmg (16 * i + 8 * hh) ;; row <- ib "arith.addi" (t_rowb tt) rl ;;
    r0 <- cmp UGe idx row (t_row0 tt) ;; r1 <- cmp ULt idx row (tc_rows c) ;; rok <- bin "arith.andi" i1t r0 r1 ;;
    go <- crow c tt row ;;
    js <- mmap (fun j =>
      cl <- imm "arith.addi" (i_wn iv) (8 * j) ;; cl2 <- ib "arith.addi" cl t2 ;;
      col <- ib "arith.addi" (t_colb tt) cl2 ;; gi <- ib "arith.addi" go col ;;
      ws <- mmap (fun ee =>
        ce <- coff col ee ;; cok <- cmp UGe idx ce (t_col0 tt) ;; ok <- bin "arith.andi" i1t rok cok ;;
        gie <- coff gi ee ;;
        w <- te_output e lits (nth ((tc_ntl c * i + j) * 4 + 2 * hh + ee) acc 0) row ce gie ;;
        ret (ok, gie, w)) [0; 1] ;;
      ret (gi, ws)) (seq 0 (tc_ntl c)) ;;
    ret (row, rok, js)) [0; 1]) [0; 1; 2; 3] ;;
  mmap (fun l => mmap (fun row_entry =>
    let '(_, _, l2) := row_entry in
    mmap (fun gws =>
      let '(gi, ws) := gws in
      let '(ok0, gi0, v0) := nth 0 ws (0, 0, 0) in let '(ok1, gi1, v1) := nth 1 ws (0, 0, 0) in
      sc <- (if tc_cstatic c then
               pair <- bin "arith.andi" i1t ok0 (i_cvec iv) ;; tg <- tagq ;;
               emit (AsyncLocalIf (vreg pair) (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1] (tc_c c) (tc_cty c) (tc_ctext c) gi 8))) ;;;
               np <- bin "arith.xori" i1t pair (i_true iv) ;;
               s0 <- bin "arith.andi" i1t np ok0 ;; s1 <- bin "arith.andi" i1t np ok1 ;; ret (s0, s1)
             else ret (ok0, ok1)) ;;
      emit (AsyncLocalIf (vreg (fst sc)) (AsyncPrim (mkp "memref.store" [(v0, f32t); (tc_c c, tc_cty c); (gi0, idx)] [] []))) ;;;
      emit (AsyncLocalIf (vreg (snd sc)) (AsyncPrim (mkp "memref.store" [(v1, f32t); (tc_c c, tc_cty c); (gi1, idx)] [] []))))
    l2) l) prep ;;;
  match tc_part c with
  | Some tp => gen_partials c tp iv tt prep
  | None => ret Datatypes.tt
  end.

(** The stores of a tile: the plain ones, or with the configuration's epilogue. The zero tile (a masked tile with
    no owned output on or below the diagonal) is plain: the epilogue printer admits no mask. *)
Definition gen_epilogue (c : tcc) (iv : tinit) (tt : ttile) (vals : option (list nat)) : M unit :=
  match tc_epi c, vals with
  | Some e, Some acc => gen_epi_epilogue c e iv tt acc
  | _, _ => gen_plain_epilogue c iv tt vals
  end.

(** ** The ring tile *)
Definition mk_accs (inits : list nat) (tys : normalized_type) : M (list (nat * nat)) :=
  mmap (fun x => a <- fresh ;; o <- fresh ;; ret (a, o)) inits.

Definition las (ao : list (nat * nat)) (inits nexts : list nat) (ty : normalized_type) : list loop_arg :=
  map (fun p => let '((a, o), (i, n)) := p in LaAcc a i n o ty) (combine ao (combine inits nexts)).

Definition brs (thens elses : list nat) (outs : list nat) (ty : normalized_type) : list br_res :=
  map (fun p => let '(t, (e, o)) := p in mk_br_res t e o ty) (combine thens (combine elses outs)).

(** The K steps [ks .. KSN-2] of a window of stage [st]: the fragments of step [ks + 1] (folded into the guard
    [G], if any), then the instructions of step [ks] (fragments [F], accumulators [Y]); the fragments of step
    [KSN - 1], the accumulators and the guard. *)
Fixpoint gen_steps (c : tcc) (iv : tinit) (st : nat) (fuel ks : nat) (F Y : list nat) (G : option nat)
    : M (list nat * list nat * option nat) :=
  match fuel with
  | 0 => ret (F, Y, G)
  | S fuel' => fr <- gen_frags_g c iv (S ks) st G ;; Y' <- gen_mma c F Y ;; gen_steps c iv st fuel' (S ks) (fst fr) Y' (snd fr)
  end.

(** One window segment over [ub]: carried accumulators (inits [ai]), the guard (init [gi], guarded kernel) and
    fragments (inits [fi]); [full]: every window it issues is full, else the issue is chosen between full, partial
    and empty. *)
Definition gen_seg (c : tcc) (iv : tinit) (tt : ttile) (vec full : bool) (ub : nat) (ai fi : list nat) (gi : option nat)
    : M (ring_seg * list nat * list nat * option nat) :=
  w <- fresh ;;
  aa <- mk_accs ai f32t ;; fa <- mk_accs fi i32t ;;
  ga <- (match gi with Some _ => a <- fresh ;; o <- fresh ;; ret (Some (a, o)) | None => ret None end) ;;
  let acc_args := map fst aa in let frag_args := map fst fa in
  rw <- region (gen_steps c iv 0 (tc_ksn c - 1) 0 frag_args acc_args (option_map fst ga)) ;;
  let '((Fl, Yl, Gl), rws) := rw in
  g <- region (
    wnx <- imm "arith.addi" w (tc_ns c - 1) ;;
    if full then (gg <- gen_group c iv tt vec vec true (ret wnx) (tc_ns c - 1) ;; emit gg) else
      wmore <- cmp ULt idx wnx (i_kt iv) ;; wfull <- cmp ULt idx wnx (i_kf iv) ;;
      gf <- gen_group c iv tt vec true true (ret wnx) (tc_ns c - 1) ;;
      gp <- gen_group c iv tt vec false true (ret wnx) (tc_ns c - 1) ;;
      emit (AsyncBranchIf (vreg wfull) gf (Some (AsyncBranchIf (vreg wmore) gp (Some empty_group))))) ;;
  rn <- region (fr <- gen_frags_g c iv 0 1 Gl ;; Y1 <- gen_mma c Fl Yl ;; ret (fr, Y1)) ;;
  let '((fr, Y1), rns) := rn in
  let gargs := match ga, gi, snd fr with
               | Some (a, o), Some i, Some n => [LaAcc a i n o f32t]
               | _, _, _ => []
               end in
  let args := las aa ai Y1 f32t ++ gargs ++ las fa fi (fst fr) i32t in
  ret (mk_seg (vreg w) (vreg ub) args rws (snd g) rns, map snd aa, map snd fa, option_map snd ga).

(** Four consecutive full windows [u = 0..3] with static ring stages [u mod 4], [(u + 3) mod 4], [(u + 1) mod 4],
    eliminating per-iteration stage-modulo arithmetic and hoisted dynamic slot pointers in the guard-free
    vectorized steady loop (4-stage ring). *)
Fixpoint gen_seg4_wins (c : tcc) (iv : tinit) (tt : ttile) (vec : bool) (w : nat) (us : list nat)
    (F Y : list nat) (G : option nat)
    : M (list (async_mlir_stmt * async_mlir_stmt * async_mlir_stmt) * list nat * list nat * option nat) :=
  match us with
  | [] => ret ([], F, Y, G)
  | u :: rest =>
      let ns := tc_ns c in
      let s0 := u mod ns in
      let s1 := (u + 1) mod ns in
      let s3 := (u + ns - 1) mod ns in
      rw <- region (gen_steps c iv s0 (tc_ksn c - 1) 0 F Y G) ;;
      let '((Fl, Yl, Gl), rws) := rw in
      g <- region (wnx <- imm "arith.addi" w (u + ns - 1) ;;
                   gg <- gen_group c iv tt vec true true (ret wnx) s3 ;; emit gg) ;;
      rn <- region (fr <- gen_frags_g c iv 0 s1 Gl ;; Y1 <- gen_mma c Fl Yl ;; ret (fr, Y1)) ;;
      let '((fr, Y1), rns) := rn in
      tl <- gen_seg4_wins c iv tt vec w rest (fst fr) Y1 (snd fr) ;;
      let '(((ws, Ff), Yf), Gf) := tl in
      ret ((rws, snd g, rns) :: ws, Ff, Yf, Gf)
  end.

Definition gen_seg4 (c : tcc) (iv : tinit) (tt : ttile) (vec : bool) (ub : nat) (ai fi : list nat) (gi : option nat)
    : M (ring_seg * list nat * list nat * option nat) :=
  w <- fresh ;;
  aa <- mk_accs ai f32t ;; fa <- mk_accs fi i32t ;;
  ga <- (match gi with Some _ => a <- fresh ;; o <- fresh ;; ret (Some (a, o)) | None => ret None end) ;;
  res <- gen_seg4_wins c iv tt vec w (seq 0 (tc_ns c)) (map fst fa) (map fst aa) (option_map fst ga) ;;
  let '(((wins, Ff), Yf), Gf) := res in
  let gargs := match ga, gi, Gf with
               | Some (a, o), Some i, Some n => [LaAcc a i n o f32t]
               | _, _, _ => []
               end in
  let args := las aa ai Yf f32t ++ gargs ++ las fa fi Ff i32t in
  ret (RSegN (tc_ns c) (vreg w) (vreg ub) (vreg (i_c4 iv)) args wins, map snd aa, map snd fa, option_map snd ga).

(** The steps [ks .. KSN-1] of the peeled last window, each only below [kact]: a nest of value-yielding branches
    on [lkk_ks = ktm BK + 8 ks < kact], the branch of step [ks + 1] inside the one of step [ks]; the accumulators
    and the guard, if any. *)
Fixpoint gen_last (c : tcc) (iv : tinit) (fuel ks lkk : nat) (Y : list nat) (G : option nat) : M (list nat * option nat) :=
  match fuel with
  | 0 => ret (Y, G)
  | S fuel' =>
      lkk' <- imm "arith.addi" lkk 8 ;; ll <- cmp ULt idx lkk' (tc_count c) ;;
      inner <- region (fr <- gen_frags_g c iv ks 0 G ;; Y' <- gen_mma c (fst fr) Y ;; gen_last c iv fuel' (S ks) lkk' Y' (snd fr)) ;;
      outs <- mmap (fun _ => fresh) (seq 0 (tc_nacc c)) ;;
      go <- (match G with Some _ => o <- fresh ;; ret (Some o) | None => ret None end) ;;
      emit (AsyncBranchIfV (vreg ll) (brs (fst (fst inner) ++ olist (snd (fst inner))) (Y ++ olist G) (outs ++ olist go) f32t)
              (snd inner) AsyncSkip) ;;;
      ret (outs, go)
  end.

(** The ring tile of one path: the [ns - 1] prologue groups, the window-0 fragments, the two segments, the peeled
    last window and the epilogue; the guarded kernel's tile ends with [gok] (the guard below the limit) instead,
    and returns it with the accumulators (the vote and the stores follow the tile). *)
Definition gen_ring (c : tcc) (iv : tinit) (tt : ttile) (vec : bool) : M (ring_tile * option (nat * list nat)) :=
  (* a prologue window past [kt] stores one zero word into each of its two slots instead of copying, so every slot
     has a writer before its first read ([pro_okb]) *)
  pro <- mmap (fun st =>
    gg <- gen_group c iv tt vec false false (kidx st) st ;;
    ret (AsyncBranchIf (vreg (nth st (i_pl iv) 0)) gg (Some (zero_group (i_wzero iv) st)))) (seq 0 (tc_ns c - 1)) ;;
  let g0 := if tc_guard c then Some (i_fz iv) else None in
  r0 <- region (
    th <- region (gen_frags_g c iv 0 0 g0) ;;
    outs <- mmap (fun _ => fresh) (seq 0 (tc_nfrag c)) ;;
    go <- (match g0 with Some _ => o <- fresh ;; ret (Some o) | None => ret None end) ;;
    emit (AsyncBranchIfV (vreg (i_any iv))
            (brs (fst (fst th)) (repeat (i_wzero iv) (tc_nfrag c)) outs i32t ++
             brs (olist (snd (fst th))) (olist g0) (olist go) f32t) (snd th) AsyncSkip) ;;;
    ret (outs, go)) ;;
  zs <- region (mmap (fun _ => ret (i_fz iv)) (seq 0 (tc_nacc c))) ;;
  s1 <- (if vec && tc_use_seg4 c
         then gen_seg4 c iv tt vec (i_peel4 iv) (fst zs) (fst (fst r0)) (snd (fst r0))
         else gen_seg c iv tt vec true (i_peel iv) (fst zs) (fst (fst r0)) (snd (fst r0))) ;;
  let '(((seg1, a1), f1), g1) := s1 in
  s2 <- gen_seg c iv tt vec false (i_ktm iv) a1 f1 g1 ;;
  let '(((seg2, a2), f2), g2) := s2 in
  rp <- region (
    th <- region (
      Y0 <- gen_mma c f2 a2 ;;
      lkk0 <- imm "arith.muli" (i_ktm iv) (tc_bk c) ;;
      gen_last c iv (tc_ksn c - 1) 1 lkk0 Y0 g2) ;;
    outs <- mmap (fun _ => fresh) (seq 0 (tc_nacc c)) ;;
    go <- (match g2 with Some _ => o <- fresh ;; ret (Some o) | None => ret None end) ;;
    emit (AsyncBranchIfV (vreg (i_any iv)) (brs (fst (fst th) ++ olist (snd (fst th))) (a2 ++ olist g2) (outs ++ olist go) f32t)
            (snd th) AsyncSkip) ;;;
    ret (outs, go)) ;;
  let '((accs, gl), rps) := rp in
  match gl with
  | Some gv =>
      (* [gok = glim > g], ordered: [g < glim], false on NaN (legacy [cmpf olt g, glim]) *)
      ep <- region (op1 "arith.cmpf" i1t [(gk_glim iv, f32t); (gv, f32t)]
                      [("predicate"%string, FloatingAttribute (FloatingPredicate FloatOrderedGreater))]) ;;
      ret (mk_rtile pro (snd r0) [seg1; seg2] rps (snd ep), Some (fst ep, accs))
  | None =>
      ep <- region (gen_epilogue c iv tt (Some accs)) ;;
      ret (mk_rtile pro (snd r0) [seg1; seg2] rps (snd ep), None)
  end.

(** ** The exact fallback (legacy [tm_fallback], [tme_fallback]): every owned output of the tile from the
    declared source chain, [tf32-rna/v1] of both operand words and one FMA per K position from [+0], then the
    configuration's epilogue (or the mask's select), stored.  Thread [tid] computes elements [tid + NT j] of the
    [BM x BN] tile, [j < BM BN / NT]. *)
Definition gen_rna (iv : tinit) (w : nat) : M nat :=
  mg <- bin "arith.andi" i32t w (gk_wmag iv) ;; n <- cmp UGt i32t mg (gk_winf iv) ;;
  a <- bin "arith.addi" i32t w (i_whalf iv) ;; k <- bin "arith.andi" i32t a (gk_wkeep iv) ;;
  s <- sel i32t n (gk_wnan iv) k ;; op1 "arith.bitcast" f32t [(s, i32t)] [].

Definition gen_fallback (c : tcc) (iv : tinit) (tt : ttile) : M unit :=
  lits <- (match tc_epi c with Some e => te_lit_vals e | None => ret [] end) ;;
  fend <- kidx (tc_bm c * tc_bn c / tc_nt c) ;;
  j <- fresh ;;
  bd <- region (
    fj <- imm "arith.muli" j (tc_nt c) ;; fe <- ib "arith.addi" fj (i_tid iv) ;;
    frho <- imm "arith.divui" fe (tc_bn c) ;; fgam <- imm "arith.remui" fe (tc_bn c) ;;
    frow <- ib "arith.addi" (t_rowb tt) frho ;; fcol <- ib "arith.addi" (t_colb tt) fgam ;;
    fr0 <- cmp UGe idx frow (t_row0 tt) ;; fr1 <- cmp ULt idx frow (t_rend tt) ;;
    fc0 <- (if tc_pred c then fcl <- cmp UGe idx fcol (t_col0 tt) ;; fch <- cmpimm ULt fcol (tc_n c) ;; bin "arith.andi" i1t fcl fch
            else cmp UGe idx fcol (t_col0 tt)) ;;
    fk1 <- bin "arith.andi" i1t fr0 fr1 ;; fok <- bin "arith.andi" i1t fk1 fc0 ;;
    (* an element the thread does not own reads the tile's staged origin instead (its sum is not stored) *)
    frs <- sel idx fok frow (t_rowb tt) ;; fcs <- sel idx fok fcol (t_colb tt) ;;
    (* the batch of the tile's staged origin: its A rows start [bq SAB] words on (a batched A), its B words at the
       batch's slice *)
    bat <- (if Nat.eqb (tc_rb c) 0 then ret None else
              bq <- imm "arith.divui" (t_rowb tt) (tc_rb c) ;; bqr <- imm "arith.muli" bq (tc_rb c) ;;
              bqb <- bslice c bq ;; bqa <- (if tc_ab c then imm "arith.muli" bq (tc_sab c) else ret 0) ;;
              ret (Some (bqr, bqb, bqa))) ;;
    (* A element [(row, k)]: row-major [row P + k], transposed [k P + row]; batched, [row - bqr] in place of [row]
       and [bqa] words on *)
    arow <- (match bat with
             | Some (bqr, _, _) => if tc_ab c then ib "arith.subi" frs bqr else ret frs
             | None => ret frs
             end) ;;
    arel <- (if tc_at c then ret arow else imm "arith.muli" arow (tc_p c)) ;;
    abase <- (match bat with
              | Some (_, _, bqa) => if tc_ab c then ib "arith.addi" bqa arel else ret arel
              | None => ret arel
              end) ;;
    bbase <- (if tc_bt c then
                fbbc <- imm "arith.muli" fcs (tc_q c) ;;
                match bat with Some (_, bqb, _) => ib "arith.addi" bqb fbbc | None => ret fbbc end
              else match bat with Some (_, bqb, _) => ib "arith.addi" bqb fcs | None => ret fcs end) ;;
    fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
    inner <- region (
      fai <- (if tc_at c then fak <- imm "arith.muli" fk (tc_p c) ;; ib "arith.addi" fak abase else ib "arith.addi" abase fk) ;;
      fbi <- (if tc_bt c then ib "arith.addi" bbase fk else fbk <- imm "arith.muli" fk (tc_n c) ;; ib "arith.addi" bbase fbk) ;;
      fav <- op1 "memref.load" f32t [(tc_a c, tc_aty c); (fai, idx)] [] ;;
      fbv <- op1 "memref.load" f32t [(tc_b c, tc_bty c); (fbi, idx)] [] ;;
      faw <- op1 "arith.bitcast" i32t [(fav, f32t)] [] ;; fbw <- op1 "arith.bitcast" i32t [(fbv, f32t)] [] ;;
      far <- gen_rna iv faw ;; fbr <- gen_rna iv fbw ;;
      op1 "math.fma" f32t [(far, f32t); (fbr, f32t); (facc, f32t)] []) ;;
    emit (AsyncFor (vreg fk) "%c0"%string (vreg (tc_count c)) "%c1"%string
            [LaAcc facc (i_fz iv) (fst inner) fsum f32t] (snd inner)) ;;;
    body <- region (
      fgo <- crow c tt frow ;; fgi <- ib "arith.addi" fgo fcol ;;
      v <- (match tc_epi c with
            | Some e => te_output e lits fsum frow fcol fgi
            | None => match tc_mask c with
                      | 1 => k <- cmp UGe idx fcol frow ;; sel f32t k fsum (i_fz iv)
                      | 2 => k <- cmp ULe idx fcol frow ;; sel f32t k fsum (i_fz iv)
                      | _ => ret fsum
                      end
            end) ;;
      emit (AsyncPrim (mkp "memref.store" [(v, f32t); (tc_c c, tc_cty c); (fgi, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg fok) (snd body))) ;;
  emit (AsyncFor (vreg j) "%c0"%string (vreg fend) "%c1"%string [] (snd bd)).

Definition gen_tloop (c : tcc) (iv : tinit) (vec : bool) : M tloop :=
  tile <- fresh ;;
  pre <- region (iv' <- (if tc_local c then ids <- gen_ids c (i_c0 iv) ;; let '(tid, ln, rl) := ids in ret (tinit_with iv tid ln rl)
                         else ret iv) ;;
                 tt <- gen_tile_pre c iv' tile ;; ret (iv', tt)) ;;
  let iv := fst (fst pre) in
  let tt := snd (fst pre) in
  zero <- (match t_zero tt with
           | None => ret None
           | Some z => ze <- region (gen_epilogue c iv tt None) ;; ret (Some (vreg z, snd ze))
           end) ;;
  rr <- gen_ring c iv tt vec ;;
  (* the guarded kernel: the block vote on [gok] after the tile, then the stores or the exact fallback *)
  vt <- (match snd rr with
         | Some (gok, accs) =>
             vn <- tagq ;; vd <- tagq ;;
             th <- region (gen_epilogue c iv tt (Some accs)) ;;
             el <- region (gen_fallback c iv tt) ;;
             ret (Some (mk_vvote vn (vreg gok) (tc_nt c / 32) vd (AsyncBranchIf vd (snd th) (Some (snd el)))))
         | None => ret None
         end) ;;
  ret (mk_tloop (vreg tile) (vreg (i_bid iv)) (vreg (i_tiles iv)) (vreg (i_cgrid iv)) (mk_vtile (snd pre) zero (fst rr) vt)).

Definition gen_kernel (c : tcc) : M vkernel :=
  ini <- region (gen_init c) ;;
  let iv := fst ini in
  lv <- gen_tloop c iv true ;; ls <- gen_tloop c iv false ;;
  ret (mk_vkernel (snd ini) (vreg (i_vx iv)) lv ls).

Definition tc_kernel (c : tcc) : vkernel := fst (gen_kernel c (mk_gst (tc_first c) [])).

(** ** The checks *)
(** The two rings of [ns] stages and the vote bank (buffer 2, one slot: slot [2 ns]). *)
Definition tc_rs (c : tcc) : ring_spec :=
  mk_ring_spec [0] (tc_ns c) (fun b => if Nat.eqb b 2 then 1 else tc_ns c) (fun b => b * (tc_ns c)) 1 false (fun _ => false) (fun _ => 1).
Definition tc_threads (c : tcc) : role_id -> nat := fun _ => tc_nt c.
Definition tc_plan (c : tcc) : smem_plan :=
  mk_smem_plan ([mk_smem_region 0 0 (tc_sa_bytes c); mk_smem_region 1 ((tc_ns c) * tc_sa_bytes c) (tc_sb_bytes c)] ++
                (* the guarded kernel's vote bank: one word per warp, after the rings *)
                (if tc_guard c then [mk_smem_region 2 ((tc_ns c) * (tc_sa_bytes c + tc_sb_bytes c)) 32] else []))
    ((tc_ns c) * (tc_sa_bytes c + tc_sb_bytes c)) ((tc_ns c) * (tc_sa_bytes c + tc_sb_bytes c) + 1056).

(** The signature: the operands, the row count and depth, and the prelude's aligned base addresses. *)
Definition tc_sig (c : tcc) : list (string * string) :=
  [(vreg (tc_a c), tc_atext c); (vreg (tc_b c), tc_btext c); (vreg (tc_c c), tc_ctext c);
   (vreg (tc_rows c), "index"); (vreg (tc_count c), "index");
   (vreg (tc_pa c), "index"); (vreg (tc_pb c), "index"); (vreg (tc_pc c), "index")]%string ++
  (* the views the epilogue loads, other than the GEMM's own *)
  match tc_epi c with
  | Some e => map (fun v => (vreg (fst v), snd (snd v)))
      (filter (fun v => negb (existsb (Nat.eqb (fst v)) [tc_a c; tc_b c; tc_c c])) (te_views e))
  | None => []
  end ++
  (* the partials view P, if any *)
  match tc_part c with
  | Some tp => [(vreg (tp_p tp), tp_ptext tp)]
  | None => []
  end.

(** Every branch the term prints is on a block-uniform value: the alignment of the views, the row count and
    depth, and the tile index (the declared uniform conditions of the extension, docs/TRUST_BOUNDARY.md). *)
Definition tc_uc (c : tcc) (k : vkernel) : list string := stmt_branch_conds (vk_prog (tc_ns c) k).

Definition tc_gate (c : tcc) (k : vkernel) : bool :=
  vk_gate (tc_ns c) (tc_nt c) (tc_rs c) (tc_uc c k) (tc_sig c) (tc_plan c) k.

(** The role of the CTA's [tc_nt] threads, over the two rings and the vote bank. *)
Theorem tc_gate_one_role : forall c k, tc_gate c k = true ->
  forall bo tc, bridge_safe (ring_st0g (S (2 * tc_ns c)) (tc_nt c)) (solo (vk_trace (tc_ns c) (tc_nt c) bo tc k)) /\
    thread_settled (vk_trace (tc_ns c) (tc_nt c) bo tc k).
Proof. intros c k H. apply (vk_gate_one_role (tc_ns c) (tc_nt c) (tc_rs c) (tc_uc c k) (tc_sig c) (tc_plan c) k); [apply tc_ns_ge3|exact H]. Qed.

(** ** The printed body: the extension's preamble (with the initialisation's slot pointers), then the kernel *)
Definition tc_print_body (c : tcc) (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : vkernel) : string :=
  let hook := if tc_use_elem_gep c
              then ext_kernel_hook_elem rp rt (tc_rs c)
              else ext_kernel_hook rp rt (tc_rs c) in
  ext_preamble (tc_rs c) (tc_threads c) (tc_plan c) ind (ext_validator_prog (vk_prog (tc_ns c) k)) (vk_init k) ++
  print_vk hook (tc_ns c) ind k.
