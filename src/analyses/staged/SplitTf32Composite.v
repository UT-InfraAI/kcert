(** * The split-TF32 (3xTF32) GEMM composite term (KCert #1697, #1706 Wave 1 PR E)

    [sg_kernel cfg] builds the kernel of emit/SplitTf32GemmPrinter.v as a [tkernel] (AsyncTrailKernel.v): 256
    threads (eight warps, two along M and four along N), [BM x BN] tiles ([BM] in {128, 64}, [BN] in {128, 96, 64,
    32}), a row-major A (optionally batched rows), a row-major or transposed B (optionally batched slices), K
    windows of 16 positions through a two-stage cp.async ring with the legacy kernel's trailing-barrier schedule:

    - the prologue issues window 0;
    - window [w]: [if w + 1 < nw] issue window [w + 1] [else] the zero group, [wait_group 1], [gpu.barrier], the
      staged guard fold of the thread's own copied words, the two K steps (fragment words split in registers into
      [hi = (w + 0x1000) & 0xffffe000] and [lo = ((w - hi) + 0x1000) & 0xffffe000], three [mma.sync] per m16 x n8
      tile: [lo A * hi B], [hi A * lo B], [hi A * hi B]), [gpu.barrier];
    - [wait_group 0], the guard test, the tile-end [gpu.barrier].

    The term is the legacy kernel's schedule with these differences:
    - every shared address is a clamped line of a typed op at a slot of the ring, so the legacy stage arithmetic is
      gone; one copy op per operand carries the thread's chunks, one line each, and the 128-bit or 32-bit choice
      is one uniform branch per operand and group instead of one per chunk;
    - a chunk past an operand's chunks (BN = 96 or 32: the legacy kernel's predicated copy slots) copies no byte
      into a padding word of the stage (the [BN + 8] or 20-word rows), so every thread issues the same copies; the
      guard fold reads that zero-filled padding instead of selecting [+0];
    - the window loop's else branch stores one zero word into each slot of the next stage before its empty group
      (the free-oracle model needs a writer of every slot before its first read, AsyncTrailKernel.v);
    - an edge output pair stores as three flat per-thread branches;
    - the block vote is the flag-bank vote of AsyncVxKernel.v ([vote_stmt]) on its own one-slot buffer, after the
      tile-end barrier, so the tile has one barrier of the vote where the legacy kernel has two around its flags.

    After the tile-end barrier: the block vote on [gok = guard <u 2^56 << 1] (every staged word below [2^56]),
    then the epilogue or the exact fallback (every owned output by the declared chain of three [fma] over the split
    words of A and B, from global memory).

    Definitions only; the checks are [sg_gate] and the one-role theorem is [tk_gate_one_role]. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref LaunchContext EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncSchedBlock AsyncVxKernel AsyncRingTrail AsyncTrailKernel AsyncGenMonad.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** The configuration *)
Record sgc : Type := mk_sgc {
  sg_a : nat; sg_b : nat; sg_c : nat; sg_rows : nat; sg_count : nat;
  sg_aty : normalized_type; sg_bty : normalized_type; sg_cty : normalized_type;
  sg_atext : string; sg_btext : string; sg_ctext : string;
  sg_n : nat; sg_p : nat; sg_q : nat; sg_cap : nat; sg_grid : nat;
  sg_rb : nat; sg_sbb : nat;                (* batch rows and B slice words; [sg_rb = 0]: unbatched *)
  sg_ab : bool; sg_sab : nat;               (* batched A rows, [sg_sab] words per batch *)
  sg_bt : bool;                             (* a transposed B ([n][k] rows of [sg_q] words) *)
  sg_astatic : bool; sg_bstatic : bool; sg_cstatic : bool;
  sg_pa : nat; sg_pb : nat; sg_pc : nat;    (* the aligned base addresses of A, B, C (index), from the prelude *)
  sg_first : nat;
  sg_bm : nat; sg_bn : nat }.

Definition sg_ns : nat := 2.
Definition sg_nt : nat := 256.
Definition sg_mi (c : sgc) : nat := sg_bm c / 32.
Definition sg_nj (c : sgc) : nat := sg_bn c / 32.
Definition sg_tn (c : sgc) : nat := (sg_n c + sg_bn c - 1) / sg_bn c.
Definition sg_nacc (c : sgc) : nat := sg_mi c * sg_nj c * 4.

(** The stage of operand [b] (0: A, 1: B) as rows of [og_w] words, the first [og_d] of which are data: A
    [m][k] (20-word rows), B [n][k] (20) when transposed, else [k][n] ([BN + 8]). *)
Definition og_r (c : sgc) (b : nat) : nat := if Nat.eqb b 0 then sg_bm c else if sg_bt c then sg_bn c else 16.
Definition og_w (c : sgc) (b : nat) : nat := if Nat.eqb b 0 then 20 else if sg_bt c then 20 else sg_bn c + 8.
Definition og_d (c : sgc) (b : nat) : nat := if Nat.eqb b 0 then 16 else if sg_bt c then 16 else sg_bn c.
Definition og_ch (c : sgc) (b : nat) : nat := 4 * (if Nat.eqb b 0 then sg_bm c else sg_bn c).
Definition og_cpr (c : sgc) (b : nat) : nat := og_d c b / 4.
Definition og_nl (c : sgc) (b : nat) : nat := (og_ch c b + sg_nt - 1) / sg_nt.
Definition og_words (c : sgc) (b : nat) : nat := og_r c b * og_w c b.
Definition og_bytes (c : sgc) (b : nat) : nat := 4 * og_words c b.
(** Chunk [e]'s first word; line [i] holds the chunks [256 i ..], from word [og_start] to [og_end]. *)
Definition og_chunk_word (c : sgc) (b e : nat) : nat := (e / og_cpr c b) * og_w c b + 4 * (e mod og_cpr c b).
Definition og_start (c : sgc) (b i : nat) : nat := og_chunk_word c b (sg_nt * i).
Definition og_end (c : sgc) (b i : nat) : nat := if Nat.ltb (S i) (og_nl c b) then og_start c b (S i) else og_words c b.
Definition og_partial (c : sgc) (b i : nat) : bool := Nat.eqb (S i) (og_nl c b) && negb (Nat.eqb (og_ch c b mod sg_nt) 0).
(** The padding spots of a partial line: [og_spr] four-word spots per row, rows [og_rows0 ..] of the line. *)
Definition og_rows0 (c : sgc) (b i : nat) : nat := (sg_nt * i + og_cpr c b - 1) / og_cpr c b.
Definition og_spr (c : sgc) (b : nat) : nat := (og_w c b - og_d c b) / 4.
Definition og_nsp (c : sgc) (b i : nat) : nat := (og_r c b - og_rows0 c b i) * og_spr c b.

(** The fragment word offsets (words, within a stage) of A word [(i, h, q)] and B word [(j, q)] of K step [ks]. *)
Definition sg_a_const (c : sgc) (i h q ks : nat) : nat := (16 * i + 8 * h) * 20 + 8 * ks + 4 * q.
Definition sg_b_const (c : sgc) (j q ks : nat) : nat :=
  if sg_bt c then (8 * j) * 20 + 8 * ks + 4 * q else (8 * ks + 4 * q) * og_w c 1 + 8 * j.
Definition sg_a_max (c : sgc) : nat := sg_a_const c (sg_mi c - 1) 1 1 1.
Definition sg_b_max (c : sgc) : nat := sg_b_const c (sg_nj c - 1) 1 1.

(** ** The values computed once per CTA *)
Record sline : Type := mk_sline { sl_off : nat; (* i32 *) sl_q : nat; sl_cm : nat; sl_valid : option nat }.
Record siv : Type := mk_siv {
  s_c0 : nat; s_bid : nat; s_t : nat; s_g : nat; s_wm : nat; s_wn : nat;
  s_avec : nat; s_bvec : nat; s_cvec : nat; s_true : nat;
  s_fz : nat; s_whalf : nat; s_wkeep : nat; s_wzero : nat; s_wone : nat; s_cp16 : nat; s_cp4 : nat;
  s_tid : nat; s_wmag : nat; s_winf : nat; s_wnan : nat; s_wlim2 : nat;
  s_cgrid : nat; s_tiles : nat; s_nw : nat;
  s_al : list sline; s_bl : list sline; s_aoff : nat; s_boff : nat }.

Definition sg_align (p bytes : nat) (static : bool) (c0 : nat) : M nat :=
  r <- imm "arith.andi" p (bytes - 1) ;;
  if static then cmp Eq idx r c0 else cmp Ne idx c0 c0.

Definition subimm (a v : nat) : M nat := if Nat.eqb v 0 then ret a else imm "arith.subi" a v.
Definition addimm (a v : nat) : M nat := if Nat.eqb v 0 then ret a else imm "arith.addi" a v.

(** Line [i] of operand [b] of thread [tid]: chunk [ce = tid + 256 i], its row [q] and first data word [cm], and
    the byte offset of its destination in the line (a padding spot past the operand's chunks). *)
Definition gen_line (c : sgc) (tid : nat) (b i : nat) : M sline :=
  ce <- addimm tid (sg_nt * i) ;;
  q <- imm "arith.divui" ce (og_cpr c b) ;; m <- imm "arith.remui" ce (og_cpr c b) ;;
  cm <- imm "arith.muli" m 4 ;; qw <- imm "arith.muli" q (og_w c b) ;; dw <- ib "arith.addi" qw cm ;;
  dv <- (if og_partial c b i then
           valid <- cmpimm ULt ce (og_ch c b) ;;
           e2 <- imm "arith.subi" ce (og_ch c b) ;; sp <- imm "arith.remui" e2 (og_nsp c b i) ;;
           r0 <- imm "arith.divui" sp (og_spr c b) ;; dr <- addimm r0 (og_rows0 c b i) ;;
           s0 <- imm "arith.remui" sp (og_spr c b) ;; s4 <- imm "arith.muli" s0 4 ;;
           dc <- addimm s4 (og_d c b) ;; drw <- imm "arith.muli" dr (og_w c b) ;; dd <- ib "arith.addi" drw dc ;;
           d <- sel idx valid dw dd ;; ret (d, Some valid)
         else ret (dw, None)) ;;
  let '(d, valid) := dv in
  dl <- subimm d (og_start c b i) ;; db <- imm "arith.muli" dl 4 ;; off <- icast db i32t ;;
  ret (mk_sline off q cm valid).

Definition gen_init (c : sgc) : M siv :=
  c0 <- kidx 0 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
  wq <- imm "arith.divui" warp 4 ;; wr <- imm "arith.remui" warp 4 ;;
  wm <- imm "arith.muli" wq (sg_bm c / 2) ;; wn <- imm "arith.muli" wr (sg_bn c / 4) ;;
  avec <- sg_align (sg_pa c) 16 (sg_astatic c) c0 ;;
  bvec <- sg_align (sg_pb c) 16 (sg_bstatic c) c0 ;;
  cvec <- sg_align (sg_pc c) 8 (sg_cstatic c) c0 ;;
  tru <- cmp Eq idx c0 c0 ;;
  fz <- kf32z ;; whalf <- kconst i32t 4096 ;; wkeep <- kconst i32t (-8192) ;; wzero <- kconst i32t 0 ;;
  wone <- kconst i32t 1 ;; cp16 <- kconst i32t 16 ;; cp4 <- kconst i32t 4 ;; cgrid <- kidx (sg_grid c) ;;
  wmag <- kconst i32t 2147483647 ;; winf <- kconst i32t 2139095040 ;; wnan <- kconst i32t 2143289344 ;;
  wlim2 <- kconst i32t (-1224736768) ;;
  rows1 <- imm "arith.addi" (sg_rows c) (sg_bm c - 1) ;; trows <- imm "arith.divui" rows1 (sg_bm c) ;;
  tiles <- imm "arith.muli" trows (sg_tn c) ;;
  kp <- imm "arith.addi" (sg_count c) 15 ;; nw <- imm "arith.divui" kp 16 ;;
  let al := [] in let bl := [] in let aoff := 0 in let boff := 0 in
  ret (mk_siv c0 bid t g wm wn avec bvec cvec tru fz whalf wkeep wzero wone cp16 cp4 tid wmag winf wnan wlim2
         cgrid tiles nw al bl aoff boff).

(** The thread's copy lines and fragment offsets, computed in every tile (short live ranges). *)
Definition gen_lines (c : sgc) (iv : siv) : M siv :=
  let tid := s_tid iv in let wm := s_wm iv in let wn := s_wn iv in let g := s_g iv in let t := s_t iv in
  al <- mmap (gen_line c tid 0) (seq 0 (og_nl c 0)) ;;
  bl <- mmap (gen_line c tid 1) (seq 0 (og_nl c 1)) ;;
  wmg <- ib "arith.addi" wm g ;; am0 <- imm "arith.muli" wmg 20 ;; aw <- ib "arith.addi" am0 t ;;
  ab <- imm "arith.muli" aw 4 ;; aoff <- icast ab i32t ;;
  wng <- ib "arith.addi" wn g ;;
  bw <- (if sg_bt c then bn0 <- imm "arith.muli" wng 20 ;; ib "arith.addi" bn0 t
         else bk0 <- imm "arith.muli" t (og_w c 1) ;; ib "arith.addi" bk0 wng) ;;
  bb <- imm "arith.muli" bw 4 ;; boff <- icast bb i32t ;;
  ret (mk_siv (s_c0 iv) (s_bid iv) t g wm wn (s_avec iv) (s_bvec iv) (s_cvec iv) (s_true iv) (s_fz iv) (s_whalf iv)
         (s_wkeep iv) (s_wzero iv) (s_wone iv) (s_cp16 iv) (s_cp4 iv) tid (s_wmag iv) (s_winf iv) (s_wnan iv)
         (s_wlim2 iv) (s_cgrid iv) (s_tiles iv) (s_nw iv) al bl aoff boff).

(** ** The values of one tile *)
Record stile : Type := mk_stile { st_row0 : nat; st_rowb : nat; st_col0 : nat; st_colb : nat;
  st_agb : list nat; st_bgb : list nat; st_bbat : option nat }.

Definition gen_tile_pre (c : sgc) (iv : siv) (tile : nat) : M stile :=
  tr <- imm "arith.divui" tile (sg_tn c) ;; tcn <- imm "arith.remui" tile (sg_tn c) ;;
  row0 <- imm "arith.muli" tr (sg_bm c) ;; col0 <- imm "arith.muli" tcn (sg_bn c) ;;
  rowb <- imm "arith.minui" row0 (sg_cap c - sg_bm c) ;; colb <- imm "arith.minui" col0 (sg_n c - sg_bn c) ;;
  bbat <- (if Nat.eqb (sg_rb c) 0 then ret None
           else bq <- imm "arith.divui" rowb (sg_rb c) ;; x <- imm "arith.muli" bq (sg_sbb c) ;; ret (Some x)) ;;
  agb <- mmap (fun l =>
    arow <- ib "arith.addi" rowb (sl_q l) ;;
    ag0 <- (if sg_ab c then
              aq <- imm "arith.divui" arow (sg_rb c) ;; ar <- imm "arith.remui" arow (sg_rb c) ;;
              aqs <- imm "arith.muli" aq (sg_sab c) ;; arp <- imm "arith.muli" ar (sg_p c) ;; ib "arith.addi" aqs arp
            else imm "arith.muli" arow (sg_p c)) ;;
    ib "arith.addi" ag0 (sl_cm l)) (s_al iv) ;;
  bgb <- mmap (fun l =>
    b1 <- (if sg_bt c then
             bcn <- ib "arith.addi" colb (sl_q l) ;; bg0 <- imm "arith.muli" bcn (sg_q c) ;; ib "arith.addi" bg0 (sl_cm l)
           else bgk <- imm "arith.muli" (sl_q l) (sg_n c) ;; bg0 <- ib "arith.addi" colb (sl_cm l) ;; ib "arith.addi" bg0 bgk) ;;
    match bbat with Some x => ib "arith.addi" b1 x | None => ret b1 end) (s_bl iv) ;;
  ret (mk_stile row0 rowb col0 colb agb bgb bbat).

(** ** Copies of one window *)
Definition gptr (mref : nat) (mty : normalized_type) (mtext : string) (elem : nat) : M nat :=
  b <- imm "arith.muli" elem 4 ;; b64 <- icast b i64t ;; d <- fresh ;;
  emit (AsyncNvvm (NvvmGlobalPtr d mref mty mtext b64)) ;;; ret d.

(** The window's values of a line: its source element [g], the K position [k] of its first word, whether its words
    run along K, and whether the chunk is a chunk of the operand and its first K position below [kact]. *)
Definition line_src (c : sgc) (iv : siv) (b : nat) (k0 : nat) (l : sline) (gb : nat) : M (nat * nat * bool * nat) :=
  along_g <- (if Nat.eqb b 0 then g <- ib "arith.addi" gb k0 ;; k <- ib "arith.addi" k0 (sl_cm l) ;; ret (true, g, k)
              else if sg_bt c then g <- ib "arith.addi" gb k0 ;; k <- ib "arith.addi" k0 (sl_cm l) ;; ret (true, g, k)
              else kn <- imm "arith.muli" k0 (sg_n c) ;; g <- ib "arith.addi" gb kn ;; k <- ib "arith.addi" k0 (sl_q l) ;;
                   ret (false, g, k)) ;;
  let '(along, g, k) := along_g in
  inb <- cmp ULt idx k (sg_count c) ;;
  inn <- (match sl_valid l with Some v => bin "arith.andi" i1t v inb | None => ret inb end) ;;
  ret (g, k, along, inn).

(** A thread's byte offset in a stage: held in 32 bits across the tile, widened where an access uses it. *)
Definition off64 (o : nat) : M nat := op1 "arith.extui" i64t [(o, i32t)] [].

(** The 128-bit line: [min(4, kact - k)] words (along K) or all or none; no byte past the operand's chunks. *)
Definition vec_line (c : sgc) (iv : siv) (mref : nat) (mty : normalized_type) (mtext : string) (base span : nat)
    (l : sline) (src : nat * nat * bool * nat) : M cp_line :=
  let '(g, k, along, inn) := src in
  sz <- (if along then
           rem0 <- ib "arith.subi" (sg_count c) k ;; rem1 <- imm "arith.minui" rem0 4 ;;
           rem <- sel idx inn rem1 (s_c0 iv) ;; by4 <- imm "arith.muli" rem 4 ;; icast by4 i32t
         else sel i32t inn (s_cp16 iv) (s_wzero iv)) ;;
  sx <- sel idx inn g (s_c0 iv) ;; p <- gptr mref mty mtext sx ;; o <- off64 (sl_off l) ;;
  ret (mk_cp_line (vreg o) base span (vreg p) 16 (Some (vreg sz)) []).

(** The 32-bit line: four words, each four bytes or none. *)
Definition word_line (c : sgc) (iv : siv) (mref : nat) (mty : normalized_type) (mtext : string) (base span : nat)
    (l : sline) (src : nat * nat * bool * nat) : M cp_line :=
  let '(g, k, along, inn) := src in
  ws <- mmap (fun u =>
    inu <- (if along && negb (Nat.eqb u 0) then
              ku <- imm "arith.addi" k u ;; ib0 <- cmp ULt idx ku (sg_count c) ;;
              match sl_valid l with Some v => bin "arith.andi" i1t v ib0 | None => ret ib0 end
            else ret inn) ;;
    gu <- addimm g u ;; sx <- sel idx inu gu (s_c0 iv) ;; sz <- sel i32t inu (s_cp4 iv) (s_wzero iv) ;;
    p <- gptr mref mty mtext sx ;; ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
  o <- off64 (sl_off l) ;;
  ret (mk_cp_line (vreg o) base span ""%string 16 None ws).

(** The copy op of operand [b] into stage [st]: the 128-bit lines when the view's [vec] holds, else the 32-bit
    ones, one uniform branch. *)
Definition gen_op (c : sgc) (iv : siv) (b st : nat) (vec : nat) (srcs : list (sline * (nat * nat * bool * nat)))
    : M async_mlir_stmt :=
  let mref := if Nat.eqb b 0 then sg_a c else sg_b c in
  let mty := if Nat.eqb b 0 then sg_aty c else sg_bty c in
  let mtext := if Nat.eqb b 0 then sg_atext c else sg_btext c in
  let lines := combine (seq 0 (length srcs)) srcs in
  rv <- region (ls <- mmap (fun x => let '(i, (l, s)) := x in
                  vec_line c iv mref mty mtext (4 * og_start c b i) (4 * (og_end c b i - og_start c b i)) l s) lines ;;
                tg <- tagq ;; emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tg (mk_smem_slot_ref b st) ls "cg"))) ;;
  rw <- region (ls <- mmap (fun x => let '(i, (l, s)) := x in
                  word_line c iv mref mty mtext (4 * og_start c b i) (4 * (og_end c b i - og_start c b i)) l s) lines ;;
                tg <- tagq ;; emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tg (mk_smem_slot_ref b st) ls "ca"))) ;;
  ret (AsyncBranchIf (vreg vec) (snd rv) (Some (snd rw))).

Definition commit : async_mlir_stmt := AsyncNvvm NvvmCpAsyncCommitGroup.
Definition zero_group (wzero st : nat) : async_mlir_stmt :=
  AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 st) 4)
    (AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 st) 4) commit).

(** One commit group of window [win] into stage [st]: its register work, the two copy ops, the commit. *)
Definition gen_group (c : sgc) (iv : siv) (tt : stile) (win st : nat) : M async_mlir_stmt :=
  r <- region (
    k0 <- imm "arith.muli" win 16 ;;
    sa <- mmap (fun x => let '(l, gb) := x in s <- line_src c iv 0 k0 l gb ;; ret (l, s)) (combine (s_al iv) (st_agb tt)) ;;
    sb <- mmap (fun x => let '(l, gb) := x in s <- line_src c iv 1 k0 l gb ;; ret (l, s)) (combine (s_bl iv) (st_bgb tt)) ;;
    ret (sa, sb)) ;;
  let '((sa, sb), sc) := r in
  oa <- gen_op c iv 0 st (s_avec iv) sa ;; ob <- gen_op c iv 1 st (s_bvec iv) sb ;;
  ret (AsyncSeq sc (AsyncSeq (AsyncSeq oa ob) commit)).

(** ** The window's reads *)
Definition sload (b : nat) (off base span : nat) : M nat :=
  o <- off64 off ;; d <- fresh ;; tg <- tagq ;;
  emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref b 0) (mk_cp_line (vreg o) base span ""%string 4 None []))) ;;;
  ret d.

(** The guard fold: [max] of [w << 1] over the words the thread copied into stage 0 (a padding spot reads its
    zero), from [gin]. *)
Definition gen_guard (c : sgc) (iv : siv) (gin : nat) : M nat :=
  let ops := map (fun x => (0, x)) (combine (seq 0 (og_nl c 0)) (s_al iv)) ++
             map (fun x => (1, x)) (combine (seq 0 (og_nl c 1)) (s_bl iv)) in
  ws <- mmap (fun y => let '(b, (i, l)) := y in
    mmap (fun u =>
      let base := 4 * og_start c b i + 4 * u in
      w <- sload b (sl_off l) base (4 * (og_end c b i - og_start c b i) - 4 * u) ;;
      bin "arith.shli" i32t w (s_wone iv)) [0; 1; 2; 3]) ops ;;
  acc <- (fix go (xs : list nat) (a : nat) {struct xs} : M nat :=
            match xs with [] => ret a | x :: r => a' <- bin "arith.maxui" i32t a x ;; go r a' end) (concat ws) gin ;;
  ret acc.

(** A fragment word split in registers: [(hi, lo)]. *)
Definition split_word (iv : siv) (w : nat) : M (nat * nat) :=
  ha <- bin "arith.addi" i32t w (s_whalf iv) ;; h <- bin "arith.andi" i32t ha (s_wkeep iv) ;;
  xf <- op1 "arith.bitcast" f32t [(w, i32t)] [] ;; hf <- op1 "arith.bitcast" f32t [(h, i32t)] [] ;;
  df <- bin "arith.subf" f32t xf hf ;; d <- op1 "arith.bitcast" i32t [(df, f32t)] [] ;;
  la <- bin "arith.addi" i32t d (s_whalf iv) ;; lo <- bin "arith.andi" i32t la (s_wkeep iv) ;;
  ret (h, lo).

Definition mma (a b acc : list nat) : M (list nat) :=
  ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
  emit (AsyncNvvm (NvvmMmaSyncU tg ds a b acc "m = 16, n = 8, k = 8" "tf32")) ;;; ret ds.

(** K step [ks] from the accumulators [Y] (index [(NJ i + j) 4 + r]). *)
Definition gen_kstep (c : sgc) (iv : siv) (ks : nat) (Y : list nat) : M (list nat) :=
  let sa := og_bytes c 0 - 4 * sg_a_max c in
  let sb := og_bytes c 1 - 4 * sg_b_max c in
  A <- mmap (fun i => mmap (fun r =>
         w <- sload 0 (s_aoff iv) (4 * sg_a_const c i (r mod 2) (r / 2) ks) sa ;; split_word iv w) [0; 1; 2; 3])
       (seq 0 (sg_mi c)) ;;
  B <- mmap (fun j => mmap (fun q =>
         w <- sload 1 (s_boff iv) (4 * sg_b_const c j q ks) sb ;; split_word iv w) [0; 1]) (seq 0 (sg_nj c)) ;;
  outs <- mmap (fun i => mmap (fun j =>
    let ah := map fst (nth i A []) in let al := map snd (nth i A []) in
    let bh := map fst (nth j B []) in let bl := map snd (nth j B []) in
    let acc := map (fun r => nth ((sg_nj c * i + j) * 4 + r) Y 0) [0; 1; 2; 3] in
    s0 <- mma al bh acc ;; s1 <- mma ah bl s0 ;; mma ah bh s1) (seq 0 (sg_nj c))) (seq 0 (sg_mi c)) ;;
  ret (concat (concat outs)).

(** ** The stores of the owned outputs of the accumulators [acc] *)
Definition gen_epilogue (c : sgc) (iv : siv) (tt : stile) (acc : list nat) : M unit :=
  t2 <- imm "arith.muli" (s_t iv) 2 ;; wmg <- ib "arith.addi" (s_wm iv) (s_g iv) ;;
  mfor (sg_mi c) (fun i => mfor 2 (fun hh =>
    rl <- imm "arith.addi" wmg (16 * i + 8 * hh) ;; row <- ib "arith.addi" (st_rowb tt) rl ;;
    r0 <- cmp UGe idx row (st_row0 tt) ;; r1 <- cmp ULt idx row (sg_rows c) ;; rok <- bin "arith.andi" i1t r0 r1 ;;
    go <- imm "arith.muli" row (sg_n c) ;;
    mfor (sg_nj c) (fun j =>
      cl <- imm "arith.addi" (s_wn iv) (8 * j) ;; cl2 <- ib "arith.addi" cl t2 ;;
      col <- ib "arith.addi" (st_colb tt) cl2 ;; gi <- ib "arith.addi" go col ;;
      oks <- mmap (fun e =>
        ce <- addimm col e ;; cok <- cmp UGe idx ce (st_col0 tt) ;; bin "arith.andi" i1t rok cok) [0; 1] ;;
      let ok0 := nth 0 oks 0 in let ok1 := nth 1 oks 0 in
      let v0 := nth ((sg_nj c * i + j) * 4 + 2 * hh) acc 0 in
      let v1 := nth ((sg_nj c * i + j) * 4 + 2 * hh + 1) acc 0 in
      pair <- bin "arith.andi" i1t ok0 (s_cvec iv) ;; tg <- tagq ;;
      emit (AsyncLocalIf (vreg pair) (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1] (sg_c c) (sg_cty c) (sg_ctext c) gi 8))) ;;;
      np <- bin "arith.xori" i1t pair (s_true iv) ;;
      s0 <- bin "arith.andi" i1t np ok0 ;; s1 <- bin "arith.andi" i1t np ok1 ;;
      emit (AsyncLocalIf (vreg s0) (AsyncPrim (mkp "memref.store" [(v0, f32t); (sg_c c, sg_cty c); (gi, idx)] [] []))) ;;;
      st1 <- region (gi1 <- imm "arith.addi" gi 1 ;;
                     emit (AsyncPrim (mkp "memref.store" [(v1, f32t); (sg_c c, sg_cty c); (gi1, idx)] [] []))) ;;
      emit (AsyncLocalIf (vreg s1) (snd st1))))).

(** ** The exact fallback: the declared source chain of every owned output of the tile *)
(** [rna] of the word [w]: round to nearest (ties away) to the TF32 grid, a NaN kept a NaN. *)
Definition rna_full (iv : siv) (w : nat) : M nat :=
  m <- bin "arith.andi" i32t w (s_wmag iv) ;; n <- cmp UGt i32t m (s_winf iv) ;;
  a <- bin "arith.addi" i32t w (s_whalf iv) ;; k <- bin "arith.andi" i32t a (s_wkeep iv) ;;
  sv <- sel i32t n (s_wnan iv) k ;; op1 "arith.bitcast" f32t [(sv, i32t)] [].

(** The split of the loaded value [x]: [(hi, lo)] as f32. *)
Definition split_full (iv : siv) (x : nat) : M (nat * nat) :=
  b <- op1 "arith.bitcast" i32t [(x, f32t)] [] ;; hi <- rna_full iv b ;;
  d <- bin "arith.subf" f32t x hi ;; db <- op1 "arith.bitcast" i32t [(d, f32t)] [] ;; lo <- rna_full iv db ;;
  ret (hi, lo).

(** Every thread computes the outputs [tid + 256 i] of the tile it owns: the K chain of three [fma]. *)
Definition gen_fallback (c : sgc) (iv : siv) (tt : stile) : M unit :=
  fi <- fresh ;; up <- kidx (sg_bm c * sg_bn c / sg_nt) ;;
  body <- region (
    f256 <- imm "arith.muli" fi sg_nt ;; fe <- ib "arith.addi" (s_tid iv) f256 ;;
    frho <- imm "arith.divui" fe (sg_bn c) ;; fgam <- imm "arith.remui" fe (sg_bn c) ;;
    frow <- ib "arith.addi" (st_rowb tt) frho ;; fcol <- ib "arith.addi" (st_colb tt) fgam ;;
    fr0 <- cmp UGe idx frow (st_row0 tt) ;; fr1 <- cmp ULt idx frow (sg_rows c) ;; fc0 <- cmp UGe idx fcol (st_col0 tt) ;;
    fk1 <- bin "arith.andi" i1t fr0 fr1 ;; fok <- bin "arith.andi" i1t fk1 fc0 ;;
    inner <- region (
      fabase <- (if sg_ab c then
                   faq <- imm "arith.divui" frow (sg_rb c) ;; far <- imm "arith.remui" frow (sg_rb c) ;;
                   faqs <- imm "arith.muli" faq (sg_sab c) ;; farp <- imm "arith.muli" far (sg_p c) ;; ib "arith.addi" faqs farp
                 else imm "arith.muli" frow (sg_p c)) ;;
      fb0 <- (if sg_bt c then imm "arith.muli" fcol (sg_q c) else ret fcol) ;;
      fbbase <- (match st_bbat tt with Some x => ib "arith.addi" fb0 x | None => ret fb0 end) ;;
      fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
      kb <- region (
        fai <- ib "arith.addi" fabase fk ;;
        fbi <- (if sg_bt c then ib "arith.addi" fbbase fk
                else fbk <- imm "arith.muli" fk (sg_n c) ;; ib "arith.addi" fbbase fbk) ;;
        fav <- op1 "memref.load" f32t [(sg_a c, sg_aty c); (fai, idx)] [] ;;
        fbv <- op1 "memref.load" f32t [(sg_b c, sg_bty c); (fbi, idx)] [] ;;
        fa <- split_full iv fav ;; fb <- split_full iv fbv ;;
        t1 <- op1 "math.fma" f32t [(snd fa, f32t); (fst fb, f32t); (facc, f32t)] [] ;;
        t2 <- op1 "math.fma" f32t [(fst fa, f32t); (snd fb, f32t); (t1, f32t)] [] ;;
        op1 "math.fma" f32t [(fst fa, f32t); (fst fb, f32t); (t2, f32t)] []) ;;
      let '(fnx, kbody) := kb in
      emit (AsyncFor (vreg fk) "%c0" (vreg (sg_count c)) "%c1" [LaAcc facc (s_fz iv) fnx fsum f32t] kbody) ;;;
      fgo <- imm "arith.muli" frow (sg_n c) ;; fgi <- ib "arith.addi" fgo fcol ;;
      emit (AsyncPrim (mkp "memref.store" [(fsum, f32t); (sg_c c, sg_cty c); (fgi, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg fok) (snd inner))) ;;
  emit (AsyncFor (vreg fi) "%c0" (vreg up) "%c1" [] (snd body)).

(** ** The trail tile and the kernel *)
Definition mk_accs (inits : list nat) : M (list (nat * nat)) :=
  mmap (fun _ => a <- fresh ;; o <- fresh ;; ret (a, o)) inits.

Definition gen_trail (c : sgc) (iv : siv) (tt : stile) : M (trail_tile * (nat * list nat)) :=
  p0 <- region (gg <- gen_group c iv tt (s_c0 iv) 0 ;; emit gg) ;;
  w <- fresh ;;
  aa <- mk_accs (repeat (s_fz iv) (sg_nacc c)) ;; ga <- fresh ;; go <- fresh ;;
  g <- region (
    w1 <- imm "arith.addi" w 1 ;; wmore <- cmp ULt idx w1 (s_nw iv) ;;
    gg <- gen_group c iv tt w1 1 ;;
    emit (AsyncBranchIf (vreg wmore) gg (Some (zero_group (s_wzero iv) 1)))) ;;
  r <- region (
    gz <- gen_guard c iv ga ;;
    Y1 <- gen_kstep c iv 0 (map fst aa) ;; Y2 <- gen_kstep c iv 1 Y1 ;; ret (Y2, gz)) ;;
  let '((Y2, gz), rs) := r in
  let args := map (fun x => let '((a, o), n) := x in LaAcc a (s_fz iv) n o f32t) (combine aa Y2) ++
              [LaAcc ga (s_wzero iv) gz go i32t] in
  ep <- region (cmp ULt i32t go (s_wlim2 iv)) ;;
  ret (mk_trail [snd p0] (vreg w) (vreg (s_nw iv)) args (snd g) rs (snd ep), (fst ep, map snd aa)).

(** The block vote on the guard [gok] (every staged word of the tile below [2^56]), then the epilogue or the exact
    fallback. *)
Definition gen_vote (c : sgc) (iv : siv) (tt : stile) (gok : nat) (outs : list nat) : M vvote :=
  nm <- tagq ;; dst <- fresh ;;
  tl <- region (
    ep <- region (gen_epilogue c iv tt outs) ;; fb <- region (gen_fallback c iv tt) ;;
    emit (AsyncBranchIf (vreg dst) (snd ep) (Some (snd fb)))) ;;
  ret (mk_vvote nm (vreg gok) (sg_nt / 32) (vreg dst) (snd tl)).

Definition gen_kernel (c : sgc) : M tkernel :=
  ini <- region (gen_init c) ;;
  let iv := fst ini in
  tile <- fresh ;;
  pre <- region (iv' <- gen_lines c iv ;; st <- gen_tile_pre c iv' tile ;; ret (iv', st)) ;;
  let '((iv', st), pres) := pre in
  tr <- gen_trail c iv' st ;;
  let '(trail, (gok, outs)) := tr in
  v <- gen_vote c iv' st gok outs ;;
  ret (mk_tkernel (snd ini) (vreg tile) (vreg (s_bid iv)) (vreg (s_tiles iv)) (vreg (s_cgrid iv))
         (mk_ttile_s pres trail (Some v))).

Definition sg_kernel (c : sgc) : tkernel := fst (gen_kernel c (mk_gst (sg_first c) [])).

(** ** The checks *)
(** The two operand rings (buffers 0 and 1, [sg_ns] stages) and the vote bank (buffer 2, one slot: slot [2 sg_ns]). *)
Definition sg_rs : ring_spec :=
  mk_ring_spec [0] sg_ns (fun b => if Nat.ltb b 2 then sg_ns else 1) (fun b => b * sg_ns) 1 false (fun _ => false) (fun _ => 1).
Definition sg_threads : role_id -> nat := fun _ => sg_nt.
Definition sg_plan (c : sgc) : smem_plan :=
  mk_smem_plan [mk_smem_region 0 0 (og_bytes c 0); mk_smem_region 1 (sg_ns * og_bytes c 0) (og_bytes c 1);
                mk_smem_region 2 (sg_ns * (og_bytes c 0 + og_bytes c 1)) (4 * (sg_nt / 32))]
    (sg_ns * (og_bytes c 0 + og_bytes c 1) + 4 * (sg_nt / 32))
    (sg_ns * (og_bytes c 0 + og_bytes c 1) + 4 * (sg_nt / 32) + 1024).
Definition sg_sig (c : sgc) : list (string * string) :=
  [(vreg (sg_a c), sg_atext c); (vreg (sg_b c), sg_btext c); (vreg (sg_c c), sg_ctext c);
   (vreg (sg_rows c), "index"); (vreg (sg_count c), "index");
   (vreg (sg_pa c), "index"); (vreg (sg_pb c), "index"); (vreg (sg_pc c), "index")]%string.
Definition sg_uc (k : tkernel) : list string := stmt_branch_conds (tk_prog sg_ns k).

Definition sg_gate (c : sgc) (k : tkernel) : bool :=
  tk_gate sg_ns sg_nt sg_rs (sg_uc k) (sg_sig c) (sg_plan c) k.

(** The role of the 256 threads over the two rings and the vote bank. *)
Theorem sg_gate_one_role : forall c k, sg_gate c k = true ->
  forall bo tc, bridge_safe (ring_st0g (S (2 * sg_ns)) sg_nt) (solo (tk_trace sg_ns sg_nt bo tc k)) /\
    thread_settled (tk_trace sg_ns sg_nt bo tc k).
Proof. intros c k H. apply (tk_gate_one_role sg_ns sg_nt sg_rs (sg_uc k) (sg_sig c) (sg_plan c) k); [unfold sg_ns; auto|exact H]. Qed.

(** ** The printed body: the extension's preamble, then the kernel *)
Definition sg_print_body (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (c : sgc) (ind : string) (k : tkernel) : string :=
  ext_preamble sg_rs sg_threads (sg_plan c) ind (ext_validator_prog (tk_prog sg_ns k)) (tk_init k) ++
  print_tk (ext_kernel_hook rp rt sg_rs) sg_ns ind k.
