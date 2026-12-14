(** * Generalized TF32 convolution & Conv1d composite terms (#1697, #1706 Wave 2 Slice 2)

    1. [tgc_kernel cfg] builds the generalized 1D/2D/3D TF32 convolution kernel of
       emit/Tf32ConvPrinter.v (including guard-free, guarded with block vote + exact fallback,
       3-stage and 4-stage [tg_pipeb] rings, padded/unpadded, unit & non-unit stride/dilation,
       [splitb] interior/border uniform branch, [xshift] 16-byte alignment shift, [partialb],
       [multib], [weight_flipped], optional bias, direct-class [contraction.tf32_row_conv_epilogue],
       flag-gated prerounded/periodic, and 3-component [contraction.split_tf32_conv]) as a
       [vkernel] (AsyncVxKernel.v, [ns] in {3, 4}, [nt = 128]).
       - Eliminates the shared-memory offset/row table ([tg_tab]) via register arithmetic.
       - Eliminates shared-memory epilogue staging and [bar.warp.sync] via direct
         register-to-global stores (64-bit [vector<2xf32>] when adjacent columns are aligned,
         else scalar [memref.store]).
       - Proved one-role bridge-safe and settled via [tgc_gate_one_role] ([vk_gate_one_role]).

    2. [tcc1d_kernel cfg] builds the guarded Conv1d TF32 kernel of emit/Tf32MmaPrinter.v as a
       [tkernel] (AsyncTrailKernel.v, [ns = 2], [nt = 32 * warps]) with bank-conflict-free
       [q][c][g] B staging, direct register-to-global stores (zero [bar.warp.sync]), exact
       [i32] magnitude guard fold + [vvote] + exact fallback; proved via [tcc1d_gate_one_role]
       ([tk_gate_one_role]). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingOps FloatingConversions
  NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import Memref LaunchContext EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard
  AsyncKernelExt AsyncRingOneRole AsyncRingTrail AsyncSchedBlock AsyncVxKernel AsyncTrailKernel
  AsyncGenMonad Tf32RowConvComposite.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** ** Shared helpers *)
Definition tg_addimm (a v : nat) : M nat := if Nat.eqb v 0 then ret a else imm "arith.addi" a v.
Definition tg_subimm (a v : nat) : M nat := if Nat.eqb v 0 then ret a else imm "arith.subi" a v.
Definition tg_mulimm (a v : nat) : M nat := if Nat.eqb v 1 then ret a else imm "arith.muli" a v.

Definition tg_k32 (v : nat) : M nat := kconst i32t (Z.of_N (nvvm_bin v v)).
Definition tg_k64 (v : nat) : M nat := kconst i64t (Z.of_N (nvvm_bin v v)).
Definition tg_i32b (name : string) (a b : nat) : M nat := bin name i32t a b.
Definition tg_i32imm (name : string) (a v : nat) : M nat := c <- tg_k32 v ;; tg_i32b name a c.
Definition tg_i32add (a v : nat) : M nat := if Nat.eqb v 0 then ret a else tg_i32imm "arith.addi" a v.
Definition tg_i32sub (a v : nat) : M nat := if Nat.eqb v 0 then ret a else tg_i32imm "arith.subi" a v.
Definition tg_i32mul (a v : nat) : M nat := if Nat.eqb v 1 then ret a else tg_i32imm "arith.muli" a v.
Definition tg_cmp32imm (p : integer_predicate) (a v : nat) : M nat := c <- tg_k32 v ;; cmp p i32t a c.
Definition tg_ext64 (a : nat) : M nat := op1 "arith.extui" i64t [(a, i32t)] [].
Definition tg_i32_idx (a : nat) : M nat := op1 "arith.index_cast" idx [(a, i32t)] [].

Definition tg_gptr (mref : nat) (mty : normalized_type) (mtext : string) (elem : nat) : M nat :=
  e64 <- icast elem i64t ;; d <- fresh ;;
  emit (AsyncNvvm (NvvmGlobalPtr d mref mty mtext e64)) ;;; ret d.

Definition tg_gptr32 (mref : nat) (mty : normalized_type) (mtext : string) (elem32 : nat) : M nat :=
  e64 <- tg_ext64 elem32 ;; d <- fresh ;;
  emit (AsyncNvvm (NvvmGlobalPtr d mref mty mtext e64)) ;;; ret d.

Definition tg_swz (m ch : nat) : M nat :=
  s <- imm "arith.shrui" m 1 ;; a <- imm "arith.andi" s 3 ;;
  x <- ib "arith.xori" ch a ;; m4 <- imm "arith.muli" m 4 ;; ib "arith.addi" m4 x.

(** [i32] guard class matching [Tf32ConvPrinter.tg_class] / [tc_okb]:
    [s = d << 1]; subnormal iff [(s - 1) <u 0x00ffffff], mapped to [0xfffffffe]. *)
Definition tg_guard_cls (wone wsub2 wbig2 d : nat) : M nat :=
  s <- bin "arith.shli" i32t d wone ;;
  dm <- bin "arith.subi" i32t s wone ;;
  u <- cmp ULt i32t dm wsub2 ;;
  sel i32t u wbig2 s.

Fixpoint tg_maxui_pairs (vals : list nat) : M (list nat) :=
  match vals with
  | a :: b :: r => t <- bin "arith.maxui" i32t a b ;; rest <- tg_maxui_pairs r ;; ret (t :: rest)
  | l => ret l
  end.

Fixpoint tg_maxui_tree (fuel : nat) (vals : list nat) : M nat :=
  match fuel with
  | 0 => ret (hd 0 vals)
  | S f => match vals with [a] => ret a | _ => n <- tg_maxui_pairs vals ;; tg_maxui_tree f n end
  end.

Definition tg_guard_fold (wone wsub2 wbig2 : nat) (raws : list nat) (gin : nat) : M nat :=
  match raws with
  | [] => ret gin
  | _ => cs <- mmap (tg_guard_cls wone wsub2 wbig2) raws ;; top <- tg_maxui_tree 8 cs ;; bin "arith.maxui" i32t gin top
  end.

(** Predicate-free running [(maxui (d<<1), minui ((d<<1)-1))] guard fold:
    exact equivalence to [Tf32ConvPrinter.tg_class] / [tc_okb] using 2 live registers and zero [ISETP]/[SEL]. *)
Fixpoint tg_guard_fold_mm (wone : nat) (ws : list nat) (gmax gmin : nat) : M (nat * nat) :=
  match ws with
  | [] => ret (gmax, gmin)
  | d :: rest =>
      s <- bin "arith.addi" i32t d d ;;
      sm <- bin "arith.subi" i32t s wone ;;
      mx <- bin "arith.maxui" i32t gmax s ;;
      mn <- bin "arith.minui" i32t gmin sm ;;
      tg_guard_fold_mm wone rest mx mn
  end.

Fixpoint mfold_map {A B S : Type} (f : S -> A -> M (B * S)) (s : S) (xs : list A) : M (list B * S) :=
  match xs with
  | [] => ret ([], s)
  | x :: r => p <- f s x ;; q <- mfold_map f (snd p) r ;; ret (fst p :: fst q, snd q)
  end.

(** Full [tf32-rna/v1] rounding for the exact fallback. *)
Definition tg_rna_full (wmag winf whalf wkeep wnan w : nat) : M nat :=
  mg <- bin "arith.andi" i32t w wmag ;;
  n <- cmp UGt i32t mg winf ;;
  a <- bin "arith.addi" i32t w whalf ;;
  k <- bin "arith.andi" i32t a wkeep ;;
  s <- sel i32t n wnan k ;;
  op1 "arith.bitcast" f32t [(s, i32t)] [].

(** ============================================================================ *)
(** ** Part 1: Generalized 1D/2D/3D TF32 Convolution Composite ([tgc_kernel])    *)
(** ============================================================================ *)

Record tgc : Type := mk_tgc {
  gc_x : nat; gc_w : nat; gc_o : nat; gc_rows : nat;
  gc_xty : normalized_type; gc_wty : normalized_type; gc_oty : normalized_type;
  gc_xtext : string; gc_wtext : string; gc_otext : string;
  gc_bias : option (nat * normalized_type * string);
  gc_px : nat; gc_pw : nat; gc_po : nat;       (* aligned base addresses (index), from prelude *)
  gc_first : nat;
  gc_oc : nat; gc_ic : nat;
  gc_depth : nat; gc_height : nat; gc_width : nat;
  gc_kd : nat; gc_kh : nat; gc_kw : nat;
  gc_sd : nat; gc_sh : nat; gc_sw : nat;
  gc_dd : nat; gc_dh : nat; gc_dw : nat;
  gc_pd : nat; gc_ph : nat; gc_pw_pad : nat;
  gc_out_d : nat; gc_out_h : nat; gc_out_w : nat;
  gc_mblock : nat; gc_mblocks : nat;
  gc_slots : nat; gc_cols : nat; gc_trows : nat;
  gc_grid : nat;
  gc_flipped : bool;
  gc_guard : bool;                             (* true -> guarded (vote + exact fallback) *)
  gc_flagged : option (nat * nat);             (* Some (flag_x, flag_w) -> flag-gated prerounded *)
  gc_three : bool;                             (* true -> 3-component split TF32 MMA *)
  gc_epi : option trc_epilogue }.              (* Some e -> direct-class scalar epilogue *)

Definition tgc_nt : nat := 128.
Definition tgc_ceil (a b : nat) : nat := (a + b - 1) / b.
Definition tgc_taps (c : tgc) : nat := gc_kd c * gc_kh c * gc_kw c.
Definition tgc_terms (c : tgc) : nat := gc_ic c * tgc_taps c.
Definition tgc_plane (c : tgc) : nat := gc_depth c * gc_height c * gc_width c.
Definition tgc_hw (c : tgc) : nat := gc_height c * gc_width c.
Definition tgc_out_hw (c : tgc) : nat := gc_out_h c * gc_out_w c.
Definition tgc_out_plane (c : tgc) : nat := gc_out_d c * tgc_out_hw c.
Definition tgc_rows_tab (c : tgc) : nat := gc_ic c * gc_kd c * gc_kh c.
Definition tgc_steps (c : tgc) : nat := (tgc_terms c + 7) / 8.
Definition tgc_chunks (c : tgc) : nat := tgc_ceil (tgc_steps c) 2.
Definition tgc_ks_last (c : tgc) : nat := tgc_steps c - 2 * (tgc_chunks c - 1).
Definition tgc_has_bias (c : tgc) : bool := match gc_bias c with Some _ => true | None => false end.
Definition tgc_has_flag (c : tgc) : bool := match gc_flagged c with Some _ => true | None => false end.
Definition tgc_needs_vote (c : tgc) : bool := gc_guard c || tgc_has_flag c.

Definition tgc_partialb (c : tgc) : bool := negb (Nat.eqb (gc_oc c mod 16) 0).
Definition tgc_multib (c : tgc) : bool := Nat.ltb 1 (gc_mblocks c).
Definition tgc_warps_n (c : tgc) : nat := if Nat.leb (gc_mblock c) 64 then 4 else 2.
Definition tgc_warps_m (c : tgc) : nat := 4 / tgc_warps_n c.
Definition tgc_wm (c : tgc) : nat := gc_mblock c / tgc_warps_m c.
Definition tgc_mt (c : tgc) : nat := tgc_wm c / 16.
Definition tgc_wn (c : tgc) : nat := gc_slots c / tgc_warps_n c.
Definition tgc_ntl (c : tgc) : nat := tgc_wn c / 8.

Definition tgc_paddedb (c : tgc) : bool :=
  negb (Nat.eqb (gc_pd c) 0 && Nat.eqb (gc_ph c) 0 && Nat.eqb (gc_pw_pad c) 0).
Definition tgc_affineb (c : tgc) : bool :=
  negb (Nat.eqb (gc_sd c) 1 && Nat.eqb (gc_sh c) 1 && Nat.eqb (gc_sw c) 1 &&
        Nat.eqb (gc_dd c) 1 && Nat.eqb (gc_dh c) 1 && Nat.eqb (gc_dw c) 1) || tgc_paddedb c.
Definition tgc_splitb (c : tgc) : bool :=
  negb (gc_flipped c) && tgc_paddedb c &&
  Nat.eqb (gc_sd c) 1 && Nat.eqb (gc_sh c) 1 && Nat.eqb (gc_sw c) 1 &&
  Nat.eqb (gc_dd c) 1 && Nat.eqb (gc_dh c) 1 && Nat.eqb (gc_dw c) 1.
Definition tgc_xalignb (c : tgc) : bool :=
  (gc_flipped c || tgc_splitb c) && tgc_paddedb c &&
  Nat.eqb (gc_width c mod 4) 0 && negb (Nat.eqb (gc_pw_pad c mod 4) 0).
Definition tgc_xshift (c : tgc) : nat := if tgc_xalignb c then 4 - gc_pw_pad c mod 4 else 0.
Definition tgc_tail_span (c : tgc) : nat := (gc_kw c - 1) * gc_dw c + 1.
Definition tgc_span (c : tgc) : nat := (gc_cols c - 1) * gc_sw c + tgc_tail_span c + tgc_xshift c.
Definition tgc_cs (c : tgc) : nat := tgc_ceil (tgc_span c) 4 * 4.
Definition tgc_rs0 (c : tgc) : nat := gc_trows c * tgc_cs c.
Definition tgc_rstride (c : tgc) : nat :=
  let target := if Nat.eqb (gc_kw c) 1 then 8 else 16 in
  tgc_rs0 c + (target + 32 - tgc_rs0 c mod 32) mod 32.
Definition tgc_srows (c : tgc) : nat :=
  (gc_kw c - Nat.gcd (gc_kw c) 16 + 15) / gc_kw c + 1.
Definition tgc_bvec (c : tgc) : nat := tgc_ceil (tgc_srows c * tgc_rstride c) 4.
Definition tgc_bvp (c : tgc) : nat := tgc_ceil (tgc_bvec c) tgc_nt.
Definition tgc_avec (c : tgc) : nat := gc_mblock c * 4.
Definition tgc_avp (c : tgc) : nat := tgc_ceil (tgc_avec c) tgc_nt.
Definition tgc_flip_rows (c : tgc) : nat := gc_mblock c / 8.

Definition tgc_owt (c : tgc) : nat := tgc_ceil (gc_out_w c) (gc_cols c).
Definition tgc_oht (c : tgc) : nat := tgc_ceil (gc_out_h c) (gc_trows c).
Definition tgc_pt (c : tgc) : nat := gc_out_d c * tgc_oht c * tgc_owt c.

Definition tgc_xstatic (c : tgc) : bool :=
  Nat.eqb (gc_width c mod 4) 0 && Nat.eqb ((gc_pw_pad c + tgc_xshift c) mod 4) 0 &&
  (Nat.eqb ((gc_cols c * gc_sw c) mod 4) 0 || Nat.eqb (tgc_owt c) 1).
Definition tgc_wstatic (c : tgc) : bool := Nat.eqb (tgc_terms c mod 4) 0 && negb (gc_flipped c).

Definition tgc_pad_offset (c : tgc) : nat :=
  gc_pd c * tgc_hw c + gc_ph c * gc_width c + gc_pw_pad c.
Definition tgc_interior_d (c : tgc) : nat := gc_pd c + gc_depth c + 1 - gc_kd c.
Definition tgc_interior_h (c : tgc) : nat := gc_ph c + gc_height c + 2 - gc_kh c - gc_trows c.

Definition tgc_pipeb (c : tgc) : bool :=
  tgc_splitb c && negb (tgc_has_bias c) && negb (gc_three c) &&
  Nat.ltb 64 (gc_mblock c) && Nat.leb 1024 (tgc_terms c).
Definition tgc_sa_bytes (c : tgc) : nat := tgc_avp c * 2048.
Definition tgc_sb_bytes (c : tgc) : nat := tgc_bvp c * 2048.
Definition tgc_pair_vec (c : tgc) : bool :=
  Nat.eqb (gc_out_w c mod 2) 0 && Nat.eqb (gc_cols c mod 2) 0.
Definition tgc_os_pair32_single (c : tgc) : bool :=
  tgc_pair_vec c &&
  (Nat.eqb (tgc_ntl c) 8 || (Nat.eqb (tgc_ntl c) 4 && Nat.ltb (tgc_sa_bytes c) 4096)) &&
  Nat.leb (tgc_ntl c * 1024) (tgc_sb_bytes c).
Definition tgc_os_pair32_split (c : tgc) : bool := false.
Definition tgc_os_pair32 (c : tgc) : bool :=
  tgc_os_pair32_single c || tgc_os_pair32_split c.
Definition tgc_ostage_base (c : tgc) : bool :=
  Nat.eqb (gc_trows c) 1 && negb (tgc_needs_vote c) &&
  match gc_epi c with None => true | Some _ => false end &&
  Nat.leb 4 (tgc_chunks c) &&
  Nat.leb 4096 (tgc_out_plane c) &&
  (tgc_os_pair32 c ||
   (Nat.eqb (tgc_ntl c mod 4) 0 && Nat.ltb 0 (tgc_ntl c) && Nat.leb (tgc_ntl c) 8 &&
    Nat.leb 4096 (tgc_sa_bytes c) && (Nat.leb (tgc_ntl c) 4 || Nat.leb 4096 (tgc_sb_bytes c)))).
Definition tgc_ns (c : tgc) : nat :=
  if tgc_pipeb c ||
     (Nat.leb 4 (tgc_chunks c) &&
      (Nat.leb (4 * (tgc_sa_bytes c + tgc_sb_bytes c) + 1088) 49152 ||
       (Nat.eqb (tgc_mt c) 4 && tgc_ostage_base c &&
        Nat.leb (4 * (tgc_sa_bytes c + tgc_sb_bytes c) + 1088) 65536)))
  then 4 else 3.
Lemma tgc_ns_ge3 : forall c, 3 <= tgc_ns c.
Proof. intros c; unfold tgc_ns; destruct (_ || _); lia. Qed.

Definition tgc_nacc (c : tgc) : nat := tgc_mt c * tgc_ntl c * 4.
Definition tgc_nfa (c : tgc) : nat := tgc_mt c * 4.
Definition tgc_nfb (c : tgc) : nat := tgc_ntl c * 2.
Definition tgc_nfrag (c : tgc) : nat := tgc_nfa c + tgc_nfb c.
Definition tgc_koff_period (c : tgc) : nat := gc_kw c / Nat.gcd (gc_kw c) 16.
Definition tgc_ub_steady (c : tgc) : nat := tgc_chunks c - (tgc_ns c - 1).
Definition tgc_ub_steady_n (c : tgc) : nat := (tgc_ub_steady c / tgc_ns c) * tgc_ns c.
Definition tgc_b_j_off (c : tgc) (j : nat) : nat :=
  if Nat.eqb (gc_trows c) 1 then 8 * j * gc_sw c * 4
  else (((8 * j) / gc_cols c) * tgc_cs c + ((8 * j) mod gc_cols c) * gc_sw c) * 4.
Definition tgc_b_j_max (c : tgc) : nat :=
  fold_right Nat.max 0 (map (tgc_b_j_off c) (seq 0 (tgc_ntl c))).
Definition tgc_b_static_j (c : tgc) : bool :=
  Nat.leb (tgc_b_j_max c + 4) (tgc_sb_bytes c) &&
  (Nat.eqb (gc_trows c) 1 ||
   (Nat.leb 8 (gc_cols c) && Nat.eqb (gc_cols c mod 8) 0 &&
    Nat.leb (gc_slots c) (gc_trows c * gc_cols c) &&
    (Nat.eqb (gc_cols c mod tgc_wn c) 0 || Nat.eqb (tgc_wn c mod gc_cols c) 0))).
Definition tgc_x_i32 (c : tgc) : bool :=
  (negb (tgc_xstatic c) || Nat.leb (gc_mblock c) 64) &&
  match gc_xty c with
  | NormalizedFloatingMemref Binary32 GlobalSpace [Some sz] NormalizedIdentity =>
      Z.leb 0%Z sz && Z.ltb sz 2147483648%Z
  | _ => false
  end.
Definition tgc_use_bmask (c : tgc) : bool :=
  negb (tgc_xstatic c) && Nat.leb (tgc_bvp c) 7 &&
  Nat.eqb (gc_kw c) 1 && Nat.leb 48 (gc_mblock c).
Definition tgc_use_segn (c : tgc) : bool :=
  Nat.eqb (tgc_ns c) 3 && negb (tgc_needs_vote c) && Nat.leb 12 (tgc_chunks c) &&
  tgc_b_static_j c && tgc_xstatic c.
Definition tgc_use_koffs (c : tgc) : bool :=
  Nat.eqb (tgc_koff_period c) 1 || (Nat.ltb 64 (gc_mblock c) && Nat.leb (tgc_koff_period c) 4).
Definition tgc_use_prefetch (c : tgc) : bool := tgc_pipeb c && tgc_b_static_j c.
Definition tgc_lean_guard (c : tgc) : bool :=
  Nat.eqb (tgc_warps_m c) 2 && Nat.eqb (tgc_warps_n c) 2.
Definition tgc_lean_guard_1x4 (c : tgc) : bool :=
  Nat.eqb (tgc_warps_m c) 1 && Nat.eqb (tgc_warps_n c) 4.
Definition tgc_os_band (c : tgc) : nat :=
  if Nat.leb 4224 (tgc_sa_bytes c) && (Nat.leb (tgc_ntl c) 4 || Nat.leb 4224 (tgc_sb_bytes c))
  then 528 else 512.
Definition tgc_use_ostage (c : tgc) : bool :=
  tgc_ostage_base c && Nat.leb (tgc_mt c) (tgc_ns c).

(** ** Values computed once per CTA *)
Record ginit : Type := mk_ginit {
  gi_c0 : nat; gi_tid : nat; gi_bid : nat;
  gi_t : nat; gi_t32 : nat; gi_g : nat; gi_wmr : nat; gi_wnr : nat;
  gi_gra : nat; gi_wn0 : nat; gi_wn1 : nat;
  gi_xvec : nat; gi_wvec : nat; gi_xwvec : nat; gi_vkcond : nat;
  gi_o8 : nat; gi_tru : nat; gi_fls : nat;
  gi_fz : nat; gi_whalf : nat; gi_wkeep : nat; gi_wzero : nat; gi_wmask : nat;
  gi_wone : nat; gi_wsub2 : nat; gi_wbig2 : nat; gi_wlim2 : nat;
  gi_wmag : nat; gi_winf : nat; gi_wnan : nat;
  gi_cp16 : nat; gi_cp4 : nat;
  gi_cgrid : nat; gi_tiles : nat;
  gi_cns : nat; gi_ub_steady_n : nat; gi_ub_drain : nat; gi_ub_pref : nat;
  gi_acdo : nat;                               (* direct A copy byte offset inside 2048B line (i64) *)
  gi_bcdo : nat;                               (* B copy byte offset inside 2048B line (i64): tid * 16 *)
  gi_awo : list nat;                           (* per-avp base weight offset arow*terms + acol*4 *)
  gi_ak4_32 : list nat;                        (* per-avp acol*4 (i32) *)
  gi_arok : list nat;                          (* per-avp arow < oc (only when partialb) *)
  gi_alive : list nat;                         (* per-avp ae < avec *)
  gi_flip_xzc : nat; gi_flip_xzg : nat; gi_flip_xzd : nat; (* flipped layout constants *)
  gi_bsrow32 : list nat; gi_br : list nat; gi_bc32 : list nat;
  gi_bact : list nat; gi_bok : list nat; gi_brc32 : list nat;
  gi_ab : list nat;                            (* ldmatrix byte offsets (i64) for ks = 0, 1 *)
  gi_coff32 : list nat;                        (* per-ntl B column offsets (words, i32) *)
  gi_koffs : list (list (nat * nat)) }.        (* precomputed (ko0_32, ko1_32) per (r mod P, ks) when P <= 4 *)

Definition gen_ginit (c : tgc) : M ginit :=
  c0 <- kidx 0 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  lane <- imm "arith.remui" tid 32 ;; warp <- imm "arith.divui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
  t32 <- icast t i32t ;;
  wm <- imm "arith.divui" warp (tgc_warps_n c) ;;
  wn <- imm "arith.remui" warp (tgc_warps_n c) ;;
  gra <- (if tgc_lean_guard c then cmp Eq idx wn wm else ret c0) ;;
  wn0 <- (if tgc_lean_guard_1x4 c then r <- imm "arith.andi" wn 1 ;; cmp Eq idx r c0 else ret c0) ;;
  wn1 <- (if tgc_lean_guard_1x4 c then r <- imm "arith.andi" wn 2 ;; cmp Eq idx r c0 else ret c0) ;;
  wmr <- imm "arith.muli" wm (tgc_wm c) ;;
  wnr <- imm "arith.muli" wn (tgc_wn c) ;;
  tru <- cmp Eq idx c0 c0 ;; fls <- cmp Ne idx c0 c0 ;;
  xvec <- (if tgc_xstatic c then r <- imm "arith.andi" (gc_px c) 15 ;; cmp Eq idx r c0 else ret tru) ;;
  wvec <- (if tgc_wstatic c then r <- imm "arith.andi" (gc_pw c) 15 ;; cmp Eq idx r c0 else ret tru) ;;
  xwvec <- (if tgc_xstatic c && tgc_wstatic c then bin "arith.andi" i1t xvec wvec
            else if tgc_xstatic c then ret xvec
            else if tgc_wstatic c then ret wvec
            else ret tru) ;;
  vkcond <- (match gc_flagged c with
             | Some (fx, fw) =>
                 ifx <- kidx fx ;; ifw <- kidx fw ;;
                 fone <- kconst i32t 1065353216 ;;
                 xf <- op1 "memref.load" f32t [(gc_x c, gc_xty c); (ifx, idx)] [] ;;
                 wf <- op1 "memref.load" f32t [(gc_w c, gc_wty c); (ifw, idx)] [] ;;
                 xb <- op1 "arith.bitcast" i32t [(xf, f32t)] [] ;;
                 wb <- op1 "arith.bitcast" i32t [(wf, f32t)] [] ;;
                 px <- cmp Eq i32t xb fone ;; pw <- cmp Eq i32t wb fone ;;
                 pfast <- bin "arith.andi" i1t px pw ;;
                 if tgc_xstatic c || tgc_wstatic c then bin "arith.andi" i1t pfast xwvec else ret pfast
             | None => ret xwvec
             end) ;;
  ores8 <- imm "arith.andi" (gc_po c) 7 ;; o8 <- cmp Eq idx ores8 c0 ;;
  fz <- kf32z ;;
  whalf <- kconst i32t 4096 ;; wkeep <- kconst i32t (-8192) ;; wzero <- kconst i32t 0 ;; wmask <- kconst i32t (-1) ;;
  wone <- kconst i32t 1 ;; wsub2 <- kconst i32t 16777215 ;; wbig2 <- kconst i32t (-2) ;;
  wlim2 <- kconst i32t (-1224736768) ;;
  wmag <- kconst i32t 2147483647 ;; winf <- kconst i32t 2139095040 ;; wnan <- kconst i32t 2143289344 ;;
  cp16 <- kconst i32t 16 ;; cp4 <- kconst i32t 4 ;;
  cgrid <- kidx (gc_grid c) ;;
  (* tile count *)
  rows1 <- imm "arith.addi" (gc_rows c) (gc_oc c - 1) ;;
  batches <- imm "arith.divui" rows1 (gc_oc c) ;;
  tiles0 <- imm "arith.muli" batches (tgc_pt c) ;;
  tiles <- (if tgc_multib c then imm "arith.muli" tiles0 (gc_mblocks c) else ret tiles0) ;;
  cns <- kidx (tgc_ns c) ;;
  ub_steady_n <- kidx (tgc_ub_steady_n c) ;;
  ub_drain <- kidx (if Nat.eqb (tgc_ks_last c) 2 then tgc_chunks c else tgc_chunks c - 1) ;;
  ub_pref <- kidx (tgc_chunks c - 1) ;;
  (* direct A copy offsets: crow = tid / 4 (0..31), ccol = tid mod 4 *)
  crow0 <- imm "arith.divui" tid 4 ;; ccol0 <- imm "arith.remui" tid 4 ;;
  cu0 <- tg_swz crow0 ccol0 ;; acdi <- imm "arith.muli" cu0 16 ;; acdo <- icast acdi i64t ;;
  bcdi <- imm "arith.muli" tid 16 ;; bcdo <- icast bcdi i64t ;;
  (* per-avp direct A metadata *)
  a_meta <- (if gc_flipped c then ret []
             else mmap (fun i =>
               ae <- tg_addimm tid (i * tgc_nt) ;;
               alive <- cmpimm ULt ae (tgc_avec c) ;;
               arow <- imm "arith.divui" ae 4 ;; acol <- imm "arith.remui" ae 4 ;;
               arok <- (if tgc_partialb c then cmpimm ULt arow (gc_oc c) else ret tru) ;;
               ak4 <- imm "arith.muli" acol 4 ;;
               ak4_32 <- icast ak4 i32t ;;
               awr <- imm "arith.muli" arow (tgc_terms c) ;;
               awo <- ib "arith.addi" awr ak4 ;;
               ret (awo, ak4_32, arok, alive)) (seq 0 (tgc_avp c))) ;;
  let awo := map (fun x => fst (fst (fst x))) a_meta in
  let ak4_32 := map (fun x => snd (fst (fst x))) a_meta in
  let arok := map (fun x => snd (fst x)) a_meta in
  let alive := map snd a_meta in
  (* flipped A metadata *)
  flp <- (if gc_flipped c then
            xzc <- imm "arith.remui" tid 16 ;; xzg <- imm "arith.divui" tid 16 ;;
            xzq <- imm "arith.divui" xzc 4 ;; xzr <- imm "arith.remui" xzc 4 ;;
            xzu <- tg_swz xzg xzq ;; xzm <- imm "arith.muli" xzu 4 ;;
            xzdw <- ib "arith.addi" xzm xzr ;; xzdb <- imm "arith.muli" xzdw 4 ;;
            xzd <- icast xzdb i64t ;;
            ret (xzc, xzg, xzd)
          else ret (c0, c0, acdo)) ;;
  let '(flip_xzc, flip_xzg, flip_xzd) := flp in
  (* per-bvp B metadata *)
  b_meta <- mmap (fun i =>
    be <- tg_addimm tid (i * tgc_nt) ;;
    bact <- cmpimm ULt be (tgc_bvec c) ;;
    bwi <- imm "arith.muli" be 4 ;;
    bsrow <- imm "arith.divui" bwi (tgc_rstride c) ;;
    bsrow32 <- icast bsrow i32t ;;
    brr <- imm "arith.remui" bwi (tgc_rstride c) ;;
    br <- imm "arith.divui" brr (tgc_cs c) ;;
    bc <- imm "arith.remui" brr (tgc_cs c) ;;
    bc32 <- icast bc i32t ;;
    bpad <- cmpimm ULt brr (tgc_rs0 c) ;;
    bok <- bin "arith.andi" i1t bact bpad ;;
    brw <- imm "arith.muli" br (gc_sh c * gc_width c) ;;
    brc <- ib "arith.addi" brw bc ;;
    brc32 <- icast brc i32t ;;
    ret (bsrow32, br, bc32, bact, bok, brc32)) (seq 0 (tgc_bvp c)) ;;
  let bsrow32 := map (fun x => fst (fst (fst (fst (fst x))))) b_meta in
  let br := map (fun x => snd (fst (fst (fst (fst x))))) b_meta in
  let bc32 := map (fun x => snd (fst (fst (fst x)))) b_meta in
  let bact := map (fun x => snd (fst (fst x))) b_meta in
  let bok := map (fun x => snd (fst x)) b_meta in
  let brc32 := map snd b_meta in
  (* ldmatrix A offsets for ks = 0, 1 *)
  l7 <- imm "arith.remui" lane 8 ;; l8 <- imm "arith.divui" lane 8 ;;
  l8b <- imm "arith.remui" l8 2 ;; l8c <- imm "arith.muli" l8b 8 ;;
  lc <- imm "arith.divui" lane 16 ;;
  ar0 <- ib "arith.addi" wmr l7 ;; ar <- ib "arith.addi" ar0 l8c ;;
  ab <- mmap (fun ks =>
    ac <- tg_addimm lc (2 * ks) ;; au <- tg_swz ar ac ;;
    abi <- imm "arith.muli" au 16 ;; icast abi i64t) [0; 1] ;;
  (* per-ntl B column byte offsets (i32, pre-multiplied by 4); only j=0 needed when [tgc_b_static_j] *)
  cbase <- ib "arith.addi" wnr g ;;
  let j_list := if tgc_b_static_j c then [0] else seq 0 (tgc_ntl c) in
  coff32 <- mmap (fun j =>
    cn <- tg_addimm cbase (8 * j) ;;
    cofp <- (if Nat.ltb 1 (gc_trows c) then
               cr <- imm "arith.divui" cn (gc_cols c) ;;
               cc <- imm "arith.remui" cn (gc_cols c) ;;
               cin <- cmpimm ULt cr (gc_trows c) ;;
               cm <- imm "arith.muli" cr (tgc_cs c) ;;
               cs <- tg_mulimm cc (gc_sw c) ;;
               ca <- ib "arith.addi" cm cs ;;
               sel idx cin ca c0
             else tg_mulimm cn (gc_sw c)) ;;
    cof <- tg_addimm cofp (tgc_xshift c) ;;
    cofb <- imm "arith.muli" cof 4 ;;
    icast cofb i32t) j_list ;;
  (* Precomputed periodic koff byte offsets (i32, pre-multiplied by 4) when period = 1
     or on 4-stage [tgc_pipeb] tiles with period <= 4. *)
  let per := tgc_koff_period c in
  koffs <- (if tgc_use_koffs c then
              mmap (fun r =>
                let klo_v := (16 * r) / gc_kw c in
                mmap (fun ks =>
                  if Nat.eqb (gc_kw c) 1 then
                    k0 <- tg_i32add t32 (8 * ks) ;; k1 <- tg_i32imm "arith.addi" k0 4 ;;
                    o0 <- tg_i32imm "arith.muli" k0 (tgc_rstride c * 4) ;;
                    o1 <- tg_i32imm "arith.muli" k1 (tgc_rstride c * 4) ;;
                    ret (o0, o1)
                  else
                    k0 <- tg_i32add t32 (16 * r + 8 * ks) ;;
                    k1 <- tg_i32imm "arith.addi" k0 4 ;;
                    kr0 <- tg_i32imm "arith.divui" k0 (gc_kw c) ;; kc0 <- tg_i32imm "arith.remui" k0 (gc_kw c) ;;
                    kd0 <- tg_i32sub kr0 klo_v ;; kd0s <- tg_i32imm "arith.muli" kd0 (tgc_rstride c * 4) ;;
                    kc0d <- tg_i32mul kc0 (gc_dw c * 4) ;; ko0 <- tg_i32b "arith.addi" kd0s kc0d ;;
                    kr1 <- tg_i32imm "arith.divui" k1 (gc_kw c) ;; kc1 <- tg_i32imm "arith.remui" k1 (gc_kw c) ;;
                    kd1 <- tg_i32sub kr1 klo_v ;; kd1s <- tg_i32imm "arith.muli" kd1 (tgc_rstride c * 4) ;;
                    kc1d <- tg_i32mul kc1 (gc_dw c * 4) ;; ko1 <- tg_i32b "arith.addi" kd1s kc1d ;;
                    ret (ko0, ko1)) [0; 1]) (seq 0 per)
            else ret []) ;;
  (* one-time zero stores into stage [ns - 1] of both rings ([init_okb ns]) *)
  emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 (tgc_ns c - 1)) 4) ;;;
  emit (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 (tgc_ns c - 1)) 4) ;;;
  ret (mk_ginit c0 tid bid t t32 g wmr wnr gra wn0 wn1 xvec wvec xwvec vkcond o8 tru fls
         fz whalf wkeep wzero wmask wone wsub2 wbig2 wlim2 wmag winf wnan cp16 cp4
         cgrid tiles cns ub_steady_n ub_drain ub_pref acdo bcdo awo ak4_32 arok alive
         flip_xzc flip_xzg flip_xzd bsrow32 br bc32 bact bok brc32 ab coff32 koffs).

(** ** Per-tile setup *)
Record gtile : Type := mk_gtile {
  gt_tile : nat; gt_twb : nat;
  gt_xt : nat; gt_xt32 : nat; gt_ows32 : nat; gt_tspan32 : nat; gt_tdb32 : nat;
  gt_tint : option nat;
  gt_bhb32 : list nat;                         (* per-bvp bra*SH as i32 (only when padded) *)
  gt_bliv : list nat;                          (* per-bvp row-active flag *)
  gt_bmv : list nat;                           (* per-bvp vector copy mask *)
  gt_bmask : nat }.                            (* packed 4*bvp scalar column-active bitmask (i32) when !xstatic && bvp<=7 *)

Record gepi : Type := mk_gepi {
  ge_tb : nat; ge_tcb : nat; ge_tbo : nat;
  ge_tod : nat; ge_oh0 : nat; ge_ow0 : nat; ge_obase : nat }.

Definition gen_gtile_epi (c : tgc) (iv : ginit) (tile : nat) : M gepi :=
  mb <- (if tgc_multib c then
           tmb <- imm "arith.remui" tile (gc_mblocks c) ;;
           trest <- imm "arith.divui" tile (gc_mblocks c) ;;
           tcb <- imm "arith.muli" tmb (gc_mblock c) ;;
           ret (trest, tcb)
         else ret (tile, gi_c0 iv)) ;;
  let '(trest, tcb) := mb in
  tb <- imm "arith.divui" trest (tgc_pt c) ;;
  tp <- imm "arith.remui" trest (tgc_pt c) ;;
  tows <- imm "arith.remui" tp (tgc_owt c) ;;
  tq <- imm "arith.divui" tp (tgc_owt c) ;;
  tohg <- imm "arith.remui" tq (tgc_oht c) ;;
  tod <- imm "arith.divui" tq (tgc_oht c) ;;
  ow0 <- imm "arith.muli" tows (gc_cols c) ;;
  oh0 <- imm "arith.muli" tohg (gc_trows c) ;;
  tbo0 <- imm "arith.muli" tb (gc_oc c) ;;
  tbo <- (if tgc_multib c then ib "arith.addi" tbo0 tcb else ret tbo0) ;;
  ob1 <- imm "arith.muli" tod (tgc_out_hw c) ;;
  ob2 <- imm "arith.muli" oh0 (gc_out_w c) ;;
  ob3 <- ib "arith.addi" ob1 ob2 ;;
  obase <- ib "arith.addi" ob3 ow0 ;;
  ret (mk_gepi tb tcb tbo tod oh0 ow0 obase).

Definition gen_gtile_pre (c : tgc) (iv : ginit) (tile : nat) : M gtile :=
  mb <- (if tgc_multib c then
           tmb <- imm "arith.remui" tile (gc_mblocks c) ;;
           trest <- imm "arith.divui" tile (gc_mblocks c) ;;
           tcb <- imm "arith.muli" tmb (gc_mblock c) ;;
           twb <- imm "arith.muli" tcb (tgc_terms c) ;;
           ret (trest, twb)
         else ret (tile, gi_c0 iv)) ;;
  let '(trest, twb) := mb in
  tb <- imm "arith.divui" trest (tgc_pt c) ;;
  tp <- imm "arith.remui" trest (tgc_pt c) ;;
  tows <- imm "arith.remui" tp (tgc_owt c) ;;
  tq <- imm "arith.divui" tp (tgc_owt c) ;;
  tohg <- imm "arith.remui" tq (tgc_oht c) ;;
  tod <- imm "arith.divui" tq (tgc_oht c) ;;
  ow0 <- imm "arith.muli" tows (gc_cols c) ;;
  oh0 <- imm "arith.muli" tohg (gc_trows c) ;;
  (* input tile base *)
  xb1 <- imm "arith.muli" tb (gc_ic c * tgc_plane c) ;;
  xb2 <- imm "arith.muli" tod (gc_sd c * tgc_hw c) ;;
  xb3 <- imm "arith.muli" oh0 (gc_sh c * gc_width c) ;;
  xb4 <- ib "arith.addi" xb1 xb2 ;; xb5 <- ib "arith.addi" xb4 xb3 ;;
  orig <- (if tgc_affineb c then
             ows <- tg_mulimm ow0 (gc_sw c) ;;
             ows32 <- icast ows i32t ;;
             xt0 <- ib "arith.addi" xb5 ows ;;
             xt <- tg_subimm xt0 (tgc_pad_offset c + tgc_xshift c) ;;
             c_ow <- kidx (gc_out_w c) ;; tact0 <- ib "arith.subi" c_ow ow0 ;;
             tact <- imm "arith.minui" tact0 (gc_cols c) ;;
             tact1 <- imm "arith.subi" tact 1 ;;
             tsp <- tg_mulimm tact1 (gc_sw c) ;;
             tspan <- tg_addimm tsp (tgc_tail_span c) ;;
             tspan32 <- icast tspan i32t ;;
             tdb <- (if tgc_paddedb c then tdb0 <- tg_mulimm tod (gc_sd c) ;; icast tdb0 i32t else ret (gi_wzero iv)) ;;
             tint <- (if tgc_splitb c then
                        d0 <- cmpimm UGe tod (gc_pd c) ;;
                        d1 <- cmpimm ULt tod (tgc_interior_d c) ;;
                        h0 <- cmpimm UGe oh0 (gc_ph c) ;;
                        h1 <- cmpimm ULt oh0 (tgc_interior_h c) ;;
                        d2 <- bin "arith.andi" i1t d0 d1 ;;
                        h2 <- bin "arith.andi" i1t h0 h1 ;;
                        ti <- bin "arith.andi" i1t d2 h2 ;;
                        ret (Some ti)
                      else ret None) ;;
             ret (xt, ows32, tspan32, tdb, tint)
           else
             ows32 <- icast ow0 i32t ;;
             xt <- ib "arith.addi" xb5 ow0 ;;
             tspan32 <- tg_k32 (gc_cols c + gc_kw c - 1) ;;
             ret (xt, ows32, tspan32, gi_wzero iv, None)) ;;
  let '(xt, ows32, tspan32, tdb32, tint) := orig in
  xt32 <- (if tgc_x_i32 c then icast xt i32t else ret (gi_wzero iv)) ;;
  (* per-bvp row metadata and vector mask (scalar sub-word masks computed on demand in cold path) *)
  masks <- mmap (fun i =>
    let br := nth i (gi_br iv) 0 in
    let bc32 := nth i (gi_bc32 iv) 0 in
    let bok := nth i (gi_bok iv) 0 in
    bra <- ib "arith.addi" oh0 br ;;
    brin <- cmpimm ULt bra (gc_out_h c) ;;
    bliv <- bin "arith.andi" i1t bok brin ;;
    bhb32 <- (if tgc_paddedb c then bhb0 <- tg_mulimm bra (gc_sh c) ;; icast bhb0 i32t else ret (gi_wzero iv)) ;;
    bmv <- (if tgc_affineb c then
              a0 <- tg_i32b "arith.addi" ows32 bc32 ;;
              b0 <- tg_i32sub a0 (gc_pw_pad c + tgc_xshift c) ;;
              cu <- tg_cmp32imm ULt b0 (gc_width c) ;;
              if Nat.eqb (tgc_xshift c) 0 then
                eu <- cmp ULt i32t bc32 tspan32 ;;
                fu <- bin "arith.andi" i1t cu eu ;;
                bin "arith.andi" i1t fu bliv
              else bin "arith.andi" i1t cu bliv
            else
              a0 <- tg_i32b "arith.addi" ows32 bc32 ;;
              cu <- tg_cmp32imm ULt a0 (gc_width c) ;;
              eu <- cmp ULt i32t bc32 tspan32 ;;
              fu <- bin "arith.andi" i1t cu eu ;;
              bin "arith.andi" i1t fu bliv) ;;
    ret (bhb32, bliv, bmv)) (seq 0 (tgc_bvp c)) ;;
  let bhbs := map (fun x => fst (fst x)) masks in
  let blivs := map (fun x => snd (fst x)) masks in
  let bmvs := map snd masks in
  bmask <- (if tgc_use_bmask c then
              let build_u (acc : nat) (iu : nat * nat) : M nat :=
                let '(i, u) := iu in
                let bc32 := nth i (gi_bc32 iv) 0 in
                let bliv := nth i blivs 0 in
                ows_bc32 <- tg_i32b "arith.addi" ows32 bc32 ;;
                cu <- (if tgc_affineb c then
                         a0 <- tg_i32add ows_bc32 u ;;
                         b0 <- tg_i32sub a0 (gc_pw_pad c + tgc_xshift c) ;;
                         tg_cmp32imm ULt b0 (gc_width c)
                       else
                         b0 <- tg_i32add ows_bc32 u ;;
                         tg_cmp32imm ULt b0 (gc_width c)) ;;
                d0 <- tg_i32add bc32 u ;;
                dx <- (if tgc_affineb c then tg_i32sub d0 (tgc_xshift c) else ret d0) ;;
                eu <- cmp ULt i32t dx tspan32 ;;
                fu0 <- bin "arith.andi" i1t cu eu ;;
                fu <- bin "arith.andi" i1t bliv fu0 ;;
                bit <- kconst i32t (Z.shiftl 1 (Z.of_nat (4 * i + u))) ;;
                mor <- bin "arith.ori" i32t acc bit ;;
                sel i32t fu mor acc in
              let pairs := flat_map (fun i => map (fun u => (i, u)) [0; 1; 2; 3]) (seq 0 (tgc_bvp c)) in
              let fix fold_m (a : nat) (ps : list (nat * nat)) : M nat :=
                match ps with
                | [] => ret a
                | p :: rest => a' <- build_u a p ;; fold_m a' rest
                end in
              fold_m (gi_wzero iv) pairs
            else ret (gi_wzero iv)) ;;
  ret (mk_gtile tile twb xt xt32 ows32 tspan32 tdb32 tint bhbs blivs bmvs bmask).

(** ** Asynchronous copies of one chunk [ch] into stage [st] *)
Definition tgc_commit : async_mlir_stmt := AsyncNvvm NvvmCpAsyncCommitGroup.
Definition tgc_empty_group : async_mlir_stmt := AsyncSeq AsyncSkip tgc_commit.
Definition tgc_zero_group (wzero st : nat) : async_mlir_stmt :=
  AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 0 st) 4)
    (AsyncSeq (AsyncSmemStore (vreg wzero) ""%string (mk_smem_slot_ref 1 st) 4) tgc_commit).

(** A copies (weights) for chunk [ch] into buffer 0, stage [st]. *)
Definition gen_copy_a (c : tgc) (iv : ginit) (tt : gtile) (wvec : bool) (kb kb32 st : nat) : M async_mlir_stmt :=
  if gc_flipped c then
    r <- region (
      zqk <- ib "arith.addi" kb (gi_flip_xzc iv) ;;
      zqin <- cmpimm ULt zqk (tgc_terms c) ;;
      zqic <- imm "arith.divui" zqk (tgc_taps c) ;;
      zqtp <- imm "arith.remui" zqk (tgc_taps c) ;;
      zqm <- imm "arith.muli" zqic (gc_oc c * tgc_taps c) ;;
      ct1 <- kidx (tgc_taps c - 1) ;; zqf <- ib "arith.subi" ct1 zqtp ;;
      zqg <- ib "arith.addi" zqm zqf ;;
      sz <- sel i32t zqin (gi_cp4 iv) (gi_wzero iv) ;;
      la <- mmap (fun j =>
        xza <- tg_addimm (gi_flip_xzg iv) (8 * j) ;;
        xzw <- imm "arith.muli" xza (tgc_taps c) ;;
        ga <- ib "arith.addi" zqg xzw ;;
        sx <- sel idx zqin ga (gi_c0 iv) ;;
        p <- tg_gptr (gc_w c) (gc_wty c) (gc_wtext c) sx ;;
        ret (mk_cp_line (vreg (gi_flip_xzd iv)) (512 * j) 512 (vreg p) 4 (Some (vreg sz)) [])) (seq 0 (tgc_flip_rows c)) ;;
      ta <- tagq ;;
      emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN ta (mk_smem_slot_ref 0 st) la "ca"%string))) ;;
    ret (snd r)
  else
    let use_vec := wvec && tgc_wstatic c in
    let cache := if use_vec then "cg"%string else "ca"%string in
    r <- region (
      la <- mmap (fun i =>
        let awo := nth i (gi_awo iv) 0 in
        let ak4_32 := nth i (gi_ak4_32 iv) 0 in
        let arok := nth i (gi_arok iv) 0 in
        let alive := nth i (gi_alive iv) 0 in
        let agrd := if negb (tgc_needs_vote c) && Nat.ltb (tgc_avec c) ((i + 1) * tgc_nt) then Some (vreg alive) else None in
        k32 <- tg_i32b "arith.addi" kb32 ak4_32 ;;
        gb0 <- ib "arith.addi" awo kb ;;
        gb <- (if tgc_multib c then ib "arith.addi" gb0 (gt_twb tt) else ret gb0) ;;
        if use_vec then
          in0 <- tg_cmp32imm ULt k32 (tgc_terms c) ;;
          in1 <- (if tgc_partialb c then bin "arith.andi" i1t in0 arok else ret in0) ;;
          ok <- bin "arith.andi" i1t in1 alive ;;
          sx <- sel idx ok gb (gi_c0 iv) ;;
          sz <- sel i32t ok (gi_cp16 iv) (gi_wzero iv) ;;
          p <- tg_gptr (gc_w c) (gc_wty c) (gc_wtext c) sx ;;
          ret (mk_cp_line_g (vreg (gi_acdo iv)) (2048 * i) 2048 (vreg p) 16 (Some (vreg sz)) [] agrd)
        else if tgc_wstatic c then
          in0 <- tg_cmp32imm ULt k32 (tgc_terms c) ;;
          in1 <- (if tgc_partialb c then bin "arith.andi" i1t in0 arok else ret in0) ;;
          ok <- bin "arith.andi" i1t in1 alive ;;
          sz <- sel i32t ok (gi_cp4 iv) (gi_wzero iv) ;;
          ws <- mmap (fun u =>
            gu <- tg_addimm gb u ;;
            sx <- sel idx ok gu (gi_c0 iv) ;;
            p <- tg_gptr (gc_w c) (gc_wty c) (gc_wtext c) sx ;;
            ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
          ret (mk_cp_line_g (vreg (gi_acdo iv)) (2048 * i) 2048 ""%string 16 None ws agrd)
        else
          ws <- mmap (fun u =>
            ku32 <- tg_i32add k32 u ;;
            in0 <- tg_cmp32imm ULt ku32 (tgc_terms c) ;;
            in1 <- (if tgc_partialb c then bin "arith.andi" i1t in0 arok else ret in0) ;;
            ok <- bin "arith.andi" i1t in1 alive ;;
            gu <- tg_addimm gb u ;;
            sx <- sel idx ok gu (gi_c0 iv) ;;
            sz <- sel i32t ok (gi_cp4 iv) (gi_wzero iv) ;;
            p <- tg_gptr (gc_w c) (gc_wty c) (gc_wtext c) sx ;;
            ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
          ret (mk_cp_line_g (vreg (gi_acdo iv)) (2048 * i) 2048 ""%string 16 None ws agrd)) (seq 0 (tgc_avp c)) ;;
      ta <- tagq ;;
      emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN ta (mk_smem_slot_ref 0 st) la cache))) ;;
    ret (snd r).

(** Table-free window-row offset and optional padded height/depth inside test for B copy [i],
    using 32-bit [i32] div/rem and bounds checks to eliminate 64-bit divisions inside the K-loop. *)
Definition gen_b_row_info (c : tgc) (iv : ginit) (tt : gtile) (rowtest : bool) (rlo32 i : nat) : M (nat * nat) :=
  r <- tg_i32b "arith.addi" rlo32 (nth i (gi_bsrow32 iv) 0) ;;
  rv0 <- tg_cmp32imm ULt r (tgc_rows_tab c) ;;
  kh_q <- (if Nat.eqb (gc_kh c) 1 then ret (gi_wzero iv, r)
           else rkh <- tg_i32imm "arith.remui" r (gc_kh c) ;; rq <- tg_i32imm "arith.divui" r (gc_kh c) ;; ret (rkh, rq)) ;;
  let '(rkh, rq) := kh_q in
  kd_ic <- (if Nat.eqb (gc_kd c) 1 then ret (gi_wzero iv, rq)
            else rkd <- tg_i32imm "arith.remui" rq (gc_kd c) ;; ric <- tg_i32imm "arith.divui" rq (gc_kd c) ;; ret (rkd, ric)) ;;
  let '(rkd, ric) := kd_ic in
  ro <- (if tgc_x_i32 c then
           ro1 <- tg_i32mul ric (tgc_plane c) ;;
           ro2 <- (if Nat.eqb (gc_kd c) 1 then ret ro1
                   else d1 <- tg_i32mul rkd (gc_dd c * tgc_hw c) ;; tg_i32b "arith.addi" ro1 d1) ;;
           if Nat.eqb (gc_kh c) 1 then ret ro2
           else h1 <- tg_i32mul rkh (gc_dh c * gc_width c) ;; tg_i32b "arith.addi" ro2 h1
         else
           ric_i <- tg_i32_idx ric ;;
           ro1 <- imm "arith.muli" ric_i (tgc_plane c) ;;
           ro2 <- (if Nat.eqb (gc_kd c) 1 then ret ro1
                   else rkd_i <- tg_i32_idx rkd ;; d1 <- imm "arith.muli" rkd_i (gc_dd c * tgc_hw c) ;; ib "arith.addi" ro1 d1) ;;
           if Nat.eqb (gc_kh c) 1 then ret ro2
           else rkh_i <- tg_i32_idx rkh ;; h1 <- imm "arith.muli" rkh_i (gc_dh c * gc_width c) ;; ib "arith.addi" ro2 h1) ;;
  rv <- (if rowtest then
           ho <- (if Nat.eqb (gc_kh c) 1 then ret (gi_wzero iv) else tg_i32mul rkh (gc_dh c)) ;;
           ph1 <- tg_i32b "arith.addi" (nth i (gt_bhb32 tt) 0) ho ;;
           ph2 <- tg_i32sub ph1 (gc_ph c) ;;
           hin <- tg_cmp32imm ULt ph2 (gc_height c) ;;
           rv1 <- bin "arith.andi" i1t rv0 hin ;;
           if Nat.eqb (gc_pd c) 0 && Nat.eqb (gc_kd c) 1 then ret rv1
           else
             doff <- (if Nat.eqb (gc_kd c) 1 then ret (gi_wzero iv) else tg_i32mul rkd (gc_dd c)) ;;
             pd1 <- tg_i32b "arith.addi" (gt_tdb32 tt) doff ;;
             pd2 <- tg_i32sub pd1 (gc_pd c) ;;
             din <- tg_cmp32imm ULt pd2 (gc_depth c) ;;
             bin "arith.andi" i1t rv1 din
         else ret rv0) ;;
  ret (ro, rv).

Definition gen_copy_b_branch (c : tgc) (iv : ginit) (tt : gtile) (xvec rowtest : bool) (rlo32 st : nat) : M async_mlir_stmt :=
  let use_vec := xvec && tgc_xstatic c in
  let cache := if use_vec then "cg"%string else "ca"%string in
  r <- region (
    lb <- mmap (fun i =>
      let bgrd := if negb (tgc_needs_vote c) && Nat.ltb (tgc_bvec c) ((i + 1) * tgc_nt) then Some (vreg (nth i (gi_bact iv) 0)) else None in
      ri <- gen_b_row_info c iv tt rowtest rlo32 i ;;
      let '(ro, rv) := ri in
      a2 <- (if tgc_x_i32 c then
               a1 <- tg_i32b "arith.addi" (gt_xt32 tt) ro ;;
               tg_i32b "arith.addi" a1 (nth i (gi_brc32 iv) 0)
             else
               a1 <- ib "arith.addi" (gt_xt tt) ro ;;
               brc <- tg_i32_idx (nth i (gi_brc32 iv) 0) ;;
               ib "arith.addi" a1 brc) ;;
      let mk_xp (sok u : nat) : M nat :=
        if tgc_x_i32 c then
          sa32 <- tg_i32add a2 u ;;
          sx32 <- sel i32t sok sa32 (gi_wzero iv) ;;
          tg_gptr32 (gc_x c) (gc_xty c) (gc_xtext c) sx32
        else
          sa <- tg_addimm a2 u ;;
          sx <- sel idx sok sa (gi_c0 iv) ;;
          tg_gptr (gc_x c) (gc_xty c) (gc_xtext c) sx in
      if use_vec then
        vok <- bin "arith.andi" i1t rv (nth i (gt_bmv tt) 0) ;;
        sz <- sel i32t vok (gi_cp16 iv) (gi_wzero iv) ;;
        p <- mk_xp vok 0 ;;
        ret (mk_cp_line_g (vreg (gi_bcdo iv)) (2048 * i) 2048 (vreg p) 16 (Some (vreg sz)) [] bgrd)
      else if tgc_xstatic c then
        let bc32 := nth i (gi_bc32 iv) 0 in
        rvb <- bin "arith.andi" i1t rv (nth i (gt_bmv tt) 0) ;;
        ws <- mmap (fun u =>
          sok <- (if Nat.eqb u 0 && Nat.eqb (tgc_xshift c) 0 then ret rvb
                  else
                    d0 <- tg_i32add bc32 u ;;
                    dx <- (if tgc_affineb c then tg_i32sub d0 (tgc_xshift c) else ret d0) ;;
                    eu <- cmp ULt i32t dx (gt_tspan32 tt) ;;
                    bin "arith.andi" i1t rvb eu) ;;
          sz <- sel i32t sok (gi_cp4 iv) (gi_wzero iv) ;;
          p <- mk_xp sok u ;;
          ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
        ret (mk_cp_line_g (vreg (gi_bcdo iv)) (2048 * i) 2048 ""%string 16 None ws bgrd)
      else if xvec && tgc_use_bmask c then
        ws <- mmap (fun u =>
          bit <- kconst i32t (Z.shiftl 1 (Z.of_nat (4 * i + u))) ;;
          m <- bin "arith.andi" i32t (gt_bmask tt) bit ;;
          fu <- cmp Ne i32t m (gi_wzero iv) ;;
          sok <- bin "arith.andi" i1t rv fu ;;
          sz <- sel i32t sok (gi_cp4 iv) (gi_wzero iv) ;;
          p <- mk_xp sok u ;;
          ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
        ret (mk_cp_line_g (vreg (gi_bcdo iv)) (2048 * i) 2048 ""%string 16 None ws bgrd)
      else
        let bc32 := nth i (gi_bc32 iv) 0 in
        let bliv := nth i (gt_bliv tt) 0 in
        rvl <- bin "arith.andi" i1t rv bliv ;;
        ows_bc32 <- tg_i32b "arith.addi" (gt_ows32 tt) bc32 ;;
        ws <- mmap (fun u =>
          cu <- (if tgc_affineb c then
                   a0 <- tg_i32add ows_bc32 u ;;
                   b0 <- tg_i32sub a0 (gc_pw_pad c + tgc_xshift c) ;;
                   tg_cmp32imm ULt b0 (gc_width c)
                 else
                   b0 <- tg_i32add ows_bc32 u ;;
                   tg_cmp32imm ULt b0 (gc_width c)) ;;
          d0 <- tg_i32add bc32 u ;;
          dx <- (if tgc_affineb c then tg_i32sub d0 (tgc_xshift c) else ret d0) ;;
          eu <- cmp ULt i32t dx (gt_tspan32 tt) ;;
          fu <- bin "arith.andi" i1t cu eu ;;
          sok <- bin "arith.andi" i1t rvl fu ;;
          sz <- sel i32t sok (gi_cp4 iv) (gi_wzero iv) ;;
          p <- mk_xp sok u ;;
          ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
        ret (mk_cp_line_g (vreg (gi_bcdo iv)) (2048 * i) 2048 ""%string 16 None ws bgrd)) (seq 0 (tgc_bvp c)) ;;
    tb <- tagq ;;
    emit (AsyncNvvm (NvvmCpAsyncSharedGlobalN tb (mk_smem_slot_ref 1 st) lb cache))) ;;
  ret (snd r).

Definition gen_copy_b (c : tgc) (iv : ginit) (tt : gtile) (xvec : bool) (rlo32 st : nat) : M async_mlir_stmt :=
  if xvec then
    match gt_tint tt with
    | Some tint =>
        ci <- gen_copy_b_branch c iv tt true false rlo32 st ;;
        cb <- gen_copy_b_branch c iv tt true true rlo32 st ;;
        ret (AsyncBranchIf (vreg tint) ci (Some cb))
    | None =>
        gen_copy_b_branch c iv tt true (tgc_paddedb c) rlo32 st
    end
  else
    gen_copy_b_branch c iv tt false (tgc_paddedb c) rlo32 st.

(** One commit group for chunk [ch] into stage [st].
    When [dyn_vec = true] (the non-fast branch of a flag-gated prerounded kernel), branches once
    on [xwvec] inside the group so aligned non-prerounded calls get 128-bit copies without two
    separate alignment branches. *)
Definition gen_ggroup_body (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec : bool) (ch_m : M nat) (st : nat)
    : M async_mlir_stmt :=
  r <- region (
    ch <- ch_m ;;
    kb <- imm "arith.muli" ch 16 ;;
    ch32 <- icast ch i32t ;;
    kb32 <- tg_i32imm "arith.muli" ch32 16 ;;
    rlo32 <- (if Nat.eqb (16 mod gc_kw c) 0 then tg_i32mul ch32 (16 / gc_kw c)
              else tg_i32imm "arith.divui" kb32 (gc_kw c)) ;;
    if dyn_vec && (tgc_wstatic c || tgc_xstatic c) then
      ca_v <- gen_copy_a c iv tt true kb kb32 st ;;
      cb_v <- gen_copy_b c iv tt true rlo32 st ;;
      ca_s <- gen_copy_a c iv tt false kb kb32 st ;;
      cb_s <- gen_copy_b c iv tt false rlo32 st ;;
      ret (AsyncBranchIf (vreg (gi_xwvec iv)) (AsyncSeq ca_v cb_v) (Some (AsyncSeq ca_s cb_s)))
    else
      ca <- gen_copy_a c iv tt vec kb kb32 st ;;
      cb <- gen_copy_b c iv tt vec rlo32 st ;;
      ret (AsyncSeq ca cb)) ;;
  let '(body, sc) := r in
  ret (AsyncSeq sc body).

Definition gen_ggroup (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec : bool) (ch_m : M nat) (st : nat)
    : M async_mlir_stmt :=
  b <- gen_ggroup_body c iv tt vec dyn_vec ch_m st ;;
  ret (AsyncSeq b tgc_commit).

(** ** Fragments ([ldmatrix.x4] for A, [NvvmSmemLoadAt] for B) and [mma.sync] *)
Definition tgc_ldm4_raw (iv : ginit) (prerounded three : bool) (st off base span : nat)
    : M (list nat * list nat) :=
  ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
  emit (AsyncNvvm (NvvmLdMatrixAt tg ds (mk_smem_slot_ref 0 st)
          (mk_cp_line (vreg off) base span ""%string 16 None []) false)) ;;;
  rs <- (if prerounded || three then ret ds
         else mmap (fun d => bin "arith.addi" i32t d (gi_whalf iv)) ds) ;;
  ret (ds, rs).

Definition tgc_sel_koff (rm : nat) (kls : list (list (nat * nat))) (ks : nat) : M (nat * nat) :=
  let get r := nth ks (nth r kls []) (0, 0) in
  match List.length kls with
  | 0 | 1 => ret (get 0)
  | 2 =>
      let '(a0, a1) := get 0 in let '(b0, b1) := get 1 in
      e0 <- tg_cmp32imm Eq rm 0 ;;
      o0 <- sel i32t e0 a0 b0 ;; o1 <- sel i32t e0 a1 b1 ;; ret (o0, o1)
  | 3 =>
      let '(a0, a1) := get 0 in let '(b0, b1) := get 1 in let '(c0, c1) := get 2 in
      e0 <- tg_cmp32imm Eq rm 0 ;; e1 <- tg_cmp32imm Eq rm 1 ;;
      t0 <- sel i32t e1 b0 c0 ;; t1 <- sel i32t e1 b1 c1 ;;
      o0 <- sel i32t e0 a0 t0 ;; o1 <- sel i32t e0 a1 t1 ;; ret (o0, o1)
  | _ =>
      let '(a0, a1) := get 0 in let '(b0, b1) := get 1 in
      let '(c0, c1) := get 2 in let '(d0, d1) := get 3 in
      e0 <- tg_cmp32imm Eq rm 0 ;; e1 <- tg_cmp32imm Eq rm 1 ;; e2 <- tg_cmp32imm Eq rm 2 ;;
      u0 <- sel i32t e2 c0 d0 ;; u1 <- sel i32t e2 c1 d1 ;;
      t0 <- sel i32t e1 b0 u0 ;; t1 <- sel i32t e1 b1 u1 ;;
      o0 <- sel i32t e0 a0 t0 ;; o1 <- sel i32t e0 a1 t1 ;; ret (o0, o1)
  end.

Definition tgc_b_koffs (c : tgc) (iv : ginit) (ch_m : M nat) (r_static : option nat) (ks : nat) : M (nat * nat) :=
  let per := tgc_koff_period c in
  if Nat.eqb per 1 then
    ret (nth ks (nth 0 (gi_koffs iv) []) (0, 0))
  else if tgc_use_koffs c then
    match r_static with
    | Some r => ret (nth ks (nth (r mod per) (gi_koffs iv) []) (0, 0))
    | None =>
        ch <- ch_m ;; ch32 <- icast ch i32t ;;
        rm <- tg_i32imm "arith.remui" ch32 per ;;
        tgc_sel_koff rm (gi_koffs iv) ks
    end
  else if Nat.leb (gc_kw c * gc_dw c) (tgc_rstride c) && Nat.leb 3 (gc_kw c) then
    let kw := gc_kw c in
    let rs4 := tgc_rstride c * 4 in
    let dw4 := gc_dw c * 4 in
    let delta := (tgc_rstride c - kw * gc_dw c) * 4 in
    let step_ko (rm d : nat) : M nat :=
      let q0 := d / kw in
      let r0 := d mod kw in
      let qmax := (kw - 1 + r0 + 3) / kw in
      a0 <- tg_i32b "arith.addi" rm (gi_t32 iv) ;;
      a <- tg_i32add a0 r0 ;;
      k_r <- tg_i32mul a dw4 ;;
      k_base <- tg_i32add k_r (q0 * rs4) ;;
      if Nat.eqb qmax 0 then ret k_base
      else if Nat.eqb qmax 1 then
        ge1 <- tg_cmp32imm UGe a kw ;;
        k1 <- tg_i32add k_base delta ;;
        sel i32t ge1 k1 k_base
      else
        ge1 <- tg_cmp32imm UGe a kw ;;
        a1 <- tg_i32sub a kw ;; r1 <- sel i32t ge1 a1 a ;;
        k1a <- tg_i32add k_base delta ;; k1 <- sel i32t ge1 k1a k_base ;;
        ge2 <- tg_cmp32imm UGe r1 kw ;;
        k2a <- tg_i32add k1 delta ;;
        sel i32t ge2 k2a k1 in
    rm <- (match r_static with
           | Some r => kconst i32t (Z.of_nat ((16 * r) mod kw))
           | None =>
               ch <- ch_m ;; ch32 <- icast ch i32t ;;
               kb_m <- tg_i32mul ch32 (16 mod kw) ;;
               tg_i32imm "arith.remui" kb_m kw
           end) ;;
    ko0 <- step_ko rm (8 * ks) ;;
    ko1 <- step_ko rm (8 * ks + 4) ;;
    ret (ko0, ko1)
  else
    ch <- ch_m ;; ch32 <- icast ch i32t ;;
    kb <- tg_i32imm "arith.muli" ch32 16 ;;
    klo <- tg_i32imm "arith.divui" kb (gc_kw c) ;;
    kk1 <- tg_i32add kb (8 * ks) ;;
    k0 <- tg_i32b "arith.addi" kk1 (gi_t32 iv) ;;
    k1 <- tg_i32imm "arith.addi" k0 4 ;;
    kr0 <- tg_i32imm "arith.divui" k0 (gc_kw c) ;; kc0 <- tg_i32imm "arith.remui" k0 (gc_kw c) ;;
    kd0 <- tg_i32b "arith.subi" kr0 klo ;; kd0s <- tg_i32imm "arith.muli" kd0 (tgc_rstride c * 4) ;;
    kc0d <- tg_i32mul kc0 (gc_dw c * 4) ;; ko0 <- tg_i32b "arith.addi" kd0s kc0d ;;
    kr1 <- tg_i32imm "arith.divui" k1 (gc_kw c) ;; kc1 <- tg_i32imm "arith.remui" k1 (gc_kw c) ;;
    kd1 <- tg_i32b "arith.subi" kr1 klo ;; kd1s <- tg_i32imm "arith.muli" kd1 (tgc_rstride c * 4) ;;
    kc1d <- tg_i32mul kc1 (gc_dw c * 4) ;; ko1 <- tg_i32b "arith.addi" kd1s kc1d ;;
    ret (ko0, ko1).

Definition gen_gfrags (c : tgc) (iv : ginit) (prerounded : bool) (ch_m : M nat) (r_static : option nat)
    (ks st : nat) (g : option (nat * nat)) : M (list nat * option (nat * nat)) :=
  let aspan := tgc_sa_bytes c - (tgc_mt c - 1) * 1024 in
  fa <- mmap (fun i =>
    tgc_ldm4_raw iv prerounded (gc_three c) st (nth ks (gi_ab iv) 0) (1024 * i) aspan) (seq 0 (tgc_mt c)) ;;
  let ra := concat (map fst fa) in
  let fa_r := concat (map snd fa) in
  kos <- tgc_b_koffs c iv ch_m r_static ks ;;
  let '(ko0, ko1) := kos in
  fb <- (if tgc_b_static_j c then
           let c0 := nth 0 (gi_coff32 iv) 0 in
           let bspan := tgc_sb_bytes c - tgc_b_j_max c in
           b0_32 <- tg_i32b "arith.addi" ko0 c0 ;; b0_64 <- tg_ext64 b0_32 ;;
           b1_32 <- tg_i32b "arith.addi" ko1 c0 ;; b1_64 <- tg_ext64 b1_32 ;;
           mmap (fun x =>
             let j := x / 2 in let hh := x mod 2 in
             let b64 := if Nat.eqb hh 0 then b0_64 else b1_64 in
             let sbase := tgc_b_j_off c j in
             d <- fresh ;; tg <- tagq ;;
             emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 st)
                     (mk_cp_line (vreg b64) sbase bspan ""%string 4 None []))) ;;;
             r <- (if prerounded || gc_three c then ret d else bin "arith.addi" i32t d (gi_whalf iv)) ;;
             ret (d, r)) (seq 0 (tgc_nfb c))
         else
           mmap (fun x =>
             let j := x / 2 in let hh := x mod 2 in
             let ko := if Nat.eqb hh 0 then ko0 else ko1 in
             b32 <- tg_i32b "arith.addi" ko (nth j (gi_coff32 iv) 0) ;;
             b64 <- tg_ext64 b32 ;;
             d <- fresh ;; tg <- tagq ;;
             emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 st)
                     (mk_cp_line (vreg b64) 0 (tgc_sb_bytes c) ""%string 4 None []))) ;;;
             r <- (if prerounded || gc_three c then ret d else bin "arith.addi" i32t d (gi_whalf iv)) ;;
             ret (d, r)) (seq 0 (tgc_nfb c))) ;;
  let rb := map fst fb in
  let fb_r := map snd fb in
  go <- (match g with
         | None => ret None
         | Some (gmax, gmin) =>
             raws <- (if tgc_lean_guard c then
                        let na := List.length ra in
                        let nb := List.length rb in
                        let n := Nat.max na nb in
                        mmap (fun k =>
                          sel i32t (gi_gra iv) (nth (k mod na) ra 0) (nth (k mod nb) rb 0)) (seq 0 n)
                      else if tgc_lean_guard_1x4 c then
                        asub <- mmap (fun m =>
                          s0 <- sel i32t (gi_wn0 iv) (nth (4 * m) ra 0) (nth (4 * m + 1) ra 0) ;;
                          s1 <- sel i32t (gi_wn0 iv) (nth (4 * m + 2) ra 0) (nth (4 * m + 3) ra 0) ;;
                          sel i32t (gi_wn1 iv) s0 s1) (seq 0 (tgc_mt c)) ;;
                        if Nat.ltb (2 * tgc_bvp c) (tgc_nfb c) then
                          if Nat.eqb ks 0 then
                            b_off <- (t4 <- imm "arith.muli" (gi_tid iv) 4 ;; icast t4 i64t) ;;
                            bsub <- mmap (fun k =>
                              d <- fresh ;; tg <- tagq ;;
                              emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 st)
                                      (mk_cp_line (vreg b_off) (512 * k) 512 ""%string 4 None []))) ;;;
                              ret d) (seq 0 (4 * tgc_bvp c)) ;;
                            ret (asub ++ bsub)
                          else ret asub
                        else ret (asub ++ rb)
                      else ret (ra ++ rb)) ;;
             mm <- tg_guard_fold_mm (gi_wone iv) raws gmax gmin ;;
             ret (Some mm)
         end) ;;
  ret (fa_r ++ fb_r, go).

Definition tgc_split_word (iv : ginit) (q : nat) : M (nat * nat) :=
  h0 <- bin "arith.addi" i32t q (gi_whalf iv) ;;
  hi <- bin "arith.andi" i32t h0 (gi_wkeep iv) ;;
  qf <- op1 "arith.bitcast" f32t [(q, i32t)] [] ;;
  hf <- op1 "arith.bitcast" f32t [(hi, i32t)] [] ;;
  df <- bin "arith.subf" f32t qf hf ;;
  db <- op1 "arith.bitcast" i32t [(df, f32t)] [] ;;
  l0 <- bin "arith.addi" i32t db (gi_whalf iv) ;;
  lo <- bin "arith.andi" i32t l0 (gi_wkeep iv) ;;
  ret (hi, lo).

Definition gen_gmma (c : tgc) (iv : ginit) (F acc : list nat) : M (list nat) :=
  let mt := tgc_mt c in
  let ntl := tgc_ntl c in
  let nfa := tgc_nfa c in
  if gc_three c then
    fsp <- mmap (tgc_split_word iv) F ;;
    let Fhi := map fst fsp in
    let Flo := map snd fsp in
    rows <- mmap (fun i =>
      row <- mmap (fun j =>
        let ahi := map (fun r => nth (4 * i + r) Fhi 0) [0; 1; 2; 3] in
        let alo := map (fun r => nth (4 * i + r) Flo 0) [0; 1; 2; 3] in
        let bhi := map (fun h => nth (nfa + 2 * j + h) Fhi 0) [0; 1] in
        let blo := map (fun h => nth (nfa + 2 * j + h) Flo 0) [0; 1] in
        let c0s := map (fun r => nth ((i * ntl + j) * 4 + r) acc 0) [0; 1; 2; 3] in
        d1 <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; t1 <- tagq ;;
        emit (AsyncNvvm (NvvmMmaSyncU t1 d1 alo bhi c0s "m = 16, n = 8, k = 8" "tf32")) ;;;
        d2 <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; t2 <- tagq ;;
        emit (AsyncNvvm (NvvmMmaSyncU t2 d2 ahi blo d1 "m = 16, n = 8, k = 8" "tf32")) ;;;
        d3 <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; t3 <- tagq ;;
        emit (AsyncNvvm (NvvmMmaSyncU t3 d3 ahi bhi d2 "m = 16, n = 8, k = 8" "tf32")) ;;;
        ret d3) (seq 0 ntl) ;;
      ret (concat row)) (seq 0 mt) ;;
    ret (concat rows)
  else
    rows <- mmap (fun i =>
      row <- mmap (fun j =>
        ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tg <- tagq ;;
        emit (AsyncNvvm (NvvmMmaSyncU tg ds
                (map (fun r => nth (4 * i + r) F 0) [0; 1; 2; 3])
                (map (fun h => nth (nfa + 2 * j + h) F 0) [0; 1])
                (map (fun r => nth ((i * ntl + j) * 4 + r) acc 0) [0; 1; 2; 3])
                "m = 16, n = 8, k = 8" "tf32")) ;;;
        ret ds) (seq 0 ntl) ;;
      ret (concat row)) (seq 0 mt) ;;
    ret (concat rows).

(** ** Direct register-to-global epilogue stores (zero [bar.warp.sync], zero SMEM staging) *)
Definition gen_gstore_val (c : tgc) (iv : ginit) (lits : list (nat * nat)) (bw : option nat)
    (ok acc row pos ch gi : nat) : M unit :=
  body <- region (
    v <- (match gc_epi c with
          | Some e => tre_output e lits acc row pos ch gi
          | None => match bw with
                    | Some b => bin "arith.addf" f32t acc b
                    | None => ret acc
                    end
          end) ;;
    emit (AsyncPrim (mkp "memref.store" [(v, f32t); (gc_o c, gc_oty c); (gi, idx)] [] []))) ;;
  emit (AsyncLocalIf (vreg ok) (snd body)).

Definition gen_gstore_pair_mode (c : tgc) (iv : ginit) (lits : list (nat * nat)) (bw : option nat)
    (use_vec : bool) (ok0 ok1 a0 a1 row pos0 pos1 ch gi0 : nat) (gi1_opt : option nat) : M unit :=
  if use_vec then
    match gc_epi c with
    | None =>
        v0 <- (match bw with Some b => bin "arith.addf" f32t a0 b | None => ret a0 end) ;;
        v1 <- (match bw with Some b => bin "arith.addf" f32t a1 b | None => ret a1 end) ;;
        vbody <- region (
          tg <- tagq ;;
          emit (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1] (gc_o c) (gc_oty c) (gc_otext c) gi0 8))) ;;
        emit (AsyncLocalIf (vreg ok0) (snd vbody))
    | Some e =>
        gi1 <- imm "arith.addi" gi0 1 ;;
        srow <- sel idx ok0 row (gi_c0 iv) ;;
        sch <- sel idx ok0 ch (gi_c0 iv) ;;
        spos0 <- sel idx ok0 pos0 (gi_c0 iv) ;;
        spos1 <- sel idx ok0 pos1 (gi_c0 iv) ;;
        sgi0 <- sel idx ok0 gi0 (gi_c0 iv) ;;
        sgi1 <- sel idx ok0 gi1 (gi_c0 iv) ;;
        v0 <- tre_output e lits a0 srow spos0 sch sgi0 ;;
        v1 <- tre_output e lits a1 srow spos1 sch sgi1 ;;
        vbody <- region (
          tg <- tagq ;;
          emit (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1] (gc_o c) (gc_oty c) (gc_otext c) gi0 8))) ;;
        emit (AsyncLocalIf (vreg ok0) (snd vbody))
    end
  else
    gi1 <- (match gi1_opt with Some x => ret x | None => imm "arith.addi" gi0 1 end) ;;
    gen_gstore_val c iv lits bw ok0 a0 row pos0 ch gi0 ;;;
    gen_gstore_val c iv lits bw ok1 a1 row pos1 ch gi1.

Definition gen_gepilogue_body (c : tgc) (iv : ginit) (tt : gtile) (acc : list nat) (use_vec : bool) : M unit :=
  let mt := tgc_mt c in
  let ntl := tgc_ntl c in
  ep <- gen_gtile_epi c iv (gt_tile tt) ;;
  lits <- (match gc_epi c with Some e => tre_lit_vals e | None => ret [] end) ;;
  t2 <- imm "arith.muli" (gi_t iv) 2 ;;
  wmg <- ib "arith.addi" (gi_wmr iv) (gi_g iv) ;;
  wn2 <- ib "arith.addi" (gi_wnr iv) t2 ;;
  col_info <- mmap (fun j =>
    n0 <- tg_addimm wn2 (8 * j) ;;
    if Nat.eqb (gc_trows c) 1 then
      ow0_0 <- ib "arith.addi" (ge_ow0 ep) n0 ;;
      win0 <- cmpimm ULt ow0_0 (gc_out_w c) ;;
      pos0 <- (match gc_epi c with Some _ => ib "arith.addi" (ge_obase ep) n0 | None => ret n0 end) ;;
      if tgc_pair_vec c then
        pos1 <- (match gc_epi c with Some _ => imm "arith.addi" pos0 1 | None => ret pos0 end) ;;
        ret (win0, n0, pos0, win0, n0, pos1)
      else
        n1 <- imm "arith.addi" n0 1 ;;
        ow0_1 <- ib "arith.addi" (ge_ow0 ep) n1 ;;
        win1 <- cmpimm ULt ow0_1 (gc_out_w c) ;;
        pos1 <- (match gc_epi c with Some _ => ib "arith.addi" (ge_obase ep) n1 | None => ret n1 end) ;;
        ret (win0, n0, pos0, win1, n1, pos1)
    else
      n0_32 <- icast n0 i32t ;;
      sr0_32 <- tg_i32imm "arith.divui" n0_32 (gc_cols c) ;;
      sc0_32 <- tg_i32imm "arith.remui" n0_32 (gc_cols c) ;;
      sr0 <- tg_i32_idx sr0_32 ;; sc0 <- tg_i32_idx sc0_32 ;;
      rin0 <- cmpimm ULt sr0 (gc_trows c) ;;
      oh0_0 <- ib "arith.addi" (ge_oh0 ep) sr0 ;; ow0_0 <- ib "arith.addi" (ge_ow0 ep) sc0 ;;
      hin0 <- cmpimm ULt oh0_0 (gc_out_h c) ;; win0 <- cmpimm ULt ow0_0 (gc_out_w c) ;;
      k10 <- bin "arith.andi" i1t rin0 hin0 ;; ok0 <- bin "arith.andi" i1t k10 win0 ;;
      p10 <- imm "arith.muli" sr0 (gc_out_w c) ;; p20 <- ib "arith.addi" p10 sc0 ;;
      pos0 <- (match gc_epi c with Some _ => ib "arith.addi" (ge_obase ep) p20 | None => ret p20 end) ;;
      if tgc_pair_vec c then
        pos1 <- (match gc_epi c with Some _ => imm "arith.addi" pos0 1 | None => ret pos0 end) ;;
        ret (ok0, p20, pos0, ok0, p20, pos1)
      else
        n1_32 <- tg_i32imm "arith.addi" n0_32 1 ;;
        sr1_32 <- tg_i32imm "arith.divui" n1_32 (gc_cols c) ;;
        sc1_32 <- tg_i32imm "arith.remui" n1_32 (gc_cols c) ;;
        sr1 <- tg_i32_idx sr1_32 ;; sc1 <- tg_i32_idx sc1_32 ;;
        rin1 <- cmpimm ULt sr1 (gc_trows c) ;;
        oh0_1 <- ib "arith.addi" (ge_oh0 ep) sr1 ;; ow0_1 <- ib "arith.addi" (ge_ow0 ep) sc1 ;;
        hin1 <- cmpimm ULt oh0_1 (gc_out_h c) ;; win1 <- cmpimm ULt ow0_1 (gc_out_w c) ;;
        k11 <- bin "arith.andi" i1t rin1 hin1 ;; ok1 <- bin "arith.andi" i1t k11 win1 ;;
        p11 <- imm "arith.muli" sr1 (gc_out_w c) ;; p21 <- ib "arith.addi" p11 sc1 ;;
        pos1 <- (match gc_epi c with Some _ => ib "arith.addi" (ge_obase ep) p21 | None => ret p21 end) ;;
        ret (ok0, p20, pos0, ok1, p21, pos1)) (seq 0 ntl) ;;
  mfor mt (fun i => mfor 2 (fun hh =>
    oc <- tg_addimm wmg (16 * i + 8 * hh) ;;
    row <- ib "arith.addi" (ge_tbo ep) oc ;;
    ra0 <- cmp ULt idx row (gc_rows c) ;;
    ract <- (if tgc_partialb c then
               rac <- cmpimm ULt oc (gc_oc c) ;; bin "arith.andi" i1t ra0 rac
             else ret ra0) ;;
    row_body <- region (
      ch <- (if tgc_multib c then ib "arith.addi" oc (ge_tcb ep) else ret oc) ;;
      bw <- (match gc_bias c with
             | Some (b_id, b_ty, _) =>
                 v <- op1 "memref.load" f32t [(b_id, b_ty); (ch, idx)] [] ;;
                 ret (Some v)
             | None => ret None
             end) ;;
      go <- imm "arith.muli" row (tgc_out_plane c) ;;
      gp <- ib "arith.addi" go (ge_obase ep) ;;
      mfor ntl (fun j =>
        let '(((((ok0, p20), pos0), ok1), p21), pos1) := nth j col_info (((((0, 0), 0), 0), 0), 0) in
        let a0 := nth ((i * ntl + j) * 4 + 2 * hh) acc 0 in
        let a1 := nth ((i * ntl + j) * 4 + 2 * hh + 1) acc 0 in
        gi0 <- ib "arith.addi" gp p20 ;;
        if tgc_pair_vec c then
          gen_gstore_pair_mode c iv lits bw use_vec ok0 ok0 a0 a1 row pos0 pos1 ch gi0 None
        else
          gi1 <- ib "arith.addi" gp p21 ;;
          gen_gstore_pair_mode c iv lits bw false ok0 ok1 a0 a1 row pos0 pos1 ch gi0 (Some gi1))) ;;
    emit (AsyncLocalIf (vreg ract) (snd row_body)))).

(** Coalesced SMEM output-transpose epilogue reusing ring slots [(qh, i)] after [wait_group 0]:
    zero extra SMEM, zero extra K-loop live registers, 128-byte coalesced row stores. *)
Definition gen_gepilogue_ostage_wr (c : tgc) (iv : ginit) (acc : list nat) (hh : nat) : M async_mlir_stmt :=
  let mt := tgc_mt c in
  let ntl := tgc_ntl c in
  let nqh := ntl / 4 in
  let band := tgc_os_band c in
  w0 <- region (ow0 <- imm "arith.muli" (gi_tid iv) 4 ;; icast ow0 i64t) ;;
  let '(os_wr, w0_sc) := w0 in
  st_list <- mmap (fun idx_p =>
    let i := idx_p / nqh in let qh := idx_p mod nqh in
    pre <- region (
      mmap (fun k =>
        let ql := k / 2 in let p := k mod 2 in
        let q := 4 * qh + ql in
        let a := nth ((i * ntl + q) * 4 + 2 * hh + p) acc 0 in
        b <- op1 "arith.bitcast" i32t [(a, f32t)] [] ;;
        ret (b, mk_cp_line (vreg os_wr) (k * band) 512 ""%string 4 None [])) (seq 0 8)) ;;
    let '(ws_all, sc) := pre in
    match ws_all with
    | hd_w :: tl_w =>
        tg <- tagq ;;
        ret (AsyncSeq sc (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref qh i) hd_w tl_w)))
    | [] => ret sc
    end) (seq 0 (mt * nqh)) ;;
  ret (AsyncSeq w0_sc (fold_right AsyncSeq AsyncSkip st_list)).

Definition gen_gepilogue_ostage_rd_pair (c : tgc) (iv : ginit) (tt : gtile) (hh : nat) : M unit :=
  let mt := tgc_mt c in
  let nqh := tgc_ntl c / 4 in
  let band := tgc_os_band c in
  let rspan := 6 * band + 416 in
  ep <- gen_gtile_epi c iv (gt_tile tt) ;;
  lane <- imm "arith.remui" (gi_tid iv) 32 ;;
  warp <- imm "arith.divui" (gi_tid iv) 32 ;;
  lhi <- imm "arith.divui" lane 16 ;;
  llo <- imm "arith.remui" lane 16 ;;
  l2 <- imm "arith.muli" llo 2 ;;
  ql <- imm "arith.divui" llo 4 ;;
  tl <- imm "arith.remui" llo 4 ;;
  w32 <- imm "arith.muli" warp 32 ;; lhi4 <- imm "arith.muli" lhi 4 ;;
  r1 <- ib "arith.addi" w32 lhi4 ;; r2 <- ib "arith.addi" r1 tl ;;
  rb1 <- imm "arith.muli" r2 4 ;;
  rb2 <- imm "arith.muli" ql (2 * band) ;;
  rb <- ib "arith.addi" rb2 rb1 ;;
  os_rd <- icast rb i64t ;;
  col0 <- ib "arith.addi" (gi_wnr iv) l2 ;;
  mfor mt (fun i => mfor 4 (fun r =>
    rl <- tg_addimm lhi (16 * i + 8 * hh + 2 * r) ;;
    oc <- ib "arith.addi" (gi_wmr iv) rl ;;
    row <- ib "arith.addi" (ge_tbo ep) oc ;;
    ra0 <- cmp ULt idx row (gc_rows c) ;;
    ract <- (if tgc_partialb c then
               rac <- cmpimm ULt oc (gc_oc c) ;; bin "arith.andi" i1t ra0 rac
             else ret ra0) ;;
    ch <- (if tgc_multib c then ib "arith.addi" oc (ge_tcb ep) else ret oc) ;;
    go <- imm "arith.muli" row (tgc_out_plane c) ;;
    gp <- ib "arith.addi" go (ge_obase ep) ;;
    mfor nqh (fun qh =>
      let rbase := 32 * r in
      d0 <- fresh ;; t0 <- tagq ;;
      emit (AsyncNvvm (NvvmSmemLoadAt t0 d0 (mk_smem_slot_ref qh i)
              (mk_cp_line (vreg os_rd) rbase rspan ""%string 4 None []))) ;;;
      f0 <- op1 "arith.bitcast" f32t [(d0, i32t)] [] ;;
      d1 <- fresh ;; t1 <- tagq ;;
      emit (AsyncNvvm (NvvmSmemLoadAt t1 d1 (mk_smem_slot_ref qh i)
              (mk_cp_line (vreg os_rd) (rbase + band) rspan ""%string 4 None []))) ;;;
      f1 <- op1 "arith.bitcast" f32t [(d1, i32t)] [] ;;
      col_loc <- tg_addimm col0 (32 * qh) ;;
      ow <- ib "arith.addi" (ge_ow0 ep) col_loc ;;
      win <- cmpimm ULt ow (gc_out_w c) ;;
      cond <- bin "arith.andi" i1t ract win ;;
      gi0 <- ib "arith.addi" gp col_loc ;;
      st_body <- region (
        vals <- (match gc_bias c with
                 | Some (b_id, b_ty, _) =>
                     bw <- op1 "memref.load" f32t [(b_id, b_ty); (ch, idx)] [] ;;
                     v0 <- bin "arith.addf" f32t f0 bw ;;
                     v1 <- bin "arith.addf" f32t f1 bw ;;
                     ret (v0, v1)
                 | None => ret (f0, f1)
                 end) ;;
        tg <- tagq ;;
        emit (AsyncNvvm (NvvmGlobalVecStore tg [fst vals; snd vals] (gc_o c) (gc_oty c) (gc_otext c) gi0 8))) ;;
      emit (AsyncLocalIf (vreg cond) (snd st_body))))).

Definition gen_gepilogue_ostage_rd_sca (c : tgc) (iv : ginit) (tt : gtile) (hh : nat) : M unit :=
  let mt := tgc_mt c in
  let nqh := tgc_ntl c / 4 in
  let band := tgc_os_band c in
  let rspan := 7 * band + 400 in
  ep <- gen_gtile_epi c iv (gt_tile tt) ;;
  lane <- imm "arith.remui" (gi_tid iv) 32 ;;
  warp <- imm "arith.divui" (gi_tid iv) 32 ;;
  ql <- imm "arith.divui" lane 8 ;;
  l8 <- imm "arith.remui" lane 8 ;;
  tl <- imm "arith.divui" l8 2 ;;
  pl <- imm "arith.remui" lane 2 ;;
  q2 <- imm "arith.muli" ql 2 ;; qp <- ib "arith.addi" q2 pl ;;
  w32 <- imm "arith.muli" warp 32 ;; wt <- ib "arith.addi" w32 tl ;;
  rb1 <- imm "arith.muli" wt 4 ;;
  rb2 <- imm "arith.muli" qp band ;;
  rb <- ib "arith.addi" rb2 rb1 ;;
  os_rd <- icast rb i64t ;;
  col0 <- ib "arith.addi" (gi_wnr iv) lane ;;
  mfor mt (fun i => mfor 8 (fun r =>
    oc <- tg_addimm (gi_wmr iv) (16 * i + 8 * hh + r) ;;
    row <- ib "arith.addi" (ge_tbo ep) oc ;;
    ra0 <- cmp ULt idx row (gc_rows c) ;;
    ract <- (if tgc_partialb c then
               rac <- cmpimm ULt oc (gc_oc c) ;; bin "arith.andi" i1t ra0 rac
             else ret ra0) ;;
    ch <- (if tgc_multib c then ib "arith.addi" oc (ge_tcb ep) else ret oc) ;;
    go <- imm "arith.muli" row (tgc_out_plane c) ;;
    gp <- ib "arith.addi" go (ge_obase ep) ;;
    mfor nqh (fun qh =>
      let rbase := 16 * r in
      d0 <- fresh ;; t0 <- tagq ;;
      emit (AsyncNvvm (NvvmSmemLoadAt t0 d0 (mk_smem_slot_ref qh i)
              (mk_cp_line (vreg os_rd) rbase rspan ""%string 4 None []))) ;;;
      f0 <- op1 "arith.bitcast" f32t [(d0, i32t)] [] ;;
      col_loc <- tg_addimm col0 (32 * qh) ;;
      ow <- ib "arith.addi" (ge_ow0 ep) col_loc ;;
      win <- cmpimm ULt ow (gc_out_w c) ;;
      cond <- bin "arith.andi" i1t ract win ;;
      gi0 <- ib "arith.addi" gp col_loc ;;
      st_body <- region (
        v0 <- (match gc_bias c with
               | Some (b_id, b_ty, _) =>
                   bw <- op1 "memref.load" f32t [(b_id, b_ty); (ch, idx)] [] ;;
                   bin "arith.addf" f32t f0 bw
               | None => ret f0
               end) ;;
        emit (AsyncPrim (mkp "memref.store" [(v0, f32t); (gc_o c, gc_oty c); (gi0, idx)] [] []))) ;;
      emit (AsyncLocalIf (vreg cond) (snd st_body))))).

Definition gen_gepilogue_ostage_rd (c : tgc) (iv : ginit) (tt : gtile) (hh : nat) : M async_mlir_stmt :=
  if tgc_pair_vec c then
    bv <- region (gen_gepilogue_ostage_rd_pair c iv tt hh) ;;
    bs <- region (gen_gepilogue_ostage_rd_sca c iv tt hh) ;;
    ret (AsyncBranchIf (vreg (gi_o8 iv)) (snd bv) (Some (snd bs)))
  else
    bs <- region (gen_gepilogue_ostage_rd_sca c iv tt hh) ;;
    ret (snd bs).

(** Single-row coalesced [STG.E.64] (up to 256 contiguous bytes/row) when [4 <= ntl <= 8]:
    statically disjoint 512B bands [k = 2*q + p] with 1-op XOR swizzle [(tid xor (4*q)) * 4]
    for 0/32 bank conflicts on both writes and reads; uses [(1, i)] when [ntl * 1024 <= sb_bytes],
    else splits [q = 0..3] in [(0, i)] and [q = 4..ntl-1] in [(1, i)]. *)
Definition gen_gepilogue_ostage_wr16 (c : tgc) (iv : ginit) (acc : list nat) (hh : nat) : M async_mlir_stmt :=
  let mt := tgc_mt c in
  let ntl := tgc_ntl c in
  let split := tgc_os_pair32_split c in
  w0 <- region (
    mmap (fun q =>
      x <- (if Nat.eqb q 0 then ret (gi_tid iv) else c4q <- kidx (4 * q) ;; ib "arith.xori" (gi_tid iv) c4q) ;;
      b <- imm "arith.muli" x 4 ;;
      icast b i64t) (seq 0 ntl)) ;;
  let '(wr_offs, w0_sc) := w0 in
  let emit_slot (buf i q0 qn : nat) : M async_mlir_stmt :=
    pre <- region (
      mmap (fun k =>
        let ql := k / 2 in let p := k mod 2 in
        let q := q0 + ql in
        let a := nth ((i * ntl + q) * 4 + 2 * hh + p) acc 0 in
        b <- op1 "arith.bitcast" i32t [(a, f32t)] [] ;;
        ret (b, mk_cp_line (vreg (nth q wr_offs 0)) (k * 512) 512 ""%string 4 None [])) (seq 0 (2 * qn))) ;;
    let '(ws_all, sc) := pre in
    match ws_all with
    | hd_w :: tl_w =>
        tg <- tagq ;;
        ret (AsyncSeq sc (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref buf i) hd_w tl_w)))
    | [] => ret sc
    end in
  st_list <- mmap (fun i =>
    if split then
      s0 <- emit_slot 0 i 0 4 ;;
      s1 <- emit_slot 1 i 4 (ntl - 4) ;;
      ret (AsyncSeq s0 s1)
    else
      emit_slot 1 i 0 ntl) (seq 0 mt) ;;
  ret (AsyncSeq w0_sc (fold_right AsyncSeq AsyncSkip st_list)).

Definition gen_gepilogue_ostage_rd16_mode (c : tgc) (iv : ginit) (tt : gtile) (hh : nat) (vec8 : bool) : M unit :=
  let mt := tgc_mt c in
  let ntl := tgc_ntl c in
  let split := tgc_os_pair32_split c in
  let rspan := (2 * ntl - 1) * 512 in
  let rspan1 := (2 * (ntl - 4) - 1) * 512 in
  ep <- gen_gtile_epi c iv (gt_tile tt) ;;
  lane <- imm "arith.remui" (gi_tid iv) 32 ;;
  ql <- imm "arith.divui" lane 4 ;;
  ql_lo <- (if split then cmpimm ULt ql 4 else ret (gi_tru iv)) ;;
  ql_eff <- (if split then imm "arith.remui" ql 4 else ret ql) ;;
  q1024 <- imm "arith.muli" ql_eff 1024 ;;
  rd_offs <- mmap (fun r =>
    x <- (if Nat.eqb r 0 then ret (gi_tid iv) else c4r <- kidx (4 * r) ;; ib "arith.xori" (gi_tid iv) c4r) ;;
    b <- imm "arith.muli" x 4 ;;
    rb <- ib "arith.addi" q1024 b ;;
    icast rb i64t) (seq 0 8) ;;
  l2 <- imm "arith.muli" lane 2 ;;
  col_loc <- ib "arith.addi" (gi_wnr iv) l2 ;;
  ow <- ib "arith.addi" (ge_ow0 ep) col_loc ;;
  win0 <- cmpimm ULt ow (gc_out_w c) ;;
  win <- (if Nat.ltb ntl 8 then
            lin <- cmpimm ULt lane (4 * ntl) ;; bin "arith.andi" i1t win0 lin
          else ret win0) ;;
  row0_oc <- tg_addimm (gi_wmr iv) (8 * hh) ;;
  row0 <- ib "arith.addi" (ge_tbo ep) row0_oc ;;
  go0 <- imm "arith.muli" row0 (tgc_out_plane c) ;;
  gp0 <- ib "arith.addi" go0 (ge_obase ep) ;;
  gp_base <- ib "arith.addi" gp0 col_loc ;;
  mfor mt (fun i => mfor 8 (fun r =>
    let dr := 16 * i + r in
    let os_rd := nth r rd_offs 0 in
    oc <- tg_addimm row0_oc dr ;;
    row <- tg_addimm row0 dr ;;
    ra0 <- cmp ULt idx row (gc_rows c) ;;
    ract <- (if tgc_partialb c then
               rac <- cmpimm ULt oc (gc_oc c) ;; bin "arith.andi" i1t ra0 rac
             else ret ra0) ;;
    ch <- (if tgc_multib c then ib "arith.addi" oc (ge_tcb ep) else ret oc) ;;
    let rd_pair (poff : nat) : M nat :=
      if split then
        da <- fresh ;; ta <- tagq ;;
        emit (AsyncNvvm (NvvmSmemLoadAt ta da (mk_smem_slot_ref 0 i)
                (mk_cp_line (vreg os_rd) poff 3584 ""%string 4 None []))) ;;;
        db <- fresh ;; tb <- tagq ;;
        emit (AsyncNvvm (NvvmSmemLoadAt tb db (mk_smem_slot_ref 1 i)
                (mk_cp_line (vreg os_rd) poff rspan1 ""%string 4 None []))) ;;;
        sel i32t ql_lo da db
      else
        d <- fresh ;; tg <- tagq ;;
        emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 i)
                (mk_cp_line (vreg os_rd) poff rspan ""%string 4 None []))) ;;;
        ret d in
    d0 <- rd_pair 0 ;;
    f0 <- op1 "arith.bitcast" f32t [(d0, i32t)] [] ;;
    d1 <- rd_pair 512 ;;
    f1 <- op1 "arith.bitcast" f32t [(d1, i32t)] [] ;;
    cond <- bin "arith.andi" i1t ract win ;;
    gi0 <- tg_addimm gp_base (dr * tgc_out_plane c) ;;
    st_body <- region (
      vals <- (match gc_bias c with
               | Some (b_id, b_ty, _) =>
                   bw <- op1 "memref.load" f32t [(b_id, b_ty); (ch, idx)] [] ;;
                   v0 <- bin "arith.addf" f32t f0 bw ;;
                   v1 <- bin "arith.addf" f32t f1 bw ;;
                   ret (v0, v1)
               | None => ret (f0, f1)
               end) ;;
      if vec8 then
        tg <- tagq ;;
        emit (AsyncNvvm (NvvmGlobalVecStore tg [fst vals; snd vals] (gc_o c) (gc_oty c) (gc_otext c) gi0 8))
      else
        gi1 <- imm "arith.addi" gi0 1 ;;
        emit (AsyncPrim (mkp "memref.store" [(fst vals, f32t); (gc_o c, gc_oty c); (gi0, idx)] [] [])) ;;;
        emit (AsyncPrim (mkp "memref.store" [(snd vals, f32t); (gc_o c, gc_oty c); (gi1, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg cond) (snd st_body)))).

Definition gen_gepilogue_ostage_rd16 (c : tgc) (iv : ginit) (tt : gtile) (hh : nat) : M async_mlir_stmt :=
  bv <- region (gen_gepilogue_ostage_rd16_mode c iv tt hh true) ;;
  bs <- region (gen_gepilogue_ostage_rd16_mode c iv tt hh false) ;;
  ret (AsyncBranchIf (vreg (gi_o8 iv)) (snd bv) (Some (snd bs))).

Definition gen_gepilogue_ostage (c : tgc) (iv : ginit) (tt : gtile) (acc : list nat) : M async_mlir_stmt :=
  if tgc_os_pair32 c then
    wr0 <- gen_gepilogue_ostage_wr16 c iv acc 0 ;;
    rd0 <- gen_gepilogue_ostage_rd16 c iv tt 0 ;;
    wr1 <- gen_gepilogue_ostage_wr16 c iv acc 1 ;;
    rd1 <- gen_gepilogue_ostage_rd16 c iv tt 1 ;;
    let pass0 := AsyncSeq AsyncSkip (AsyncSeq sbar (AsyncSeq wr0 (AsyncSeq sbar rd0))) in
    ret (AsyncSeq pass0 (AsyncSeq sbar (AsyncSeq wr1 (AsyncSeq sbar rd1))))
  else
    wr0 <- gen_gepilogue_ostage_wr c iv acc 0 ;;
    rd0 <- gen_gepilogue_ostage_rd c iv tt 0 ;;
    wr1 <- gen_gepilogue_ostage_wr c iv acc 1 ;;
    rd1 <- gen_gepilogue_ostage_rd c iv tt 1 ;;
    let pass0 := AsyncSeq AsyncSkip (AsyncSeq sbar (AsyncSeq wr0 (AsyncSeq sbar rd0))) in
    ret (AsyncSeq pass0 (AsyncSeq sbar (AsyncSeq wr1 (AsyncSeq sbar rd1)))).

Definition gen_gepilogue (c : tgc) (iv : ginit) (tt : gtile) (acc : list nat) : M unit :=
  if tgc_pair_vec c then
    th <- region (gen_gepilogue_body c iv tt acc true) ;;
    el <- region (gen_gepilogue_body c iv tt acc false) ;;
    emit (AsyncBranchIf (vreg (gi_o8 iv)) (snd th) (Some (snd el)))
  else
    gen_gepilogue_body c iv tt acc false.

(** ** Exact fallback (source-order FMA chain for guarded tiles that fail the guard) *)
Definition gen_gfallback (c : tgc) (iv : ginit) (tt : gtile) : M unit :=
  ep <- gen_gtile_epi c iv (gt_tile tt) ;;
  fend <- kidx ((gc_mblock c * gc_slots c + tgc_nt - 1) / tgc_nt) ;;
  cterms <- kidx (tgc_terms c) ;;
  j <- fresh ;;
  outer <- region (
    fj <- imm "arith.muli" j tgc_nt ;;
    fe <- ib "arith.addi" fj (gi_tid iv) ;;
    fin_e <- cmpimm ULt fe (gc_mblock c * gc_slots c) ;;
    fm <- imm "arith.divui" fe (gc_slots c) ;;
    fn <- imm "arith.remui" fe (gc_slots c) ;;
    fr <- imm "arith.divui" fn (gc_cols c) ;;
    fc <- imm "arith.remui" fn (gc_cols c) ;;
    frin <- cmpimm ULt fr (gc_trows c) ;;
    foh <- ib "arith.addi" (ge_oh0 ep) fr ;;
    fow <- ib "arith.addi" (ge_ow0 ep) fc ;;
    fhin <- cmpimm ULt foh (gc_out_h c) ;;
    fwin <- cmpimm ULt fow (gc_out_w c) ;;
    frow <- ib "arith.addi" (ge_tbo ep) fm ;;
    fra0 <- cmp ULt idx frow (gc_rows c) ;;
    fract <- (if tgc_partialb c then
                frac <- cmpimm ULt fm (gc_oc c) ;; bin "arith.andi" i1t fra0 frac
              else ret fra0) ;;
    fk0 <- bin "arith.andi" i1t fin_e frin ;;
    fk1 <- bin "arith.andi" i1t fk0 fhin ;;
    fk2 <- bin "arith.andi" i1t fk1 fwin ;;
    fok <- bin "arith.andi" i1t fk2 fract ;;
    body <- region (
      fmc <- (if tgc_multib c then ib "arith.addi" fm (ge_tcb ep) else ret fm) ;;
      fwb <- imm "arith.muli" fmc (if gc_flipped c then tgc_taps c else tgc_terms c) ;;
      fxb <- imm "arith.muli" (ge_tb ep) (gc_ic c * tgc_plane c) ;;
      fk <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
      inner <- region (
        fic <- imm "arith.divui" fk (tgc_taps c) ;;
        ftap <- imm "arith.remui" fk (tgc_taps c) ;;
        fkw <- imm "arith.remui" ftap (gc_kw c) ;;
        fkr <- imm "arith.divui" ftap (gc_kw c) ;;
        fkh <- imm "arith.remui" fkr (gc_kh c) ;;
        fkd <- imm "arith.divui" fkr (gc_kh c) ;;
        fa1 <- imm "arith.muli" fic (tgc_plane c) ;;
        xinfo <- (if tgc_affineb c then
                    fd0 <- tg_mulimm (ge_tod ep) (gc_sd c) ;; fd1 <- tg_mulimm fkd (gc_dd c) ;;
                    fd2 <- ib "arith.addi" fd0 fd1 ;; fcd <- tg_subimm fd2 (gc_pd c) ;;
                    fh0 <- tg_mulimm foh (gc_sh c) ;; fh1 <- tg_mulimm fkh (gc_dh c) ;;
                    fh2 <- ib "arith.addi" fh0 fh1 ;; fch <- tg_subimm fh2 (gc_ph c) ;;
                    fw0 <- tg_mulimm fow (gc_sw c) ;; fw1 <- tg_mulimm fkw (gc_dw c) ;;
                    fw2 <- ib "arith.addi" fw0 fw1 ;; fcw <- tg_subimm fw2 (gc_pw_pad c) ;;
                    fdi <- cmpimm ULt fcd (gc_depth c) ;;
                    fhi <- cmpimm ULt fch (gc_height c) ;;
                    fwi0 <- cmpimm ULt fcw (gc_width c) ;;
                    fin1 <- bin "arith.andi" i1t fdi fhi ;;
                    fin <- bin "arith.andi" i1t fin1 fwi0 ;;
                    fa2 <- imm "arith.muli" fcd (tgc_hw c) ;;
                    fa3 <- imm "arith.muli" fch (gc_width c) ;;
                    fa4 <- ib "arith.addi" fxb fa1 ;; fa5 <- ib "arith.addi" fa4 fa2 ;;
                    fa6 <- ib "arith.addi" fa5 fa3 ;; fxa <- ib "arith.addi" fa6 fcw ;;
                    fxi <- sel idx fin fxa fxb ;;
                    ret (fxi, Some fin)
                  else
                    fcd <- ib "arith.addi" (ge_tod ep) fkd ;;
                    fa2 <- imm "arith.muli" fcd (tgc_hw c) ;;
                    fch <- ib "arith.addi" foh fkh ;;
                    fa3 <- imm "arith.muli" fch (gc_width c) ;;
                    fcw <- ib "arith.addi" fow fkw ;;
                    fa4 <- ib "arith.addi" fxb fa1 ;; fa5 <- ib "arith.addi" fa4 fa2 ;;
                    fa6 <- ib "arith.addi" fa5 fa3 ;; fxi <- ib "arith.addi" fa6 fcw ;;
                    ret (fxi, None)) ;;
        let '(fxi, fin_opt) := xinfo in
        fwi <- (if gc_flipped c then
                  flq <- imm "arith.muli" fic (gc_oc c * tgc_taps c) ;;
                  ct1 <- kidx (tgc_taps c - 1) ;; flf <- ib "arith.subi" ct1 ftap ;;
                  fl1 <- ib "arith.addi" fwb flq ;; ib "arith.addi" fl1 flf
                else ib "arith.addi" fwb fk) ;;
        fwf <- op1 "memref.load" f32t [(gc_w c, gc_wty c); (fwi, idx)] [] ;;
        fwbits <- op1 "arith.bitcast" i32t [(fwf, f32t)] [] ;;
        fwv <- tg_rna_full (gi_wmag iv) (gi_winf iv) (gi_whalf iv) (gi_wkeep iv) (gi_wnan iv) fwbits ;;
        fxf <- op1 "memref.load" f32t [(gc_x c, gc_xty c); (fxi, idx)] [] ;;
        fxbits <- op1 "arith.bitcast" i32t [(fxf, f32t)] [] ;;
        fxv <- tg_rna_full (gi_wmag iv) (gi_winf iv) (gi_whalf iv) (gi_wkeep iv) (gi_wnan iv) fxbits ;;
        fnx <- op1 "math.fma" f32t [(fwv, f32t); (fxv, f32t); (facc, f32t)] [] ;;
        match fin_opt with
        | Some fin => sel f32t fin fnx facc
        | None => ret fnx
        end) ;;
      emit (AsyncFor (vreg fk) "%c0"%string (vreg cterms) "%c1"%string
              [LaAcc facc (gi_fz iv) (fst inner) fsum f32t] (snd inner)) ;;;
      fgo <- imm "arith.muli" frow (tgc_out_plane c) ;;
      fg1 <- ib "arith.addi" fgo (ge_obase ep) ;;
      fp1 <- imm "arith.muli" fr (gc_out_w c) ;;
      fp2 <- ib "arith.addi" fp1 fc ;;
      fgi <- ib "arith.addi" fg1 fp2 ;;
      val <- (match gc_bias c with
              | Some (b_id, b_ty, _) =>
                  bw <- op1 "memref.load" f32t [(b_id, b_ty); (fmc, idx)] [] ;;
                  bin "arith.addf" f32t fsum bw
              | None => ret fsum
              end) ;;
      emit (AsyncPrim (mkp "memref.store" [(val, f32t); (gc_o c, gc_oty c); (fgi, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg fok) (snd body))) ;;
  emit (AsyncFor (vreg j) "%c0"%string (vreg fend) "%c1"%string [] (snd outer)).

(** ** The ring tile *)
Definition tgc_mk_accs (inits : list nat) : M (list (nat * nat)) :=
  mmap (fun _ => a <- fresh ;; o <- fresh ;; ret (a, o)) inits.

Definition tgc_la (inits nexts : list nat) (ao : list (nat * nat)) (ty : normalized_type) : list loop_arg :=
  map (fun x => let '((init, next), (a, o)) := x in LaAcc a init next o ty) (combine (combine inits nexts) ao).

Definition tgc_ga_mk (g0 : option (nat * nat)) : M (option ((nat * nat) * (nat * nat))) :=
  match g0 with
  | Some _ => a1 <- fresh ;; o1 <- fresh ;; a2 <- fresh ;; o2 <- fresh ;; ret (Some ((a1, o1), (a2, o2)))
  | None => ret None
  end.

Definition tgc_ga_in (ga : option ((nat * nat) * (nat * nat))) : option (nat * nat) :=
  option_map (fun p => (fst (fst p), fst (snd p))) ga.

Definition tgc_ga_out (ga : option ((nat * nat) * (nat * nat))) : option (nat * nat) :=
  option_map (fun p => (snd (fst p), snd (snd p))) ga.

Definition tgc_ga_la (ga : option ((nat * nat) * (nat * nat))) (g0 gn : option (nat * nat)) : list loop_arg :=
  match ga, g0, gn with
  | Some ((a1, o1), (a2, o2)), Some (i1, i2), Some (n1, n2) =>
      [LaAcc a1 i1 n1 o1 i32t; LaAcc a2 i2 n2 o2 i32t]
  | _, _, _ => []
  end.

Definition gen_gseg (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec prerounded : bool)
    (ub : nat) (a0 : list nat) (g0 : option (nat * nat))
    : M (ring_seg * list nat * option (nat * nat)) :=
  ch <- fresh ;;
  aa <- tgc_mk_accs a0 ;;
  ga <- tgc_ga_mk g0 ;;
  rw <- region (
    fr0 <- gen_gfrags c iv prerounded (ret ch) None 0 0 (tgc_ga_in ga) ;;
    Y0 <- gen_gmma c iv (fst fr0) (map fst aa) ;;
    fr1 <- gen_gfrags c iv prerounded (ret ch) None 1 0 (snd fr0) ;;
    Y1 <- gen_gmma c iv (fst fr1) Y0 ;;
    ret (Y1, snd fr1)) ;;
  let '((Y1, g2), rws) := rw in
  g <- (if Nat.leb (tgc_ns c) (tgc_chunks c) then
          gp <- region (
            chn <- imm "arith.addi" ch (tgc_ns c - 1) ;;
            flive <- cmpimm ULt chn (tgc_chunks c) ;;
            ret (chn, flive)) ;;
          let '((chn, flive), gpre) := gp in
          gb <- gen_ggroup_body c iv tt vec dyn_vec (ret chn) (tgc_ns c - 1) ;;
          ret (AsyncSeq gpre (AsyncSeq (AsyncBranchIf (vreg flive) gb None) tgc_commit))
        else ret tgc_empty_group) ;;
  let args := tgc_la a0 Y1 aa f32t ++ tgc_ga_la ga g0 g2 in
  ret (RSeg1Pre (vreg ch) (vreg ub) args rws g AsyncSkip, map snd aa, tgc_ga_out ga).

(** Static-stage [ns]-unrolled steady segment (non-prefetched): zero dynamic stage mod, zero [flive] branch,
    and loop-invariant [koff] whenever [ns mod period = 0]. *)
Fixpoint gen_gseg_n_wins (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec prerounded : bool)
    (ch : nat) (us : list nat) (Y : list nat) (G : option (nat * nat))
    : M (list (async_mlir_stmt * async_mlir_stmt * async_mlir_stmt) * list nat * option (nat * nat)) :=
  match us with
  | [] => ret ([], Y, G)
  | u :: rest =>
      let ns := tgc_ns c in
      let per := tgc_koff_period c in
      let s0 := u mod ns in
      let s_last := (u + ns - 1) mod ns in
      let r_u := if Nat.eqb (ns mod per) 0 then Some u else None in
      rw <- region (
        fr0 <- gen_gfrags c iv prerounded (tg_addimm ch u) r_u 0 s0 G ;;
        Y0 <- gen_gmma c iv (fst fr0) Y ;;
        fr1 <- gen_gfrags c iv prerounded (tg_addimm ch u) r_u 1 s0 (snd fr0) ;;
        Y1 <- gen_gmma c iv (fst fr1) Y0 ;;
        ret (Y1, snd fr1)) ;;
      let '((Y1, g1), rws) := rw in
      g <- gen_ggroup c iv tt vec dyn_vec (imm "arith.addi" ch (u + ns - 1)) s_last ;;
      tl <- gen_gseg_n_wins c iv tt vec dyn_vec prerounded ch rest Y1 g1 ;;
      let '((ws, Yf), Gf) := tl in
      ret ((rws, g, AsyncSkip) :: ws, Yf, Gf)
  end.

Definition gen_gseg_n (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec prerounded : bool)
    (ub : nat) (a0 : list nat) (g0 : option (nat * nat))
    : M (ring_seg * list nat * option (nat * nat)) :=
  ch <- fresh ;;
  aa <- tgc_mk_accs a0 ;;
  ga <- tgc_ga_mk g0 ;;
  res <- gen_gseg_n_wins c iv tt vec dyn_vec prerounded ch (seq 0 (tgc_ns c)) (map fst aa) (tgc_ga_in ga) ;;
  let '((wins, Yf), Gf) := res in
  let args := tgc_la a0 Yf aa f32t ++ tgc_ga_la ga g0 Gf in
  ret (RSegNPre (tgc_ns c) (vreg ch) (vreg ub) (vreg (gi_cns iv)) args wins, map snd aa, tgc_ga_out ga).

(** Read-ahead prefetched segments for 4-stage [tgc_pipeb] tiles: carries step-0 fragments across the barrier. *)
Definition gen_gseg_pref (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec prerounded : bool)
    (ub : nat) (a0 f0 : list nat) (g0 : option (nat * nat))
    : M (ring_seg * list nat * list nat * option (nat * nat)) :=
  ch <- fresh ;;
  aa <- tgc_mk_accs a0 ;;
  fa <- tgc_mk_accs f0 ;;
  ga <- tgc_ga_mk g0 ;;
  rw <- region (
    fr1 <- gen_gfrags c iv prerounded (ret ch) None 1 0 (tgc_ga_in ga) ;;
    Y0 <- gen_gmma c iv (map fst fa) (map fst aa) ;;
    ret (fst fr1, Y0, snd fr1)) ;;
  let '((F1, Y0, g1), rws) := rw in
  g <- (gp <- region (
          chn <- imm "arith.addi" ch (tgc_ns c - 1) ;;
          flive <- cmpimm ULt chn (tgc_chunks c) ;;
          ret (chn, flive)) ;;
        let '((chn, flive), gpre) := gp in
        gb <- gen_ggroup_body c iv tt vec dyn_vec (ret chn) (tgc_ns c - 1) ;;
        ret (AsyncSeq gpre (AsyncSeq (AsyncBranchIf (vreg flive) gb None) tgc_commit))) ;;
  rn <- region (
    fr0 <- gen_gfrags c iv prerounded (imm "arith.addi" ch 1) None 0 1 g1 ;;
    Y1 <- gen_gmma c iv F1 Y0 ;;
    ret (fst fr0, Y1, snd fr0)) ;;
  let '((Fnext, Y1, g2), rns) := rn in
  let args := tgc_la a0 Y1 aa f32t ++ tgc_ga_la ga g0 g2 ++ tgc_la f0 Fnext fa i32t in
  ret (RSeg1Pre (vreg ch) (vreg ub) args rws g rns, map snd aa, map snd fa, tgc_ga_out ga).

Fixpoint gen_gseg_n_pref_wins (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec prerounded : bool)
    (ch : nat) (us : list nat) (F Y : list nat) (G : option (nat * nat))
    : M (list (async_mlir_stmt * async_mlir_stmt * async_mlir_stmt) * list nat * list nat * option (nat * nat)) :=
  match us with
  | [] => ret ([], F, Y, G)
  | u :: rest =>
      let ns := tgc_ns c in
      let per := tgc_koff_period c in
      let s0 := u mod ns in
      let s1 := (u + 1) mod ns in
      let s_last := (u + ns - 1) mod ns in
      let r_u := if Nat.eqb (ns mod per) 0 then Some u else None in
      let r_next := if Nat.eqb (ns mod per) 0 then Some (u + 1) else None in
      rw <- region (
        fr1 <- gen_gfrags c iv prerounded (tg_addimm ch u) r_u 1 s0 G ;;
        Y0 <- gen_gmma c iv F Y ;;
        ret (fst fr1, Y0, snd fr1)) ;;
      let '((F1, Y0, g1), rws) := rw in
      g <- gen_ggroup c iv tt vec dyn_vec (imm "arith.addi" ch (u + ns - 1)) s_last ;;
      rn <- region (
        fr0 <- gen_gfrags c iv prerounded (imm "arith.addi" ch (u + 1)) r_next 0 s1 g1 ;;
        Y1 <- gen_gmma c iv F1 Y0 ;;
        ret (fst fr0, Y1, snd fr0)) ;;
      let '((Fnext, Y1, g2), rns) := rn in
      tl <- gen_gseg_n_pref_wins c iv tt vec dyn_vec prerounded ch rest Fnext Y1 g2 ;;
      let '(((ws, Ff), Yf), Gf) := tl in
      ret ((rws, g, rns) :: ws, Ff, Yf, Gf)
  end.

Definition gen_gseg_n_pref (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec prerounded : bool)
    (ub : nat) (a0 f0 : list nat) (g0 : option (nat * nat))
    : M (ring_seg * list nat * list nat * option (nat * nat)) :=
  ch <- fresh ;;
  aa <- tgc_mk_accs a0 ;;
  fa <- tgc_mk_accs f0 ;;
  ga <- tgc_ga_mk g0 ;;
  res <- gen_gseg_n_pref_wins c iv tt vec dyn_vec prerounded ch (seq 0 (tgc_ns c)) (map fst fa) (map fst aa) (tgc_ga_in ga) ;;
  let '(((wins, Ff), Yf), Gf) := res in
  let args := tgc_la a0 Yf aa f32t ++ tgc_ga_la ga g0 Gf ++ tgc_la f0 Ff fa i32t in
  ret (RSegNPre (tgc_ns c) (vreg ch) (vreg ub) (vreg (gi_cns iv)) args wins, map snd aa, map snd fa, tgc_ga_out ga).

Definition gen_gring (c : tgc) (iv : ginit) (tt : gtile) (vec dyn_vec guarded prerounded : bool)
    : M (ring_tile * option (nat * list nat)) :=
  let ns := tgc_ns c in
  let chunks := tgc_chunks c in
  pro <- mmap (fun st =>
    if Nat.ltb st chunks then
      gen_ggroup c iv tt vec dyn_vec (kidx st) st
    else
      g_dead <- gen_ggroup c iv tt vec dyn_vec (kidx 0) st ;;
      ret (AsyncBranchIf (vreg (gi_fls iv)) g_dead (Some (tgc_zero_group (gi_wzero iv) st)))) (seq 0 (ns - 1)) ;;
  let g0 := if guarded then Some (gi_wzero iv, gi_wmask iv) else None in
  let a0 := repeat (gi_fz iv) (tgc_nacc c) in
  if tgc_use_prefetch c && (vec || dyn_vec) then
    r0 <- region (gen_gfrags c iv prerounded (kidx 0) (Some 0) 0 0 g0) ;;
    let '((f0, g0'), r0s) := r0 in
    segs_res <- (if tgc_use_segn c then
                   s1 <- gen_gseg_n_pref c iv tt vec dyn_vec prerounded (gi_ub_steady_n iv) a0 f0 g0' ;;
                   let '(((seg1, a1), f1), g1) := s1 in
                   s2 <- gen_gseg_pref c iv tt vec dyn_vec prerounded (gi_ub_pref iv) a1 f1 g1 ;;
                   let '(((seg2, a2), f2), g2) := s2 in
                   ret ([seg1; seg2], a2, f2, g2)
                 else
                   s2 <- gen_gseg_pref c iv tt vec dyn_vec prerounded (gi_ub_pref iv) a0 f0 g0' ;;
                   let '(((seg2, a2), f2), g2) := s2 in
                   ret ([seg2], a2, f2, g2)) ;;
    let '(((segs, alast), flast), glast) := segs_res in
    rp <- region (
            if Nat.eqb (tgc_ks_last c) 2 then
              fr1 <- gen_gfrags c iv prerounded (kidx (chunks - 1)) (Some (chunks - 1)) 1 0 glast ;;
              Y0 <- gen_gmma c iv flast alast ;;
              Y1 <- gen_gmma c iv (fst fr1) Y0 ;;
              ret (Y1, snd fr1)
            else
              Y0 <- gen_gmma c iv flast alast ;;
              ret (Y0, glast)) ;;
    let '((accs, gfin), rps) := rp in
    match gfin with
    | Some (gmax, gmin) =>
        ep <- region (
          ok_hi <- cmp ULt i32t gmax (gi_wlim2 iv) ;;
          ok_lo <- cmp UGe i32t gmin (gi_wsub2 iv) ;;
          bin "arith.andi" i1t ok_hi ok_lo) ;;
        ret (mk_rtile pro r0s segs rps (snd ep), Some (fst ep, accs))
    | None =>
        eps <- (if tgc_use_ostage c then gen_gepilogue_ostage c iv tt accs
                else ep <- region (gen_gepilogue c iv tt accs) ;; ret (snd ep)) ;;
        ret (mk_rtile pro r0s segs rps eps, None)
    end
  else
    segs_res <- (if tgc_use_segn c && vec then
                   s1 <- gen_gseg_n c iv tt vec dyn_vec prerounded (gi_ub_steady_n iv) a0 g0 ;;
                   let '((seg1, a1), g1) := s1 in
                   s2 <- gen_gseg c iv tt vec dyn_vec prerounded (gi_ub_drain iv) a1 g1 ;;
                   let '((seg2, a2), g2) := s2 in
                   ret ([seg1; seg2], a2, g2)
                 else
                   s2 <- gen_gseg c iv tt vec dyn_vec prerounded (gi_ub_drain iv) a0 g0 ;;
                   let '((seg2, a2), g2) := s2 in
                   ret ([seg2], a2, g2)) ;;
    let '((segs, alast), glast) := segs_res in
    rp <- (if Nat.eqb (tgc_ks_last c) 2 then
             ret ((alast, glast), AsyncSkip)
           else
             region (
               fr0 <- gen_gfrags c iv prerounded (kidx (chunks - 1)) (Some (chunks - 1)) 0 0 glast ;;
               Y0 <- gen_gmma c iv (fst fr0) alast ;;
               ret (Y0, snd fr0))) ;;
    let '((accs, gfin), rps) := rp in
    match gfin with
    | Some (gmax, gmin) =>
        ep <- region (
          ok_hi <- cmp ULt i32t gmax (gi_wlim2 iv) ;;
          ok_lo <- cmp UGe i32t gmin (gi_wsub2 iv) ;;
          bin "arith.andi" i1t ok_hi ok_lo) ;;
        ret (mk_rtile pro AsyncSkip segs rps (snd ep), Some (fst ep, accs))
    | None =>
        eps <- (if tgc_use_ostage c then gen_gepilogue_ostage c iv tt accs
                else ep <- region (gen_gepilogue c iv tt accs) ;; ret (snd ep)) ;;
        ret (mk_rtile pro AsyncSkip segs rps eps, None)
    end.

Definition gen_gtloop (c : tgc) (iv : ginit) (vec dyn_vec guarded prerounded : bool) : M tloop :=
  tile <- fresh ;;
  pre <- region (gen_gtile_pre c iv tile) ;;
  let '(tl, pres) := pre in
  rr <- gen_gring c iv tl vec dyn_vec guarded prerounded ;;
  vt <- (match snd rr with
         | Some (gok, accs) =>
             vn <- tagq ;; vd <- tagq ;;
             th <- region (gen_gepilogue c iv tl accs) ;;
             el <- region (gen_gfallback c iv tl) ;;
             ret (Some (mk_vvote vn (vreg gok) 4 vd (AsyncBranchIf vd (snd th) (Some (snd el)))))
         | None => ret None
         end) ;;
  ret (mk_tloop (vreg tile) (vreg (gi_bid iv)) (vreg (gi_tiles iv)) (vreg (gi_cgrid iv))
         (mk_vtile pres None (fst rr) vt)).

Definition gen_gdead_tloop (c : tgc) (iv : ginit) : M tloop :=
  tile <- fresh ;;
  let z := gi_c0 iv in
  let z32 := gi_wzero iv in
  let f := gi_fls iv in
  let tl := mk_gtile z z z z32 z32 z32 z32 None
              (repeat z32 (tgc_bvp c))
              (repeat f (tgc_bvp c))
              (repeat f (tgc_bvp c))
              z32 in
  pro <- mmap (fun st => gen_ggroup c iv tl true false (kidx 0) st) (seq 0 (tgc_ns c - 1)) ;;
  ret (mk_tloop (vreg tile) (vreg z) (vreg z) (vreg (gi_cgrid iv))
         (mk_vtile AsyncSkip None (mk_rtile pro AsyncSkip [] AsyncSkip AsyncSkip) None)).

Definition gen_gkernel (c : tgc) : M vkernel :=
  ini <- region (gen_ginit c) ;;
  let '(iv, inis) := ini in
  if tgc_has_flag c then
    lv <- gen_gtloop c iv true false false true ;;
    ls <- gen_gtloop c iv false true true false ;;
    ret (mk_vkernel inis (vreg (gi_vkcond iv)) lv ls)
  else
    lv <- gen_gtloop c iv true false (gc_guard c) false ;;
    ls <- (if tgc_xstatic c || tgc_wstatic c then gen_gtloop c iv false false (gc_guard c) false
           else gen_gdead_tloop c iv) ;;
    ret (mk_vkernel inis (vreg (gi_vkcond iv)) lv ls).

Definition tgc_kernel (c : tgc) : vkernel := fst (gen_gkernel c (mk_gst (gc_first c) [])).

(** ** Checks and one-role soundness theorem for [tgc_kernel] *)
Definition tgc_rs (c : tgc) : ring_spec :=
  mk_ring_spec [0] (tgc_ns c) (fun b => if Nat.eqb b 2 then 1 else tgc_ns c) (fun b => b * tgc_ns c)
    1 false (fun _ => false) (fun _ => 1).

Definition tgc_threads : role_id -> nat := fun _ => tgc_nt.

Definition tgc_plan (c : tgc) : smem_plan :=
  let base_bytes := tgc_ns c * (tgc_sa_bytes c + tgc_sb_bytes c) in
  mk_smem_plan
    ([mk_smem_region 0 0 (tgc_sa_bytes c);
      mk_smem_region 1 (tgc_ns c * tgc_sa_bytes c) (tgc_sb_bytes c)] ++
     (if tgc_needs_vote c then [mk_smem_region 2 base_bytes 32] else []))
    base_bytes (base_bytes + 1056).

Definition tgc_sig (c : tgc) : list (string * string) :=
  [(vreg (gc_x c), gc_xtext c); (vreg (gc_w c), gc_wtext c); (vreg (gc_o c), gc_otext c);
   (vreg (gc_rows c), "index");
   (vreg (gc_px c), "index"); (vreg (gc_pw c), "index"); (vreg (gc_po c), "index")]%string ++
  (match gc_bias c with Some (b, _, bt) => [(vreg b, bt)] | None => [] end) ++
  (match gc_epi c with
   | Some e => map (fun v => (vreg (fst v), snd (snd v)))
       (filter (fun v => negb (existsb (Nat.eqb (fst v))
         ([gc_x c; gc_w c; gc_o c] ++ match gc_bias c with Some (b, _, _) => [b] | None => [] end)))
         (tre_views e))
   | None => []
   end).

Definition tgc_uc (c : tgc) (k : vkernel) : list string := stmt_branch_conds (vk_prog (tgc_ns c) k).

Definition tgc_gate (c : tgc) (k : vkernel) : bool :=
  vk_gate (tgc_ns c) tgc_nt (tgc_rs c) (tgc_uc c k) (tgc_sig c) (tgc_plan c) k.

Theorem tgc_gate_one_role : forall c k, tgc_gate c k = true ->
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * tgc_ns c)) tgc_nt) (solo (vk_trace (tgc_ns c) tgc_nt bo tc k)) /\
    thread_settled (vk_trace (tgc_ns c) tgc_nt bo tc k).
Proof.
  intros c k H.
  apply (vk_gate_one_role (tgc_ns c) tgc_nt (tgc_rs c) (tgc_uc c k) (tgc_sig c) (tgc_plan c) k);
    [apply tgc_ns_ge3 | exact H].
Qed.

Definition tgc_print_body (c : tgc) (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : vkernel) : string :=
  ext_preamble (tgc_rs c) tgc_threads (tgc_plan c) ind (ext_validator_prog (vk_prog (tgc_ns c) k)) (vk_init k) ++
  print_vk (ext_kernel_hook_elem rp rt (tgc_rs c)) (tgc_ns c) ind k.

(** ============================================================================ *)
(** ** Part 2: Guarded Conv1d TF32 Composite ([tcc1d_kernel], AsyncTrailKernel)  *)
(** ============================================================================ *)

Record tcc1d : Type := mk_tcc1d {
  c1_x : nat; c1_w : nat; c1_o : nat; c1_rows : nat;
  c1_xty : normalized_type; c1_wty : normalized_type; c1_oty : normalized_type;
  c1_xtext : string; c1_wtext : string; c1_otext : string;
  c1_px : nat; c1_pw : nat; c1_po : nat;
  c1_first : nat;
  c1_oc : nat; c1_ic : nat; c1_kw : nat; c1_len : nat; c1_tile : nat;
  c1_grid : nat }.

Definition c1_ns : nat := 2.
Definition c1_warps (c : tcc1d) : nat := c1_oc c / 16.
Definition c1_nt (c : tcc1d) : nat := 32 * c1_warps c.
Definition c1_cb (c : tcc1d) : nat := c1_ic c / 8.
Definition c1_steps (c : tcc1d) : nat := c1_cb c * c1_kw c.
Definition c1_terms (c : tcc1d) : nat := c1_ic c * c1_kw c.
Definition c1_lout (c : tcc1d) : nat := c1_len c - c1_kw c + 1.
Definition c1_tpr (c : tcc1d) : nat := (c1_lout c + c1_tile c - 1) / c1_tile c.
Definition c1_qn (c : tcc1d) : nat := c1_tile c / 8.
Definition c1_nacc (c : tcc1d) : nat := c1_qn c * 4.
Definition c1_win (c : tcc1d) : nat := c1_tile c + c1_kw c - 1.
Definition c1_xw (c : tcc1d) : nat := ((c1_win c + 3) / 4) * 4.
Definition c1_xstride (c : tcc1d) : nat := c1_xw c + (8 + 16 - c1_xw c mod 16) mod 16.
Definition c1_v4r (c : tcc1d) : nat := c1_xw c / 4.
Definition c1_v4t (c : tcc1d) : nat := c1_ic c * c1_v4r c.
Definition c1_v4p (c : tcc1d) : nat := (c1_v4t c + c1_nt c - 1) / c1_nt c.
Definition c1_sa_bytes (c : tcc1d) : nat := 16.
Definition c1_sink (c : tcc1d) : nat := c1_ic c * c1_xstride c * 4.
Definition c1_sb_bytes (c : tcc1d) : nat := c1_sink c + 16.
Definition c1_pair_vec (c : tcc1d) : bool := Nat.eqb (c1_lout c mod 2) 0.
Definition c1_xstatic (c : tcc1d) : bool := Nat.eqb (c1_len c mod 4) 0 && Nat.eqb (c1_tile c mod 4) 0.

Definition c1_byte_off (c : tcc1d) (e : nat) : nat :=
  ((e / c1_v4r c) * c1_xstride c + (e mod c1_v4r c) * 4) * 4.
Definition c1_line_lo (c : tcc1d) (i : nat) : nat := c1_byte_off c (i * c1_nt c).
Definition c1_line_hi (c : tcc1d) (i : nat) : nat :=
  if Nat.ltb (S i) (c1_v4p c) then c1_byte_off c (S i * c1_nt c) else c1_sb_bytes c.

Definition c1_gfast (c : tcc1d) : bool := Nat.eqb (c1_ic c mod c1_warps c) 0.
Definition c1_gn32 (c : tcc1d) : nat := c1_win c / 32.
Definition c1_grem32 (c : tcc1d) : nat := c1_win c mod 32.
Definition c1_gtail_tot (c : tcc1d) : nat := c1_ic c * c1_grem32 c.
Definition c1_gtail_p (c : tcc1d) : nat :=
  if Nat.eqb (c1_grem32 c) 0 then 0 else (c1_gtail_tot c + c1_nt c - 1) / c1_nt c.
Definition c1_gtot (c : tcc1d) : nat := c1_ic c * c1_win c.
Definition c1_gp (c : tcc1d) : nat := (c1_gtot c + c1_nt c - 1) / c1_nt c.
Definition c1_os_band (c : tcc1d) : nat := (c1_nt c + 4) * 4.
Definition c1_os_end (c : tcc1d) : nat := 15 * c1_os_band c + c1_nt c * 4.
Definition c1_use_ostage (c : tcc1d) : bool :=
  Nat.eqb (c1_tile c) 64 && Nat.eqb (c1_lout c mod 4) 0 && Nat.leb (c1_os_end c) (c1_sb_bytes c).

Record c1init : Type := mk_c1init {
  ci_c0 : nat; ci_c1 : nat; ci_tid : nat; ci_bid : nat;
  ci_warp : nat; ci_lane : nat; ci_g : nat; ci_t : nat; ci_w16 : nat;
  ci_xvec : nat; ci_o8 : nat; ci_o16 : nat; ci_tru : nat; ci_fls : nat;
  ci_fz : nat; ci_whalf : nat; ci_wkeep : nat; ci_wzero : nat; ci_wmask : nat;
  ci_wone : nat; ci_wsub2 : nat; ci_wbig2 : nat; ci_wlim2 : nat;
  ci_wmag : nat; ci_winf : nat; ci_wnan : nat;
  ci_cp16 : nat; ci_cp4 : nat; ci_zero64 : nat;
  ci_has_work : nat; ci_ntiles : nat;
  ci_wmax : nat; ci_wmin : nat; ci_a_frags : list nat;
  ci_b_off0 : nat; ci_b_off1 : nat;
  ci_g_base : nat; ci_g_tail32 : list nat;
  ci_lhi : nat; ci_l4 : nat; ci_os_wr : nat; ci_os_rd : nat;
  ci_v_ec32 : list nat; ci_v_ep32 : list nat; ci_v_live : list nat; ci_v_doff32 : list nat }.

Definition gen_c1init (c : tcc1d) : M c1init :=
  c0 <- kidx 0 ;; c1 <- kidx 1 ;;
  tid <- gpuid "gpu.thread_id" ;; bid <- gpuid "gpu.block_id" ;;
  warp <- imm "arith.divui" tid 32 ;; lane <- imm "arith.remui" tid 32 ;;
  g <- imm "arith.divui" lane 4 ;; t <- imm "arith.remui" lane 4 ;;
  w16 <- imm "arith.muli" warp 16 ;;
  tru <- cmp Eq idx c0 c0 ;; fls <- cmp Ne idx c0 c0 ;;
  xvec <- (if c1_xstatic c then r <- imm "arith.andi" (c1_px c) 15 ;; cmp Eq idx r c0 else ret fls) ;;
  ores8 <- imm "arith.andi" (c1_po c) 7 ;; o8 <- cmp Eq idx ores8 c0 ;;
  ores16 <- imm "arith.andi" (c1_po c) 15 ;; o16 <- cmp Eq idx ores16 c0 ;;
  fz <- kf32z ;;
  whalf <- kconst i32t 4096 ;; wkeep <- kconst i32t (-8192) ;; wzero <- kconst i32t 0 ;;
  wmask <- kconst i32t (-1) ;;
  wone <- kconst i32t 1 ;; wsub2 <- kconst i32t 16777215 ;; wbig2 <- kconst i32t (-2) ;;
  wlim2 <- kconst i32t (-1224736768) ;;
  wmag <- kconst i32t 2147483647 ;; winf <- kconst i32t 2139095040 ;; wnan <- kconst i32t 2143289344 ;;
  cp16 <- kconst i32t 16 ;; cp4 <- kconst i32t 4 ;; zero64 <- tg_k64 0 ;;
  rows1 <- imm "arith.addi" (c1_rows c) (c1_oc c - 1) ;;
  batches <- imm "arith.divui" rows1 (c1_oc c) ;;
  tiles <- imm "arith.muli" batches (c1_tpr c) ;;
  has_work <- cmp ULt idx bid tiles ;;
  rem0 <- ib "arith.subi" tiles bid ;;
  rem <- sel idx has_work rem0 c0 ;;
  rem1 <- imm "arith.addi" rem (c1_grid c - 1) ;;
  ntiles <- imm "arith.divui" rem1 (c1_grid c) ;;
  (* Preload all 4 * c1_steps A fragments into registers once per CTA and fold weight guard *)
  oc0 <- ib "arith.addi" w16 g ;; oc8 <- imm "arith.addi" oc0 8 ;;
  tkw <- tg_mulimm t (c1_kw c) ;;
  r0b0 <- imm "arith.muli" oc0 (c1_terms c) ;; r0b <- ib "arith.addi" r0b0 tkw ;;
  r1b0 <- imm "arith.muli" oc8 (c1_terms c) ;; r1b <- ib "arith.addi" r1b0 tkw ;;
  a_loaded <- mmap (fun n =>
    let st := n / 4 in let r := n mod 4 in
    let cb := st mod c1_cb c in let tap := st / c1_cb c in
    let rb := if Nat.eqb (r mod 2) 0 then r0b else r1b in
    let ofs := (cb * 8 + 4 * (r / 2)) * c1_kw c + tap in
    ix <- tg_addimm rb ofs ;;
    wf <- op1 "memref.load" f32t [(c1_w c, c1_wty c); (ix, idx)] [] ;;
    wb <- op1 "arith.bitcast" i32t [(wf, f32t)] [] ;;
    wr <- bin "arith.addi" i32t wb whalf ;;
    ret (wb, wr)) (seq 0 (4 * c1_steps c)) ;;
  wmm <- tg_guard_fold_mm wone (map fst a_loaded) wzero wmask ;;
  let '(wmax, wmin) := wmm in
  let a_frags := map snd a_loaded in
  (* Bank-conflict-free B SMEM base offsets for (t, g) and (t+4, g) *)
  b0m <- imm "arith.muli" t (c1_xstride c) ;; b0w <- ib "arith.addi" b0m g ;;
  b0b <- imm "arith.muli" b0w 4 ;; b_off0 <- icast b0b i64t ;;
  t4 <- imm "arith.addi" t 4 ;;
  b1m <- imm "arith.muli" t4 (c1_xstride c) ;; b1w <- ib "arith.addi" b1m g ;;
  b1b <- imm "arith.muli" b1w 4 ;; b_off1 <- icast b1b i64t ;;
  (* Bank-conflict-free CTA-wide B-guard scan offsets *)
  g_base <- (if c1_gfast c then
               gm <- imm "arith.muli" warp (c1_xstride c) ;;
               gw <- ib "arith.addi" gm lane ;;
               gb <- imm "arith.muli" gw 4 ;;
               icast gb i64t
             else ret zero64) ;;
  g_tail32 <- (if c1_gfast c then
                 let rem := c1_grem32 c in
                 let p0 := 32 * c1_gn32 c in
                 mmap (fun i =>
                   e <- tg_addimm tid (i * c1_nt c) ;;
                   ok <- cmpimm ULt e (c1_gtail_tot c) ;;
                   gc <- imm "arith.divui" e rem ;;
                   gp0 <- imm "arith.remui" e rem ;;
                   gp <- tg_addimm gp0 p0 ;;
                   gm <- imm "arith.muli" gc (c1_xstride c) ;;
                   gw <- ib "arith.addi" gm gp ;;
                   gb <- imm "arith.muli" gw 4 ;;
                   gs <- sel idx ok gb c0 ;;
                   icast gs i32t) (seq 0 (c1_gtail_p c))
               else
                 mmap (fun i =>
                   e <- tg_addimm tid (i * c1_nt c) ;;
                   ok <- cmpimm ULt e (c1_gtot c) ;;
                   gc <- imm "arith.divui" e (c1_win c) ;;
                   gp <- imm "arith.remui" e (c1_win c) ;;
                   gm <- imm "arith.muli" gc (c1_xstride c) ;;
                   gw <- ib "arith.addi" gm gp ;;
                   gb <- imm "arith.muli" gw 4 ;;
                   gs <- sel idx ok gb c0 ;;
                   icast gs i32t) (seq 0 (c1_gp c))) ;;
  (* Coalesced SMEM output-transpose offsets (reusing stage-0 B buffer, zero extra SMEM) *)
  os_meta <- (if c1_use_ostage c then
                lhi <- imm "arith.divui" lane 16 ;;
                llo <- imm "arith.remui" lane 16 ;;
                l4 <- imm "arith.muli" llo 4 ;;
                ow0 <- imm "arith.muli" tid 4 ;; os_wr <- icast ow0 i64t ;;
                qr <- imm "arith.divui" llo 2 ;;
                lm2 <- imm "arith.remui" llo 2 ;; t0 <- imm "arith.muli" lm2 2 ;;
                w32 <- imm "arith.muli" warp 32 ;; lhi4 <- imm "arith.muli" lhi 4 ;;
                r1 <- ib "arith.addi" w32 lhi4 ;; r2 <- ib "arith.addi" r1 t0 ;;
                rb1 <- imm "arith.muli" r2 4 ;;
                rb2 <- imm "arith.muli" qr (2 * c1_os_band c) ;;
                rb <- ib "arith.addi" rb2 rb1 ;;
                os_rd <- icast rb i64t ;;
                ret (lhi, l4, os_wr, os_rd)
              else ret (c0, c0, zero64, zero64)) ;;
  let '(lhi, l4, os_wr, os_rd) := os_meta in
  (* Per-v4p B copy metadata (32-bit, hoisted outside tile loop; relative to each disjoint line base) *)
  csink <- kidx (c1_sink c) ;;
  v_meta <- mmap (fun i =>
    let lo := c1_line_lo c i in
    e <- tg_addimm tid (i * c1_nt c) ;;
    live <- cmpimm ULt e (c1_v4t c) ;;
    ec <- imm "arith.divui" e (c1_v4r c) ;;
    ec32 <- icast ec i32t ;;
    epr <- imm "arith.remui" e (c1_v4r c) ;;
    ep <- imm "arith.muli" epr 4 ;;
    ep32 <- icast ep i32t ;;
    dr0 <- imm "arith.muli" ec (c1_xstride c) ;;
    dr1 <- ib "arith.addi" dr0 ep ;;
    drb <- imm "arith.muli" dr1 4 ;;
    dabs <- sel idx live drb csink ;;
    drel <- tg_subimm dabs lo ;;
    doff32 <- icast drel i32t ;;
    ret (ec32, ep32, live, doff32)) (seq 0 (c1_v4p c)) ;;
  let v_ec32 := map (fun x => fst (fst (fst x))) v_meta in
  let v_ep32 := map (fun x => snd (fst (fst x))) v_meta in
  let v_live := map (fun x => snd (fst x)) v_meta in
  let v_doff32 := map snd v_meta in
  ret (mk_c1init c0 c1 tid bid warp lane g t w16 xvec o8 o16 tru fls
         fz whalf wkeep wzero wmask wone wsub2 wbig2 wlim2 wmag winf wnan
         cp16 cp4 zero64 has_work ntiles wmax wmin a_frags b_off0 b_off1
         g_base g_tail32 lhi l4 os_wr os_rd v_ec32 v_ep32 v_live v_doff32).

Definition gen_c1b_vec (c : tcc1d) (iv : c1init) (bi n0 slot : nat) : M async_mlir_stmt :=
  r <- region (
    lb <- mmap (fun i =>
      let lo := c1_line_lo c i in
      let sp := c1_line_hi c i - lo in
      ep <- tg_i32_idx (nth i (ci_v_ep32 iv) 0) ;;
      ec <- tg_i32_idx (nth i (ci_v_ec32 iv) 0) ;;
      doff <- tg_ext64 (nth i (ci_v_doff32 iv) 0) ;;
      pos <- ib "arith.addi" n0 ep ;;
      in_l <- cmpimm ULt pos (c1_len c) ;;
      ok <- bin "arith.andi" i1t (nth i (ci_v_live iv) 0) in_l ;;
      bc <- ib "arith.addi" bi ec ;;
      bcl <- imm "arith.muli" bc (c1_len c) ;;
      gx <- ib "arith.addi" bcl pos ;;
      sx <- sel idx ok gx (ci_c0 iv) ;;
      sz <- sel i32t ok (ci_cp16 iv) (ci_wzero iv) ;;
      p <- tg_gptr (c1_x c) (c1_xty c) (c1_xtext c) sx ;;
      ret (mk_cp_line (vreg doff) lo sp (vreg p) 16 (Some (vreg sz)) []))
      (seq 0 (c1_v4p c)) ;;
    tb_tag <- tagq ;;
    ret (AsyncNvvm (NvvmCpAsyncSharedGlobalN tb_tag (mk_smem_slot_ref 1 slot) lb "cg"%string))) ;;
  ret (AsyncSeq (snd r) (fst r)).

Definition gen_c1b_sca (c : tcc1d) (iv : c1init) (bi n0 slot : nat) : M async_mlir_stmt :=
  r <- region (
    lb <- mmap (fun i =>
      let lo := c1_line_lo c i in
      let sp := c1_line_hi c i - lo in
      ep <- tg_i32_idx (nth i (ci_v_ep32 iv) 0) ;;
      ec <- tg_i32_idx (nth i (ci_v_ec32 iv) 0) ;;
      doff <- tg_ext64 (nth i (ci_v_doff32 iv) 0) ;;
      bc <- ib "arith.addi" bi ec ;;
      bcl <- imm "arith.muli" bc (c1_len c) ;;
      pos0 <- ib "arith.addi" n0 ep ;;
      ws <- mmap (fun u =>
        pos <- tg_addimm pos0 u ;;
        in_u <- cmpimm ULt pos (c1_len c) ;;
        ok <- bin "arith.andi" i1t (nth i (ci_v_live iv) 0) in_u ;;
        gx <- ib "arith.addi" bcl pos ;;
        sx <- sel idx ok gx (ci_c0 iv) ;;
        sz <- sel i32t ok (ci_cp4 iv) (ci_wzero iv) ;;
        p <- tg_gptr (c1_x c) (c1_xty c) (c1_xtext c) sx ;;
        ret (vreg p, Some (vreg sz))) [0; 1; 2; 3] ;;
      ret (mk_cp_line (vreg doff) lo sp ""%string 16 None ws))
      (seq 0 (c1_v4p c)) ;;
    tb_tag <- tagq ;;
    ret (AsyncNvvm (NvvmCpAsyncSharedGlobalN tb_tag (mk_smem_slot_ref 1 slot) lb "ca"%string))) ;;
  ret (AsyncSeq (snd r) (fst r)).

Definition gen_c1group (c : tcc1d) (iv : c1init) (tile_id slot : nat) : M async_mlir_stmt :=
  r <- region (
    tb <- imm "arith.divui" tile_id (c1_tpr c) ;;
    tr <- imm "arith.remui" tile_id (c1_tpr c) ;;
    n0 <- imm "arith.muli" tr (c1_tile c) ;;
    pd <- tg_gptr (c1_w c) (c1_wty c) (c1_wtext c) (ci_c0 iv) ;;
    ta <- tagq ;;
    let ca := AsyncNvvm (NvvmCpAsyncSharedGlobalN ta (mk_smem_slot_ref 0 slot)
                [mk_cp_line (vreg (ci_zero64 iv)) 0 (c1_sa_bytes c) (vreg pd) 4 (Some (vreg (ci_wzero iv))) []] "ca"%string) in
    bi <- imm "arith.muli" tb (c1_ic c) ;;
    cb_st <- (if c1_xstatic c then
                bv <- gen_c1b_vec c iv bi n0 slot ;;
                bs <- gen_c1b_sca c iv bi n0 slot ;;
                ret (AsyncBranchIf (vreg (ci_xvec iv)) bv (Some bs))
              else gen_c1b_sca c iv bi n0 slot) ;;
    ret (ca, cb_st)) ;;
  let '((ca, cb_st), sc) := r in
  ret (AsyncSeq sc (AsyncSeq (AsyncSeq ca cb_st) tgc_commit)).

Definition gen_c1epi_stores (c : tcc1d) (iv : c1init) (rowbase n0 : nat) (acc : list nat) (vec : bool) : M unit :=
  t2 <- imm "arith.muli" (ci_t iv) 2 ;;
  mfor 2 (fun hh =>
    rl <- tg_addimm (ci_g iv) (8 * hh) ;;
    row <- ib "arith.addi" rowbase rl ;;
    ract <- cmp ULt idx row (c1_rows c) ;;
    rb <- region (
      go <- imm "arith.muli" row (c1_lout c) ;;
      mfor (c1_qn c) (fun q =>
        c0 <- tg_addimm t2 (8 * q) ;;
        j0 <- ib "arith.addi" n0 c0 ;;
        in0 <- cmpimm ULt j0 (c1_lout c) ;;
        gi0 <- ib "arith.addi" go j0 ;;
        let a0 := nth (q * 4 + 2 * hh) acc 0 in
        let a1 := nth (q * 4 + 2 * hh + 1) acc 0 in
        if vec then
          vb <- region (tg <- tagq ;;
                        emit (AsyncNvvm (NvvmGlobalVecStore tg [a0; a1] (c1_o c) (c1_oty c) (c1_otext c) gi0 8))) ;;
          emit (AsyncLocalIf (vreg in0) (snd vb))
        else
          j1 <- imm "arith.addi" j0 1 ;;
          in1 <- cmpimm ULt j1 (c1_lout c) ;;
          gi1 <- ib "arith.addi" go j1 ;;
          emit (AsyncLocalIf (vreg in0) (AsyncPrim (mkp "memref.store" [(a0, f32t); (c1_o c, c1_oty c); (gi0, idx)] [] []))) ;;;
          emit (AsyncLocalIf (vreg in1) (AsyncPrim (mkp "memref.store" [(a1, f32t); (c1_o c, c1_oty c); (gi1, idx)] [] []))))) ;;
    emit (AsyncLocalIf (vreg ract) (snd rb))).

Definition gen_c1epilogue (c : tcc1d) (iv : c1init) (rowbase n0 : nat) (acc : list nat) : M unit :=
  if c1_pair_vec c then
    bv <- region (gen_c1epi_stores c iv rowbase n0 acc true) ;;
    bs <- region (gen_c1epi_stores c iv rowbase n0 acc false) ;;
    emit (AsyncBranchIf (vreg (ci_o8 iv)) (snd bv) (Some (snd bs)))
  else
    gen_c1epi_stores c iv rowbase n0 acc false.

Definition gen_c1fallback (c : tcc1d) (iv : c1init) (tb rowbase n0 : nat) : M unit :=
  fend <- kidx (16 * c1_tile c / 32) ;;
  cterms <- kidx (c1_terms c) ;;
  j <- fresh ;;
  outer <- region (
    j32 <- imm "arith.muli" j 32 ;;
    e <- ib "arith.addi" j32 (ci_lane iv) ;;
    frl <- imm "arith.divui" e (c1_tile c) ;;
    fp <- imm "arith.remui" e (c1_tile c) ;;
    frow <- ib "arith.addi" rowbase frl ;;
    fj <- ib "arith.addi" n0 fp ;;
    fact <- cmp ULt idx frow (c1_rows c) ;;
    finb <- cmpimm ULt fj (c1_lout c) ;;
    fcond <- bin "arith.andi" i1t fact finb ;;
    body <- region (
      fo <- imm "arith.remui" frow (c1_oc c) ;;
      fwb <- imm "arith.muli" fo (c1_terms c) ;;
      fbi <- imm "arith.muli" tb (c1_ic c) ;;
      term <- fresh ;; facc <- fresh ;; fsum <- fresh ;;
      inner <- region (
        fic <- (if Nat.eqb (c1_kw c) 1 then ret term else imm "arith.divui" term (c1_kw c)) ;;
        fk <- (if Nat.eqb (c1_kw c) 1 then ret (ci_c0 iv) else imm "arith.remui" term (c1_kw c)) ;;
        fwi <- ib "arith.addi" fwb term ;;
        fwf <- op1 "memref.load" f32t [(c1_w c, c1_wty c); (fwi, idx)] [] ;;
        fwbits <- op1 "arith.bitcast" i32t [(fwf, f32t)] [] ;;
        fwv <- tg_rna_full (ci_wmag iv) (ci_winf iv) (ci_whalf iv) (ci_wkeep iv) (ci_wnan iv) fwbits ;;
        fbc <- ib "arith.addi" fbi fic ;;
        fxr <- imm "arith.muli" fbc (c1_len c) ;;
        fxj <- ib "arith.addi" fxr fj ;;
        fxi <- ib "arith.addi" fxj fk ;;
        fxf <- op1 "memref.load" f32t [(c1_x c, c1_xty c); (fxi, idx)] [] ;;
        fxbits <- op1 "arith.bitcast" i32t [(fxf, f32t)] [] ;;
        fxv <- tg_rna_full (ci_wmag iv) (ci_winf iv) (ci_whalf iv) (ci_wkeep iv) (ci_wnan iv) fxbits ;;
        op1 "math.fma" f32t [(fwv, f32t); (fxv, f32t); (facc, f32t)] []) ;;
      emit (AsyncFor (vreg term) "%c0"%string (vreg cterms) "%c1"%string
              [LaAcc facc (ci_fz iv) (fst inner) fsum f32t] (snd inner)) ;;;
      fgo <- imm "arith.muli" frow (c1_lout c) ;;
      fgi <- ib "arith.addi" fgo fj ;;
      emit (AsyncPrim (mkp "memref.store" [(fsum, f32t); (c1_o c, c1_oty c); (fgi, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg fcond) (snd body))) ;;
  emit (AsyncFor (vreg j) "%c0"%string (vreg fend) "%c1"%string [] (snd outer)).

(** CTA-wide B-guard scan over stage 0 (16–17 bank-conflict-free words per thread) folded with
    the precomputed weight guard [(ci_wmax, ci_wmin)]. *)
Definition gen_c1guard_scan (c : tcc1d) (iv : c1init) : M nat :=
  main_raws <- (if c1_gfast c then
                  let ic_per_w := c1_ic c / c1_warps c in
                  let n32 := c1_gn32 c in
                  let gspan := ((c1_warps c - 1) * c1_xstride c + 32) * 4 in
                  mmap (fun k =>
                    let ic_s := k / n32 in
                    let p_s := k mod n32 in
                    let sbase := (ic_s * c1_warps c * c1_xstride c + 32 * p_s) * 4 in
                    d <- fresh ;; tg <- tagq ;;
                    emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 0)
                            (mk_cp_line (vreg (ci_g_base iv)) sbase gspan ""%string 4 None []))) ;;;
                    ret d) (seq 0 (ic_per_w * n32))
                else ret []) ;;
  tail_raws <- mmap (fun off32 =>
    off64 <- tg_ext64 off32 ;;
    d <- fresh ;; tg <- tagq ;;
    emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 0)
            (mk_cp_line (vreg off64) 0 (c1_sb_bytes c) ""%string 4 None []))) ;;;
    ret d) (ci_g_tail32 iv) ;;
  mm <- tg_guard_fold_mm (ci_wone iv) (main_raws ++ tail_raws) (ci_wmax iv) (ci_wmin iv) ;;
  let '(gmax, gmin) := mm in
  ok_hi <- cmp ULt i32t gmax (ci_wlim2 iv) ;;
  ok_lo <- cmp UGe i32t gmin (ci_wsub2 iv) ;;
  bin "arith.andi" i1t ok_hi ok_lo.

(** Unrolled guard-free MMA steps reading B from stage 0 with constant [cl_span = (7 * xstride + 8) * 4]
    so LLVM CSEs all clamp ops into 2 loop-invariant instructions. *)
Fixpoint gen_c1steps (c : tcc1d) (iv : c1init) (sts : list nat) (accs : list nat) : M (list nat) :=
  match sts with
  | [] => ret accs
  | st :: rest =>
      let cb := st mod c1_cb c in
      let tap := st / c1_cb c in
      let a_st := map (fun r => nth (st * 4 + r) (ci_a_frags iv) 0) [0; 1; 2; 3] in
      let bspan := (7 * c1_xstride c + 8) * 4 in
      qs <- mmap (fun q =>
        let sbase := ((cb * 8) * c1_xstride c + (8 * q + tap)) * 4 in
        b0r <- fresh ;; t0 <- tagq ;;
        emit (AsyncNvvm (NvvmSmemLoadAt t0 b0r (mk_smem_slot_ref 1 0)
                (mk_cp_line (vreg (ci_b_off0 iv)) sbase bspan ""%string 4 None []))) ;;;
        b1r <- fresh ;; t1 <- tagq ;;
        emit (AsyncNvvm (NvvmSmemLoadAt t1 b1r (mk_smem_slot_ref 1 0)
                (mk_cp_line (vreg (ci_b_off1 iv)) sbase bspan ""%string 4 None []))) ;;;
        b0 <- bin "arith.addi" i32t b0r (ci_whalf iv) ;;
        b1 <- bin "arith.addi" i32t b1r (ci_whalf iv) ;;
        ds <- mmap (fun _ => fresh) [0; 1; 2; 3] ;; tm <- tagq ;;
        emit (AsyncNvvm (NvvmMmaSyncU tm ds a_st [b0; b1]
                (map (fun r => nth (q * 4 + r) accs 0) [0; 1; 2; 3])
                "m = 16, n = 8, k = 8" "tf32")) ;;;
        ret ds) (seq 0 (c1_qn c)) ;;
      gen_c1steps c iv rest (concat qs)
  end.

(** One 8-row pass of coalesced SMEM output transpose reusing stage-0 B buffer ([buf 1, stage 0]):
    16 disjoint bands of [c1_os_band] bytes indexed by [tid * 4] (100% bank-conflict-free [STS]),
    followed by 16-lane coalesced [STG.E.128] across 2 rows per warp (256 contiguous bytes/row). *)
Definition gen_c1epi_ostage_wr (c : tcc1d) (iv : c1init) (acc : list nat) (hh : nat) : M async_mlir_stmt :=
  let band := c1_os_band c in
  let sspan := c1_nt c * 4 in
  pre <- region (
    mmap (fun k =>
      let q := k / 2 in let p := k mod 2 in
      let a := nth (q * 4 + 2 * hh + p) acc 0 in
      b <- op1 "arith.bitcast" i32t [(a, f32t)] [] ;;
      ret (b, mk_cp_line (vreg (ci_os_wr iv)) (k * band) sspan ""%string 4 None [])) (seq 0 16)) ;;
  let '(ws_all, sc) := pre in
  match ws_all with
  | w0 :: ws =>
      tg <- tagq ;;
      ret (AsyncSeq sc (AsyncNvvm (NvvmSmemStoreN tg (mk_smem_slot_ref 1 0) w0 ws)))
  | [] => ret sc
  end.

Definition gen_c1epi_ostage_rd_mode (c : tcc1d) (iv : c1init) (rowbase n0 : nat) (hh : nat) (vec16 : bool) : M unit :=
  let band := c1_os_band c in
  let rspan := 14 * band + (c1_nt c - 25) * 4 in
  j0 <- ib "arith.addi" n0 (ci_l4 iv) ;;
  in0 <- cmpimm ULt j0 (c1_lout c) ;;
  mfor 4 (fun r =>
    let rbase := 32 * r in
    let load_f sbase :=
      d <- fresh ;; tg <- tagq ;;
      emit (AsyncNvvm (NvvmSmemLoadAt tg d (mk_smem_slot_ref 1 0)
              (mk_cp_line (vreg (ci_os_rd iv)) sbase rspan ""%string 4 None []))) ;;;
      op1 "arith.bitcast" f32t [(d, i32t)] [] in
    v0 <- load_f rbase ;;
    v1 <- load_f (rbase + band) ;;
    v2 <- load_f (rbase + 4) ;;
    v3 <- load_f (rbase + band + 4) ;;
    rl <- tg_addimm (ci_lhi iv) (8 * hh + 2 * r) ;;
    row <- ib "arith.addi" rowbase rl ;;
    ract <- cmp ULt idx row (c1_rows c) ;;
    cond <- bin "arith.andi" i1t ract in0 ;;
    st_body <- region (
      go <- imm "arith.muli" row (c1_lout c) ;;
      gi0 <- ib "arith.addi" go j0 ;;
      if vec16 then
        tg <- tagq ;;
        emit (AsyncNvvm (NvvmGlobalVecStore tg [v0; v1; v2; v3] (c1_o c) (c1_oty c) (c1_otext c) gi0 16))
      else
        gi1 <- imm "arith.addi" gi0 1 ;;
        gi2 <- imm "arith.addi" gi0 2 ;;
        gi3 <- imm "arith.addi" gi0 3 ;;
        emit (AsyncPrim (mkp "memref.store" [(v0, f32t); (c1_o c, c1_oty c); (gi0, idx)] [] [])) ;;;
        emit (AsyncPrim (mkp "memref.store" [(v1, f32t); (c1_o c, c1_oty c); (gi1, idx)] [] [])) ;;;
        emit (AsyncPrim (mkp "memref.store" [(v2, f32t); (c1_o c, c1_oty c); (gi2, idx)] [] [])) ;;;
        emit (AsyncPrim (mkp "memref.store" [(v3, f32t); (c1_o c, c1_oty c); (gi3, idx)] [] []))) ;;
    emit (AsyncLocalIf (vreg cond) (snd st_body))).

Definition gen_c1epi_ostage_rd (c : tcc1d) (iv : c1init) (rowbase n0 : nat) (hh : nat) : M async_mlir_stmt :=
  bv <- region (gen_c1epi_ostage_rd_mode c iv rowbase n0 hh true) ;;
  bs <- region (gen_c1epi_ostage_rd_mode c iv rowbase n0 hh false) ;;
  ret (AsyncBranchIf (vreg (ci_o16 iv)) (snd bv) (Some (snd bs))).

Definition gen_c1kernel (c : tcc1d) : M tkernel :=
  ini <- region (gen_c1init c) ;;
  let '(iv, inis) := ini in
  p0 <- gen_c1group c iv (ci_bid iv) 0 ;;
  w <- fresh ;;
  gg <- region (
    w1 <- imm "arith.addi" w 1 ;;
    more <- cmp ULt idx w1 (ci_ntiles iv) ;;
    w1g <- imm "arith.muli" w1 (c1_grid c) ;;
    nxt_tile <- ib "arith.addi" (ci_bid iv) w1g ;;
    g_next <- gen_c1group c iv nxt_tile 1 ;;
    emit (AsyncBranchIf (vreg more) g_next (Some (tgc_zero_group (ci_wzero iv) 1)))) ;;
  rr1 <- region (gen_c1guard_scan c iv) ;;
  vn <- tagq ;; vd <- tagq ;;
  th_stmt <- (if c1_use_ostage c then
                p0_th <- region (
                  accs <- gen_c1steps c iv (seq 0 (c1_steps c)) (repeat (ci_fz iv) (c1_nacc c)) ;;
                  wg <- imm "arith.muli" w (c1_grid c) ;;
                  cur_tile <- ib "arith.addi" (ci_bid iv) wg ;;
                  tb <- imm "arith.divui" cur_tile (c1_tpr c) ;;
                  tr <- imm "arith.remui" cur_tile (c1_tpr c) ;;
                  n0 <- imm "arith.muli" tr (c1_tile c) ;;
                  tbo <- imm "arith.muli" tb (c1_oc c) ;;
                  rowbase <- ib "arith.addi" tbo (ci_w16 iv) ;;
                  ret (accs, rowbase, n0)) ;;
                let '(((accs, rowbase), n0), mmas) := p0_th in
                wr0 <- gen_c1epi_ostage_wr c iv accs 0 ;;
                rd0 <- gen_c1epi_ostage_rd c iv rowbase n0 0 ;;
                wr1 <- gen_c1epi_ostage_wr c iv accs 1 ;;
                rd1 <- gen_c1epi_ostage_rd c iv rowbase n0 1 ;;
                let pass0 := AsyncSeq mmas (AsyncSeq sbar (AsyncSeq wr0 (AsyncSeq sbar rd0))) in
                ret (AsyncSeq pass0 (AsyncSeq sbar (AsyncSeq wr1 (AsyncSeq sbar rd1))))
              else
                th <- region (
                  accs <- gen_c1steps c iv (seq 0 (c1_steps c)) (repeat (ci_fz iv) (c1_nacc c)) ;;
                  wg <- imm "arith.muli" w (c1_grid c) ;;
                  cur_tile <- ib "arith.addi" (ci_bid iv) wg ;;
                  tb <- imm "arith.divui" cur_tile (c1_tpr c) ;;
                  tr <- imm "arith.remui" cur_tile (c1_tpr c) ;;
                  n0 <- imm "arith.muli" tr (c1_tile c) ;;
                  tbo <- imm "arith.muli" tb (c1_oc c) ;;
                  rowbase <- ib "arith.addi" tbo (ci_w16 iv) ;;
                  gen_c1epilogue c iv rowbase n0 accs) ;;
                ret (snd th)) ;;
  el <- region (
    wg <- imm "arith.muli" w (c1_grid c) ;;
    cur_tile <- ib "arith.addi" (ci_bid iv) wg ;;
    tb <- imm "arith.divui" cur_tile (c1_tpr c) ;;
    tr <- imm "arith.remui" cur_tile (c1_tpr c) ;;
    n0 <- imm "arith.muli" tr (c1_tile c) ;;
    tbo <- imm "arith.muli" tb (c1_oc c) ;;
    rowbase <- ib "arith.addi" tbo (ci_w16 iv) ;;
    gen_c1fallback c iv tb rowbase n0) ;;
  let vt := mk_vvote vn (vreg (fst rr1)) (c1_warps c) vd (AsyncBranchIf vd th_stmt (Some (snd el))) in
  ret (TkSingleVote inis (vreg (ci_has_work iv))
         (mk_trail_wv [p0] (vreg w) (vreg (ci_ntiles iv)) [] (snd gg) (snd rr1) vt AsyncSkip)).

Definition tcc1d_kernel (c : tcc1d) : tkernel := fst (gen_c1kernel c (mk_gst (c1_first c) [])).

Definition tcc1d_rs : ring_spec :=
  mk_ring_spec [0] c1_ns (fun b => if Nat.eqb b 2 then 1 else c1_ns) (fun b => b * c1_ns)
    1 false (fun _ => false) (fun _ => 1).

Definition tcc1d_threads (c : tcc1d) : role_id -> nat := fun _ => c1_nt c.

Definition tcc1d_plan (c : tcc1d) : smem_plan :=
  let base_bytes := c1_ns * (c1_sa_bytes c + c1_sb_bytes c) in
  mk_smem_plan
    [mk_smem_region 0 0 (c1_sa_bytes c);
     mk_smem_region 1 (c1_ns * c1_sa_bytes c) (c1_sb_bytes c);
     mk_smem_region 2 base_bytes (4 * c1_warps c)]
    base_bytes (base_bytes + 1056).

Definition tcc1d_sig (c : tcc1d) : list (string * string) :=
  [(vreg (c1_x c), c1_xtext c); (vreg (c1_w c), c1_wtext c); (vreg (c1_o c), c1_otext c);
   (vreg (c1_rows c), "index");
   (vreg (c1_px c), "index"); (vreg (c1_pw c), "index"); (vreg (c1_po c), "index")]%string.

Definition tcc1d_uc (k : tkernel) : list string := stmt_branch_conds (tk_prog c1_ns k).

Definition tcc1d_gate (c : tcc1d) (k : tkernel) : bool :=
  tk_gate c1_ns (c1_nt c) tcc1d_rs (tcc1d_uc k) (tcc1d_sig c) (tcc1d_plan c) k.

Theorem tcc1d_gate_one_role : forall c k, tcc1d_gate c k = true ->
  forall bo tc,
    bridge_safe (ring_st0g (S (2 * c1_ns)) (c1_nt c)) (solo (tk_trace c1_ns (c1_nt c) bo tc k)) /\
    thread_settled (tk_trace c1_ns (c1_nt c) bo tc k).
Proof.
  intros c k H.
  apply (tk_gate_one_role c1_ns (c1_nt c) tcc1d_rs (tcc1d_uc k) (tcc1d_sig c) (tcc1d_plan c) k);
    [unfold c1_ns; lia | exact H].
Qed.

Definition tcc1d_print_body (c : tcc1d) (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
    (ind : string) (k : tkernel) : string :=
  ext_preamble tcc1d_rs (tcc1d_threads c) (tcc1d_plan c) ind (ext_validator_prog (tk_prog c1_ns k)) (tk_init k) ++
  print_tk (ext_kernel_hook_elem rp rt tcc1d_rs) c1_ns ind k.
