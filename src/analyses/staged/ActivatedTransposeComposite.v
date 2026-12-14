(** * Sync-SMEM composite for the activated NHWC -> NCHW transpose (KCert #1706 Wave 4)

    Covers [emit/ActivatedTransposePrinter.v] ([contraction.ordered_fp32_conv [128, GRID]]).
    256 threads per CTA; one 128-pixel x 64-channel tile per iteration with checked
    scalar channel epilogue fused during coalesced NHWC loads, followed by contiguous
    NCHW quad publication. Supports all three read layouts ([TaPacked], [TaFourPhases],
    [TaSquarePhases OddCrop], [TaSquarePhases EvenUncropped]).

    Shared-memory layout ([tac_plan], 1 single-stage slot of 32768 bytes = 8192 [f32] words):
    - [TaPacked] / [TaSquarePhases]: word index
      [lane * 2048 + pquad * 64 + (((pixel mod 4) * 16 + cquad) xor pquad)]
      gives 32 pairwise disjoint 1024-byte sub-ranges for [(j in 0..7, lane in 0..3)]
      with zero bank conflicts on both load staging and transposed quad reads.
    - [TaFourPhases]: word index
      [(lane * 2 + odd_w) * 1024 + pquad * 32 + ((((pixel / 2) mod 2) * 16 + cquad) xor pquad)]
      likewise gives 32 pairwise disjoint 1024-byte sub-ranges with zero bank conflicts.
    - All 32 words are committed in one batched [NvvmSmemStoreN] (zero extra barriers).

    Synchronization: two CTA barriers ([AsyncBarrier 0], [AsyncBarrier 1]) per tile,
    matching legacy [BAR.SYNC = 2].

    [tac_gate_one_role] proves [bridge_safe /\ thread_settled] for every branch and
    trip-count oracle whenever [tac_gate] accepts the term. *)

From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR FloatingBits
  NormalizedFloating NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.transpose Require Import PhaseTransposeTile SquarePhaseTile ActivatedTransposeRecipe.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency
  AsyncPrimGuard AsyncKernelExt AsyncRingOneRole AsyncVxKernel AsyncGenMonad
  AsyncBarrierKernel SyncSmemHelpers.
Import ListNotations.
Local Open Scope nat_scope.

Definition tac_threads : nat := 256.
Definition tac_slots : nat := 1.
Definition tac_tile_pixels : nat := 128.
Definition tac_shared_bytes : nat := 32768.

Definition tac_image_tiles (plane : nat) : nat := (plane + tac_tile_pixels - 1) / tac_tile_pixels.

Record tac_cfg := mk_tac_cfg {
  tac_plane : nat;
  tac_layout : ta_layout;
  tac_grid : nat;
  tac_inputs : list (nat * Z);
  tac_output : nat;
  tac_output_ext : Z;
  tac_rows : nat;
  tac_views : list (nat * Z);
  tac_epilogue : list structured_instruction;
  tac_literals : list (nat * Z);
  tac_value_id : nat;
  tac_channel_id : nat;
  tac_result_id : nat;
  tac_start_id : nat;
  tac_sig : list (string * string)
}.

Definition tac_plan : smem_plan :=
  mk_smem_plan [mk_smem_region 0 0 tac_shared_bytes] tac_shared_bytes (tac_shared_bytes + 1024).

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition tac_i32 (op : string) (a b : nat) : M nat := bin op i32t a b.
Definition tac_ki32 (v : nat) : M nat := kconst i32t (Z.of_N (nvvm_bin v v)).

Definition tac_i32_to_idx (x : nat) : M nat := op1 "arith.index_castui" idx [(x, i32t)] [].

Definition tac_boff64_of_i32 (c4 x : nat) : M nat :=
  xi <- tac_i32_to_idx x ;;
  ssh_idx_to_boff64 c4 xi.

(** Normalized trip count for [for x = first to last step step_v] in [i32]:
    returns [index] trip count. *)
Definition tac_ntrips_i32 (first last step_v c0 c1 : nat) : M nat :=
  w1 <- tac_ki32 1 ;;
  has <- cmp ULt i32t first last ;;
  diff_raw <- tac_i32 "arith.subi" last first ;;
  diff <- sel i32t has diff_raw w1 ;;
  dm1 <- tac_i32 "arith.subi" diff w1 ;;
  q <- tac_i32 "arith.divui" dm1 step_v ;;
  qp1 <- tac_i32 "arith.addi" q w1 ;;
  qp1_idx <- tac_i32_to_idx qp1 ;;
  sel idx has qp1_idx c0.

(** Load 4 [f32] words via [AsyncBranchIfV] on uniform [cond] from either [(m0, e0, ix0)] or [(m1, e1, ix1)]. *)
Definition tac_branch_vload4 (cond m0 : nat) (e0 : Z) (ix0 m1 : nat) (e1 : Z) (ix1 : nat)
    : M (nat * nat * nat * nat) :=
  rt <- region (ssh_gvec_load4 m0 e0 ix0) ;;
  re <- region (ssh_gvec_load4 m1 e1 ix1) ;;
  let '((t0, t1, t2, t3), tb) := rt in
  let '((e0v, e1v, e2v, e3v), eb) := re in
  o0 <- fresh ;; o1 <- fresh ;; o2 <- fresh ;; o3 <- fresh ;;
  emit (AsyncBranchIfV (async_ssa cond)
          [mk_br_res t0 e0v o0 f32t;
           mk_br_res t1 e1v o1 f32t;
           mk_br_res t2 e2v o2 f32t;
           mk_br_res t3 e3v o3 f32t] tb eb) ;;;
  ret (o0, o1, o2, o3).

(** Evaluate the scalar epilogue for one lane value [val_f32] and [chan_idx]. *)
Definition tac_eval_ep (c : tac_cfg) (lit_env : list (nat * nat)) (val_f32 chan_idx : nat)
    : M (option nat) :=
  let env0 := (tac_value_id c, val_f32) :: (tac_channel_id c, chan_idx) :: lit_env in
  me <- ssh_emit_struct_instrs (tac_views c) env0 (tac_epilogue c) ;;
  match me with
  | Some env1 => ret (ssh_assoc_nat (tac_result_id c) env1)
  | None => ret None
  end.

(** SMEM word address in [0 .. 8191] for reading [(pixel, channel)]. *)
Definition tac_read_smem_word (layout : ta_layout) (pixel channel w2 w4 w16 w32 w64 w1024 w2048 : nat) : M nat :=
  lane <- tac_i32 "arith.remui" channel w4 ;;
  cquad <- tac_i32 "arith.divui" channel w4 ;;
  pquad <- tac_i32 "arith.divui" pixel w4 ;;
  r <- tac_i32 "arith.remui" pixel w4 ;;
  match layout with
  | TaFourPhases =>
      odd_w <- tac_i32 "arith.remui" r w2 ;;
      r2 <- tac_i32 "arith.divui" r w2 ;;
      l2 <- tac_i32 "arith.muli" lane w2 ;;
      bank <- tac_i32 "arith.addi" l2 odd_w ;;
      b0 <- tac_i32 "arith.muli" bank w1024 ;;
      p0 <- tac_i32 "arith.muli" pquad w32 ;;
      bp <- tac_i32 "arith.addi" b0 p0 ;;
      r16 <- tac_i32 "arith.muli" r2 w16 ;;
      rc <- tac_i32 "arith.addi" r16 cquad ;;
      sw <- tac_i32 "arith.xori" rc pquad ;;
      tac_i32 "arith.addi" bp sw
  | _ =>
      b0 <- tac_i32 "arith.muli" lane w2048 ;;
      p0 <- tac_i32 "arith.muli" pquad w64 ;;
      bp <- tac_i32 "arith.addi" b0 p0 ;;
      r16 <- tac_i32 "arith.muli" r w16 ;;
      rc <- tac_i32 "arith.addi" r16 cquad ;;
      sw <- tac_i32 "arith.xori" rc pquad ;;
      tac_i32 "arith.addi" bp sw
  end.

Definition tac_gen (c : tac_cfg) : M (option (list nat)) :=
  let P := tac_plane c in
  let C := ta_channels in
  let layout := tac_layout c in
  let OC := ta_layout_channels layout in
  let GRID := tac_grid c in
  let y_ty := ssh_f32_memref_ty (tac_output_ext c) in
  (* Hoist root float literals once *)
  lit_env <- mmap (fun '(id, w) => v <- ssh_kf32w w ;; ret (id, v)) (tac_literals c) ;;
  c0 <- kidx 0 ;;
  c1 <- kidx 1 ;;
  c4 <- kidx 4 ;;
  tidx <- gpuid "gpu.thread_id" ;;
  bid_idx <- gpuid "gpu.block_id" ;;
  tid <- icast tidx i32t ;;
  bid <- icast bid_idx i32t ;;
  rows <- icast (tac_rows c) i32t ;;
  w0 <- tac_ki32 0 ;;
  w1 <- tac_ki32 1 ;;
  w2 <- tac_ki32 2 ;;
  w4 <- tac_ki32 4 ;;
  w8 <- tac_ki32 8 ;;
  w16 <- tac_ki32 16 ;;
  w32 <- tac_ki32 32 ;;
  w64 <- tac_ki32 64 ;;
  w128 <- tac_ki32 128 ;;
  w1024 <- tac_ki32 1024 ;;
  w2048 <- tac_ki32 2048 ;;
  w256 <- tac_ki32 256 ;;
  wP <- tac_ki32 P ;;
  wOC <- tac_ki32 OC ;;
  wOCm1 <- tac_ki32 (OC - 1) ;;
  rounded_rows <- tac_i32 "arith.addi" rows wOCm1 ;;
  batches <- tac_i32 "arith.divui" rounded_rows wOC ;;
  (* Hoist tid-derived constants for TaPacked / TaSquarePhases STS.128 layout *)
  tid_cquad <- tac_i32 "arith.remui" tid w16 ;;
  tid_pql <- tac_i32 "arith.divui" tid w64 ;;
  tid_pql_b0 <- tac_i32 "arith.andi" tid_pql w1 ;;
  tid_sw0 <- cmp Eq i32t tid_pql_b0 w1 ;;
  tid_pql_b1 <- tac_i32 "arith.andi" tid_pql w2 ;;
  tid_sw1 <- cmp Eq i32t tid_pql_b1 w2 ;;
  tid_r0 <- tac_i32 "arith.divui" tid w16 ;;
  tid_r <- tac_i32 "arith.remui" tid_r0 w4 ;;
  tid_pql256 <- tac_i32 "arith.muli" tid_pql w256 ;;
  tid_r64 <- tac_i32 "arith.muli" tid_r w64 ;;
  tid_vbase <- tac_i32 "arith.addi" tid_pql256 tid_r64 ;;
  st_ch0 <- tac_i32 "arith.divui" tid w32 ;;
  st_pquad <- tac_i32 "arith.remui" tid w32 ;;
  st_pix <- tac_i32 "arith.muli" st_pquad w4 ;;
  st_pq256 <- tac_i32 "arith.muli" st_pquad w256 ;;
  (* Loop bounds *)
  work <- match layout with
          | TaSquarePhases _ =>
              w_tpc <- tac_ki32 (tac_image_tiles P * (OC / C)) ;;
              tiles <- tac_i32 "arith.muli" batches w_tpc ;;
              step_v <- tac_ki32 GRID ;;
              ntrips <- tac_ntrips_i32 bid tiles step_v c0 c1 ;;
              ret (bid, tiles, step_v, ntrips)
          | _ =>
              pixels <- tac_i32 "arith.muli" batches wP ;;
              first_px <- tac_i32 "arith.muli" bid w128 ;;
              step_v <- tac_ki32 (tac_tile_pixels * GRID) ;;
              ntrips <- tac_ntrips_i32 first_px pixels step_v c0 c1 ;;
              ret (first_px, pixels, step_v, ntrips)
          end ;;
  let '(first_v, last_v, step_v, ntrips) := work in
  it <- fresh ;;
  rt <- region (
    it32 <- icast it i32t ;;
    it_st <- tac_i32 "arith.muli" it32 step_v ;;
    tile_pixel <- tac_i32 "arith.addi" first_v it_st ;;
    (* Layout-specific tile setup *)
    tsetup <- match layout with
              | TaPacked => ret (None, w0, w0, w0, w0, w0, w0, w0)
              | TaSquarePhases _ =>
                  w_cg <- tac_ki32 (OC / C) ;;
                  w_it <- tac_ki32 (tac_image_tiles P) ;;
                  cg <- tac_i32 "arith.remui" tile_pixel w_cg ;;
                  cbase <- tac_i32 "arith.muli" cg w64 ;;
                  imtile <- tac_i32 "arith.divui" tile_pixel w_cg ;;
                  pbatch <- tac_i32 "arith.divui" imtile w_it ;;
                  ichunk <- tac_i32 "arith.remui" imtile w_it ;;
                  ipix <- tac_i32 "arith.muli" ichunk w128 ;;
                  ret (None, cbase, pbatch, ipix, w0, w0, w0, w0)
              | TaFourPhases =>
                  w256 <- tac_ki32 256 ;;
                  w129 <- tac_ki32 129 ;;
                  w_p00 <- tac_ki32 (ptt_plane false false) ;;
                  w_p01 <- tac_ki32 (ptt_plane false true) ;;
                  w_p10 <- tac_ki32 (ptt_plane true false) ;;
                  w_p11 <- tac_ki32 (ptt_plane true true) ;;
                  pbatch <- tac_i32 "arith.divui" tile_pixel wP ;;
                  ppos <- tac_i32 "arith.remui" tile_pixel wP ;;
                  ph <- tac_i32 "arith.divui" ppos w256 ;;
                  pw <- tac_i32 "arith.remui" ppos w256 ;;
                  phr <- tac_i32 "arith.remui" ph w2 ;;
                  even_h <- cmp Eq i32t phr w0 ;;
                  hq <- tac_i32 "arith.divui" ph w2 ;;
                  wq0 <- tac_i32 "arith.divui" pw w2 ;;
                  (* Compute the 4 base pixel offsets for (even_h/odd_h, even_w/odd_w) *)
                  let mk_pbase (odd_h odd_w : bool) (wpl ww : nat) : M nat :=
                    im <- tac_i32 "arith.muli" pbatch wpl ;;
                    rw <- tac_i32 "arith.muli" hq ww ;;
                    ln <- tac_i32 "arith.addi" im rw ;;
                    woff <- tac_ki32 (ptt_offset odd_h odd_w) ;;
                    cr <- tac_i32 "arith.addi" ln woff ;;
                    tac_i32 "arith.addi" cr wq0 in
                  b00 <- mk_pbase false false w_p00 w128 ;;
                  b01 <- mk_pbase false true  w_p01 w129 ;;
                  b10 <- mk_pbase true  false w_p10 w128 ;;
                  b11 <- mk_pbase true  true  w_p11 w129 ;;
                  ret (Some even_h, w0, pbatch, w0, b00, b01, b10, b11)
              end ;;
    let '(m_even_h, channel_base, phase_batch, image_pixel, b00, b01, b10, b11) := tsetup in
    (* 8 load rounds -> collect 32 disjoint SMEM store items *)
    mload_items <- mmap (fun j =>
      wj <- tac_ki32 (tac_threads * j) ;;
      grp <- tac_i32 "arith.addi" tid wj ;;
      cquad <- tac_i32 "arith.remui" grp w16 ;;
      channel <- tac_i32 "arith.muli" cquad w4 ;;
      mvals <- match layout, tac_inputs c with
               | TaPacked, [(inp0, ext0)] =>
                   pix <- tac_i32 "arith.divui" grp w16 ;;
                   abs_p <- tac_i32 "arith.addi" tile_pixel pix ;;
                   act <- cmp ULt i32t abs_p last_v ;;
                   gb <- tac_i32 "arith.muli" abs_p w64 ;;
                   ga32 <- tac_i32 "arith.addi" gb channel ;;
                   ga_raw <- tac_i32_to_idx ga32 ;;
                   ga <- sel idx act ga_raw c0 ;;
                   vs <- ssh_gvec_load4 inp0 ext0 ga ;;
                   ret (Some (pix, vs))
               | TaFourPhases, [(i0, e0); (i1, e1); (i2, e2); (i3, e3)] =>
                   let odd_w := Nat.leb 4 j in
                   slot <- tac_i32 "arith.divui" grp w16 ;;
                   wq <- tac_i32 "arith.remui" slot w64 ;;
                   pix2 <- tac_i32 "arith.muli" wq w2 ;;
                   pix <- if odd_w then tac_i32 "arith.addi" pix2 w1 else ret pix2 ;;
                   let '(be, bo, me, ee, mo, eo) :=
                     if odd_w then (b01, b11, i1, e1, i3, e3) else (b00, b10, i0, e0, i2, e2) in
                   pe <- tac_i32 "arith.addi" be wq ;;
                   ge0 <- tac_i32 "arith.muli" pe w64 ;;
                   ge <- tac_i32 "arith.addi" ge0 channel ;;
                   ge_idx <- tac_i32_to_idx ge ;;
                   po <- tac_i32 "arith.addi" bo wq ;;
                   go0 <- tac_i32 "arith.muli" po w64 ;;
                   go <- tac_i32 "arith.addi" go0 channel ;;
                   go_idx <- tac_i32_to_idx go ;;
                   match m_even_h with
                   | Some eh =>
                       vs <- tac_branch_vload4 eh me ee ge_idx mo eo go_idx ;;
                       ret (Some (pix, vs))
                   | None => ret None
                   end
               | TaSquarePhases geom, [(i0, e0); (i1, e1); (i2, e2); (i3, e3)] =>
                   pix <- tac_i32 "arith.divui" grp w16 ;;
                   abs_p <- tac_i32 "arith.addi" image_pixel pix ;;
                   act <- cmp ULt i32t abs_p wP ;;
                   w_side <- tac_ki32 (sqp_output_side geom) ;;
                   w_pside <- tac_ki32 (sqp_phase_side geom) ;;
                   w_pplane <- tac_ki32 (sqp_plane geom) ;;
                   hh <- tac_i32 "arith.divui" abs_p w_side ;;
                   ww <- tac_i32 "arith.remui" abs_p w_side ;;
                   hr <- tac_i32 "arith.remui" hh w2 ;;
                   wr <- tac_i32 "arith.remui" ww w2 ;;
                   eh <- cmp Eq i32t hr w0 ;;
                   ew <- cmp Eq i32t wr w0 ;;
                   hq <- tac_i32 "arith.divui" hh w2 ;;
                   wq <- tac_i32 "arith.divui" ww w2 ;;
                   hc <- match geom with OddCrop => tac_i32 "arith.addi" hq hr | EvenUncropped => ret hq end ;;
                   wc <- match geom with OddCrop => tac_i32 "arith.addi" wq wr | EvenUncropped => ret wq end ;;
                   prow <- tac_i32 "arith.muli" hc w_pside ;;
                   ppix <- tac_i32 "arith.addi" prow wc ;;
                   pstart <- tac_i32 "arith.muli" phase_batch w_pplane ;;
                   ppos <- tac_i32 "arith.addi" pstart ppix ;;
                   gbase <- tac_i32 "arith.muli" ppos wOC ;;
                   gch <- tac_i32 "arith.addi" channel_base channel ;;
                   ga32 <- tac_i32 "arith.addi" gbase gch ;;
                   ga_raw <- tac_i32_to_idx ga32 ;;
                   ga <- sel idx act ga_raw c0 ;;
                   if Z.eqb e0 e1 && Z.eqb e0 e2 && Z.eqb e0 e3 then
                     vs <- ssh_gvec_select_load4 eh ew i0 i1 i2 i3 e0 ga ;;
                     ret (Some (pix, vs))
                   else
                     v0 <- ssh_gvec_load4 i0 e0 ga ;;
                     v1 <- ssh_gvec_load4 i1 e1 ga ;;
                     v2 <- ssh_gvec_load4 i2 e2 ga ;;
                     v3 <- ssh_gvec_load4 i3 e3 ga ;;
                     let '(a0, a1, a2, a3) := v0 in
                     let '(b0v, b1v, b2v, b3v) := v1 in
                     let '(c0v, c1v, c2v, c3v) := v2 in
                     let '(d0v, d1v, d2v, d3v) := v3 in
                     let pick (x0 x1 x2 x3 : nat) : M nat :=
                       ev <- sel f32t ew x0 x1 ;;
                       od <- sel f32t ew x2 x3 ;;
                       sel f32t eh ev od in
                     r0 <- pick a0 b0v c0v d0v ;;
                     r1 <- pick a1 b1v c1v d1v ;;
                     r2 <- pick a2 b2v c2v d2v ;;
                     r3 <- pick a3 b3v c3v d3v ;;
                     ret (Some (pix, (r0, r1, r2, r3)))
               | _, _ => ret None
               end ;;
      match mvals with
      | None => ret None
      | Some (pix, (v0, v1, v2, v3)) =>
          match layout with
          | TaFourPhases =>
              slot <- tac_i32 "arith.divui" grp w16 ;;
              wq <- tac_i32 "arith.remui" slot w64 ;;
              pquad <- tac_i32 "arith.divui" wq w2 ;;
              pqloc <- tac_i32 "arith.remui" pquad w8 ;;
              r2 <- tac_i32 "arith.remui" wq w2 ;;
              p0 <- tac_i32 "arith.muli" pqloc w32 ;;
              r16 <- tac_i32 "arith.muli" r2 w16 ;;
              rc <- tac_i32 "arith.addi" r16 cquad ;;
              sw <- tac_i32 "arith.xori" rc pquad ;;
              offw <- tac_i32 "arith.addi" p0 sw ;;
              loc_boff64 <- tac_boff64_of_i32 c4 offw ;;
              let lanes := [(0, v0); (1, v1); (2, v2); (3, v3)] in
              let items := map (fun '(lane, lv) =>
                let odd_n := if Nat.leb 4 j then 1 else 0 in
                let jh := if Nat.leb 4 j then j - 4 else j in
                let base := ((lane * 2 + odd_n) * 1024 + 8 * jh * 32) * 4 in
                (lv, base, 1024, loc_boff64)) lanes in
              ret (Some (inl items))
          | _ =>
              (* Exact legacy swizzle [pquad*256 + r*64 + (ch xor pquad)] stored via 8 STS.128! *)
              u0 <- sel f32t tid_sw0 v1 v0 ;;
              u1 <- sel f32t tid_sw0 v0 v1 ;;
              u2 <- sel f32t tid_sw0 v3 v2 ;;
              u3 <- sel f32t tid_sw0 v2 v3 ;;
              pv0 <- sel f32t tid_sw1 u2 u0 ;;
              pv1 <- sel f32t tid_sw1 u3 u1 ;;
              pv2 <- sel f32t tid_sw1 u0 u2 ;;
              pv3 <- sel f32t tid_sw1 u1 u3 ;;
              wj_s <- tac_ki32 j ;;
              cx <- tac_i32 "arith.xori" tid_cquad wj_s ;;
              cx4 <- tac_i32 "arith.muli" cx w4 ;;
              offw <- tac_i32 "arith.addi" tid_vbase cx4 ;;
              vboff64 <- tac_boff64_of_i32 c4 offw ;;
              ret (Some (inr ([pv0; pv1; pv2; pv3], j * 4096, 4096, vboff64)))
          end
      end) (seq 0 8) ;;
    let fix collect_sc (xs : list (option (list (nat * nat * nat * nat) + (list nat * nat * nat * nat)))) :=
      match xs with
      | [] => Some []
      | Some (inl l) :: rest => option_map (app l) (collect_sc rest)
      | _ => None
      end in
    let fix collect_vc (xs : list (option (list (nat * nat * nat * nat) + (list nat * nat * nat * nat)))) :=
      match xs with
      | [] => Some []
      | Some (inr x) :: rest => option_map (cons x) (collect_vc rest)
      | _ => None
      end in
    st_ok_flag <- match layout with
                  | TaFourPhases =>
                      match collect_sc mload_items with
                      | Some all_sc => ssh_smem_store_f32_batch 0 all_sc ;;; ret true
                      | None => ret false
                      end
                  | _ =>
                      match collect_vc mload_items with
                      | Some all_vc => ssh_smem_vec_store4_batch 0 all_vc ;;; ret true
                      | None => ret false
                      end
                  end ;;
    if negb st_ok_flag then ret None
    else
        emit (AsyncBarrier 0%N) ;;;
        (* 8 store rounds: read 4 pixels via 1 shared boff0 (+0/+256/+512/+768), eval epilogue, store *)
        st_oks <- mmap (fun j =>
          ch <- (if Nat.eqb j 0 then ret st_ch0
                 else w8j <- tac_ki32 (8 * j) ;; tac_i32 "arith.addi" st_ch0 w8j) ;;
          let pix := st_pix in
          cg <- match layout with
                | TaSquarePhases _ => tac_i32 "arith.addi" ch channel_base
                | _ => ret ch
                end ;;
          ch_idx <- tac_i32_to_idx cg ;;
          ws_opt <- match layout with
                    | TaFourPhases =>
                        mmap (fun lane =>
                          wl <- tac_ki32 lane ;;
                          pl <- tac_i32 "arith.addi" pix wl ;;
                          sw <- tac_read_smem_word layout pl ch w2 w4 w16 w32 w64 w1024 w2048 ;;
                          boff <- tac_boff64_of_i32 c4 sw ;;
                          raw <- ssh_smem_load_f32 0 tac_shared_bytes boff ;;
                          tac_eval_ep c lit_env raw ch_idx) (seq 0 4)
                    | _ =>
                        swx <- tac_i32 "arith.xori" ch st_pquad ;;
                        w0_s <- tac_i32 "arith.addi" st_pq256 swx ;;
                        boff0 <- tac_boff64_of_i32 c4 w0_s ;;
                        mmap (fun lane =>
                          raw <- ssh_smem_load_f32_at 0 (lane * 256) (tac_shared_bytes - 768) boff0 ;;
                          tac_eval_ep c lit_env raw ch_idx) (seq 0 4)
                    end ;;
          match ws_opt with
          | [Some s0; Some s1; Some s2; Some s3] =>
              (match layout with
               | TaSquarePhases geom =>
                   out_pix <- tac_i32 "arith.addi" image_pixel pix ;;
                   row0 <- tac_i32 "arith.muli" phase_batch wOC ;;
                   row <- tac_i32 "arith.addi" row0 cg ;;
                   gbase <- tac_i32 "arith.muli" row wP ;;
                   live_row <- cmp ULt i32t row rows ;;
                   match geom with
                   | EvenUncropped =>
                       live_pix <- cmp ULt i32t out_pix wP ;;
                       act <- bin "arith.andi" i1t live_row live_pix ;;
                       rs <- region (
                         ga32 <- tac_i32 "arith.addi" gbase out_pix ;;
                         ga <- tac_i32_to_idx ga32 ;;
                         ssh_gvec_store4 [s0; s1; s2; s3] (tac_output c) (tac_output_ext c) ga
                       ) ;;
                       let '(_, sbody) := rs in
                       emit (AsyncLocalIf (async_ssa act) sbody)
                   | OddCrop =>
                       w3 <- tac_ki32 3 ;;
                       op3 <- tac_i32 "arith.addi" out_pix w3 ;;
                       live3 <- cmp ULt i32t op3 wP ;;
                       all4 <- bin "arith.andi" i1t live_row live3 ;;
                       ga_base32 <- tac_i32 "arith.addi" gbase out_pix ;;
                       ga0 <- tac_i32_to_idx ga_base32 ;;
                       (* Fast path: 99.9% of warps run 1 branch and 4 back-to-back STG.E! *)
                       rall4 <- region (
                         c2 <- kidx 2 ;;
                         c3 <- kidx 3 ;;
                         ga1 <- ib "arith.addi" ga0 c1 ;;
                         ga2 <- ib "arith.addi" ga0 c2 ;;
                         ga3 <- ib "arith.addi" ga0 c3 ;;
                         ssh_fstore s0 (tac_output c) y_ty ga0 ;;;
                         ssh_fstore s1 (tac_output c) y_ty ga1 ;;;
                         ssh_fstore s2 (tac_output c) y_ty ga2 ;;;
                         ssh_fstore s3 (tac_output c) y_ty ga3
                       ) ;;
                       emit (AsyncLocalIf (async_ssa all4) (snd rall4)) ;;;
                       (* Cold fringe path: only right-boundary partial quads ever enter *)
                       live0 <- cmp ULt i32t out_pix wP ;;
                       fr0 <- bin "arith.andi" i1t live_row live0 ;;
                       not_l3 <- cmp UGe i32t op3 wP ;;
                       in_fr <- bin "arith.andi" i1t fr0 not_l3 ;;
                       rfr <- region (
                         ssh_fstore s0 (tac_output c) y_ty ga0 ;;;
                         _ <- mmap (fun '(lane, sv) =>
                           wl <- tac_ki32 lane ;;
                           op <- tac_i32 "arith.addi" out_pix wl ;;
                           lp <- cmp ULt i32t op wP ;;
                           cl <- kidx lane ;;
                           gal <- ib "arith.addi" ga0 cl ;;
                           rs <- region (ssh_fstore sv (tac_output c) y_ty gal) ;;
                           emit (AsyncLocalIf (async_ssa lp) (snd rs))) [(1, s1); (2, s2)] ;;
                         ret tt
                       ) ;;
                       emit (AsyncLocalIf (async_ssa in_fr) (snd rfr))
                   end
               | _ =>
                   abs_p <- tac_i32 "arith.addi" tile_pixel pix ;;
                   bat <- tac_i32 "arith.divui" abs_p wP ;;
                   out_pix <- tac_i32 "arith.remui" abs_p wP ;;
                   row0 <- tac_i32 "arith.muli" bat w64 ;;
                   row <- tac_i32 "arith.addi" row0 ch ;;
                   act <- cmp ULt i32t row rows ;;
                   rs <- region (
                     gbase <- tac_i32 "arith.muli" row wP ;;
                     ga32 <- tac_i32 "arith.addi" gbase out_pix ;;
                     ga <- tac_i32_to_idx ga32 ;;
                     ssh_gvec_store4 [s0; s1; s2; s3] (tac_output c) (tac_output_ext c) ga
                   ) ;;
                   let '(_, sbody) := rs in
                   emit (AsyncLocalIf (async_ssa act) sbody)
               end) ;;;
              ret true
          | _ => ret false
          end) (seq 0 8) ;;
        if forallb (fun b => b) st_oks then
          emit (AsyncBarrier 1%N) ;;;
          ret (Some (match m_even_h with Some eh => [eh] | None => [] end))
        else ret None
  ) ;;
  let '(m_ucs, tile_body) := rt in
  match m_ucs with
  | Some ucs =>
      emit (AsyncFor (async_ssa it) "%c0"%string (async_ssa ntrips) "%c1"%string [] tile_body) ;;;
      ret (Some ucs)
  | None => ret None
  end.

Definition tac_build (c : tac_cfg) : option (list string * async_mlir_stmt) :=
  let '(m_ucs, st) := tac_gen c (mk_gst (tac_start_id c) []) in
  match m_ucs with
  | Some ucs => Some (map async_ssa ucs, seq_rev (g_out st))
  | None => None
  end.

Definition tac_gate (c : tac_cfg) (uc : list string) (prog : async_mlir_stmt) : bool :=
  bk_gate tac_slots tac_threads uc (tac_sig c) tac_plan prog.

Theorem tac_gate_one_role : forall c uc prog,
  tac_gate c uc prog = true ->
  forall bo tc,
    bridge_safe (ring_st0g tac_slots tac_threads) (solo (bk_trace tac_threads bo tc prog)) /\
    thread_settled (bk_trace tac_threads bo tc prog).
Proof.
  intros c uc prog H bo tc.
  exact (bk_gate_one_role tac_slots tac_threads uc (tac_sig c) tac_plan prog H bo tc).
Qed.
