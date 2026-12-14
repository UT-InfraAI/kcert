(** * The printed plan of the direct TF32 [wgmma] convolution kernel (study/compiler_requests/h100-wgmma-conv).
    The kernel of spec/machine/WgmmaConvContraction.v runs 384 threads per
    block: a TMA producer warpgroup and two consumer warpgroups, which compute
    the two [64]-slot halves of one [128]-pixel by [OC]-channel block tile.

    The source is the NHWC form of the generalized TF32 convolution template
    (bench/problems/kernelbench_conv_standard/nhwc.py): one input channel of
    width [W*IC] read through windows of width [KW*IC] at the column stride
    [IC] (a convolution of unit column stride), so its term [k] is
    [kh*KW*IC + kw*IC + ic]. A K chunk is [CH] consecutive terms of one tap,
    [CH = 32] when [IC] is a multiple of 32 and [16] otherwise ([wc_chunk]):
    one TMA box of the rounded NHWC input ([CH] channels x the block tile's
    pixels at the tap's offset) and one of the rounded KRSC weight ([CH]
    channels x [OC] rows of the tap) per chunk.

    A stage of the ring is [32] words wide: one chunk for [CH = 32], two
    consecutive chunks for [CH = 16] ([wc_chunks_per_stage]: two taps per
    stage when [IC = 16]). Chunk [h] of a stage is its sub-stage [h], laid
    out like a one-chunk stage at stage byte [h*SUB] ([SUB = (128+OC)*4*CH],
    [wc_sub_bytes]): the A block tile ([128] rows of [CH] words, half [j] at
    [64*4*CH*j]) and then the B tile ([OC] rows of [CH] words), each in the
    canonical K-major layout with the swizzle of its row width
    ([SWIZZLE_128B] for 128-byte rows, [SWIZZLE_64B] for 64-byte rows). The
    ring has [wc_stages] stages of [32] KB for [OC = 128] ([3] for [CH = 32],
    two blocks per SM; [6] for [CH = 16], one block per SM, or [4] with the
    TMA store epilogue), and [4] stages of [24] KB ([OC = 64]) or [20] KB
    ([OC = 32]) with two blocks per SM, from the 1024-byte aligned shared address [base].
    A tile of [NCH] chunks fills [ceil(NCH/chunks_per_stage)] stages
    ([wc_tile_stages]); for [CH = 16] and an odd [NCH] its last stage holds
    one chunk. Step [st] of a unit tile reads stage [st / stage_steps] of the
    tile ([stage_steps = chunks_per_stage*CH/8]), sub-stage [q / (CH/8)] and
    K slice [q mod (CH/8)] (bytes [32*slice] of a row), where
    [q = st mod stage_steps]; the stages of a block are numbered across its
    tiles and stage [g] uses ring stage [g mod stages].

    The staging lemma (the TMA boxes place a staged image of each unit
    instance) is the printer's part; this file gives the descriptors. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Spec.target Require Import WgmmaSwizzleShift.
Import ListNotations.
Open Scope nat_scope.

(** ** Geometry *)
(** The channel count of the NHWC form: its flattened column stride. *)
Definition wc_ic s := tg_stride_w s.
Definition wc_chunk s := if Nat.eqb (wc_ic s mod 32) 0 then 32 else 16.
Definition wc_chunk_steps s := wc_chunk s/8.
Definition wc_row_bytes s : Z := (4*Z.of_nat (wc_chunk s))%Z.
(** Chunks per stage: two 16-word chunks (two taps of #63) or one 32-word chunk, so a stage is 32 words wide. *)
Definition wc_chunks_per_stage s := if Nat.eqb (wc_chunk s) 16 then 2 else 1.
Definition wc_stage_steps s := wc_chunks_per_stage s*wc_chunk_steps s.
(** Blocks per SM: two for 32-word chunks (#55), one for 16-word chunks (#63), whose deeper ring and single
    block measured faster on the H100 PCIe. *)
(** ** Tap reuse: one rollback switch
    [wc_tap_reuse_adopted] turns on the tap-reuse form ([wc_tapreuseb]) for the plans of [32]-word chunks with
    [OC = 64] or [32] and filters of [2] to [7] columns (L1 #65 and #78). A stage of the [A] ring then holds, for one
    filter row and all channel chunks, one input region of [TH] rows of [RW] pixels ([wc_tr_rw]: at least
    [TW + KW - 1]); the [A] descriptor of tap [kw] points at the region's row [kw] past the half's first row
    ([wc_tr_a_descriptor]). Its start is [128*kw] bytes past a 1024-byte pattern boundary and its base offset is
    [0]: the reads of these descriptors rest on the h100@v0 shifted-descriptor premise
    ([h100_wgmma_sw128_shift_conformance], spec/target/WgmmaSwizzleShift.v; restated 2026-11-24 with base offset
    0, #1117). A second ring holds the [B] tiles of one tap. Setting the switch to [false] prints the one-ring form
    of window 5 unchanged, and no printed kernel then rests on the premise.
    Rollback: set [wc_tap_reuse_adopted] to [false], rebuild the compiler (make proof, extract/build_public.py
    native), and rerun the wgmma conv API test, which then checks that #65 and #78 print the one-ring form. *)
(* Rolled back 2026-11-17: on a TACC Vista GH200 (the Hopper GH100 die) the shifted-descriptor litmus refuted the
   premise. All 24 premise rows mismatched, and every output matched the relative map (the swizzle taken from the
   start address, the base offset ignored). See docs/TARGET_PROFILES.md. The premise is restated with base offset
   0 (#1117), which the same run's diagnostic rows support; the switch stays off until the restated litmus and the
   timed runs of the form pass on a GH200. *)
Definition wc_tap_reuse_adopted : bool := false.
(** The filter columns and rows of the NHWC form, and the channel chunks of a tap. *)
Definition wc_kw s := tg_kernel_w s/wc_ic s.
Definition wc_kh s := tg_kernel_h s.
Definition wc_cpt s := wc_ic s/wc_chunk s.
Definition wc_taps s := wc_kh s*wc_kw s.
(** The form needs [32]-word chunks, [OC] in [{32, 64}], [2] to [7] filter columns (the premise's shifts), and a ring
    that fits: one channel chunk at [OC = 32] (two blocks per SM, a 68 KB ring), at most two at [OC = 64] (one block
    per SM, at most a 200 KB ring). *)
(** In the source, [tg_stride_w] is the number of words between adjacent
    output columns. A TMA input column groups this many words. A filter row
    and its padding need only be multiples of the staging chunk. *)
Definition wc_pixel_alignedb s :=
  Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_kernel_w s mod wc_ic s) 0 &&
  Nat.eqb (tg_pad_w s mod wc_ic s) 0.
Definition wc_box_left s := (tg_pad_w s+wc_ic s-1)/wc_ic s.
Definition wc_box_shift s := wc_box_left s*wc_ic s-tg_pad_w s.

Definition wc_tapreuseb s :=
  (wc_tap_reuse_adopted && wc_pixel_alignedb s) && Nat.eqb (wc_chunk s) 32 &&
  (Nat.eqb (tg_out_channels s) 64 || Nat.eqb (tg_out_channels s) 32) && Nat.leb 2 (wc_kw s) && Nat.leb (wc_kw s) 7 &&
  Nat.leb (wc_cpt s) (if Nat.eqb (tg_out_channels s) 32 then 1 else 2).
(** ** The im2col form: one rollback switch
    [wc_im2col_adopted] turns on the im2col form ([wc_im2colb]) for the plans of [32]-word chunks with [OC] in
    [{64, 128}] whose padding, filter extent and dilation fit the narrow ranges of the h100@v0 TMA im2col load
    premise ([h100_tma_im2col_conformance], spec/target/TmaIm2col.v; adopted 2026-11-17, pending device validation).
    Its block tiles are linear ([wc_linear]: 128 consecutive output positions of the flattened (batch, row, column)
    order), and one block of 288 threads runs two of them at once, a [256]-position super tile: consumer [j] runs
    machine tile [2*T + j] (both of its [64]-slot halves, two [m64nOCk8] chains), and the producer stages, per chunk,
    one [SWIZZLE_128B] im2col box of [256] pixels by [32] channels (the A rows of the four halves, half [ut mod 4] at
    [64*128*(ut mod 4)] bytes) and the weight box after it. The machine's grid is twice the launch grid (two machine
    blocks per printed block), so the ring stage of a step keeps the formula [wc_stage]. One block per SM, a ring of
    [4] stages of [48] KB ([OC = 128]) or [5] of [40] KB ([OC = 64]).
    Rollback: set [wc_im2col_adopted] to [false], rebuild the compiler (make proof, extract/build_public.py native),
    and rerun the wgmma conv API test, which then checks that no plan prints the im2col form; the plans of v11 print
    unchanged, and no printed kernel rests on the premise. *)
Definition wc_im2col_adopted : bool := true.
(** The premise's ranges: offsets [kw <= 15] and [(KH - 1)*DH <= 15], paddings at most [15] (corners [-PW], [-PH]
    and [PW - (KW-1)], [PH - (KH-1)*DH] in [[-16, 15]]). *)
Definition wc_i2_rangesb s :=
  Nat.leb (wc_kw s-1) 15 && Nat.leb ((wc_kh s-1)*tg_dilation_h s) 15 &&
  Nat.leb (tg_pad_w s/wc_ic s) 15 && Nat.leb (tg_pad_h s) 15.
Definition wc_im2colb s :=
  (wc_im2col_adopted && wc_pixel_alignedb s) && negb (wc_tapreuseb s) && Nat.eqb (wc_chunk s) 32 &&
  (Nat.eqb (tg_out_channels s) 128 || Nat.eqb (tg_out_channels s) 64 || Nat.eqb (tg_out_channels s) 32) && wc_i2_rangesb s.
(** The linear geometry of the im2col form. *)
Definition wc_i2_geometry : wc_geometry := {|wc_tw:=128;wc_th:=1;wc_linear:=true|}.
(** A rectangular TMA box for a strided convolution spans exactly one output row.
    Its other 127 slots advance along the flattened column stride. *)
Definition wc_strided_row_geometry := {|wc_tw:=128;wc_th:=1;wc_linear:=false|}.

Lemma wc_strided_box_row : forall s t n kh, n<128 ->
  (wc_slot_oh s wc_strided_row_geometry t n)*tg_stride_h s+kh*tg_dilation_h s =
  wc_tile_oh0 s wc_strided_row_geometry t*tg_stride_h s+kh*tg_dilation_h s.
Proof.
  intros s t n kh N. unfold wc_slot_oh. cbn [wc_strided_row_geometry wc_linear wc_tw].
  rewrite Nat.div_small by exact N. rewrite Nat.add_0_r; reflexivity.
Qed.

(** The two coordinates supplied to a tiled load of a chunk. [left] moves
    the origin left by complete tensor-map columns. [shift] restores the
    requested padding in words, including a partial column. *)
Lemma wc_strided_box_column : forall s ow j c,
  0<wc_ic s ->
  let z:=wc_box_shift s+j*wc_chunk s in
  ((Z.of_nat ow+Z.of_nat (z/wc_ic s)-Z.of_nat (wc_box_left s))*Z.of_nat (wc_ic s)+
    Z.of_nat (z mod wc_ic s)+Z.of_nat c =
   Z.of_nat ow*Z.of_nat (wc_ic s)-Z.of_nat (tg_pad_w s)+Z.of_nat (j*wc_chunk s)+Z.of_nat c)%Z.
Proof.
  intros s ow j c IC z. pose proof (Nat.div_mod_eq z (wc_ic s)) as Zdiv.
  assert (Pad:tg_pad_w s <= wc_box_left s*wc_ic s).
  { unfold wc_box_left. pose proof (Nat.div_mod_eq (tg_pad_w s+wc_ic s-1) (wc_ic s)).
    pose proof (Nat.mod_upper_bound (tg_pad_w s+wc_ic s-1) (wc_ic s) ltac:(lia)); nia. }
  assert (E:z+tg_pad_w s=wc_box_left s*wc_ic s+j*wc_chunk s)
    by (unfold z,wc_box_shift; lia).
  nia.
Qed.

Lemma wc_strided_box_chunk_fits : forall s j c,
  0<wc_ic s -> 0<wc_chunk s -> wc_ic s mod wc_chunk s=0 ->
  tg_pad_w s mod wc_chunk s=0 -> c<wc_chunk s ->
  (wc_box_shift s+j*wc_chunk s) mod wc_ic s+c < wc_ic s.
Proof.
  intros s j c IC CH ICalign PCalign C. set (z:=wc_box_shift s+j*wc_chunk s).
  assert (Pad:tg_pad_w s<=wc_box_left s*wc_ic s).
  { unfold wc_box_left. pose proof (Nat.div_mod_eq (tg_pad_w s+wc_ic s-1) (wc_ic s)).
    pose proof (Nat.mod_upper_bound (tg_pad_w s+wc_ic s-1) (wc_ic s) ltac:(lia)); nia. }
  pose proof (Nat.div_mod_eq (wc_ic s) (wc_chunk s)) as Ai.
  pose proof (Nat.div_mod_eq (tg_pad_w s) (wc_chunk s)) as Ap.
  assert (Zeq:z+tg_pad_w s=wc_box_left s*wc_ic s+j*wc_chunk s) by (unfold z,wc_box_shift; lia).
  pose proof (Nat.div_mod_eq z (wc_ic s)) as Az.
  pose proof (Nat.mod_upper_bound z (wc_ic s) ltac:(lia)) as R.
  assert (D:(Z.of_nat (wc_chunk s) | Z.of_nat (wc_ic s)-Z.of_nat (z mod wc_ic s))%Z).
  { exists (Z.of_nat (wc_ic s/wc_chunk s)*(1+Z.of_nat (z/wc_ic s)-Z.of_nat (wc_box_left s))+
            Z.of_nat (tg_pad_w s/wc_chunk s)-Z.of_nat j)%Z. nia. }
  destruct D as [k D]. assert (0<k)%Z by nia. nia.
Qed.

(** The NHWC form the im2col form serves (the printer's gate, emit/WgmmaConvPrinter.v [wc_shape_gateb], implies it):
    one flattened channel of width [W*IC], unit row stride, unit flattened column dilation, one depth plane. *)
Definition wc_i2_shapeb s :=
  Nat.eqb (tg_in_channels s) 1 && Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 && Nat.eqb (tg_pad_d s) 0 &&
  Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_dilation_w s) 1 && Nat.ltb 0 (wc_ic s) &&
  Nat.eqb (tg_width s mod wc_ic s) 0 && Nat.eqb (tg_kernel_w s mod wc_ic s) 0 && Nat.eqb (tg_pad_w s mod wc_ic s) 0.
(** The A rows of a stage: [128] (a block tile), or [256] for the im2col form (two machine tiles); the unit tiles
    of a stage ([ut mod halves]). *)
Definition wc_a_rows s := if wc_im2colb s then 256 else 128.
Definition wc_halves s := if wc_im2colb s then 4 else 2.
Definition wc_a_bytes s : Z := (Z.of_nat (wc_a_rows s)*wc_row_bytes s)%Z.
(** The bytes of one chunk's A and B boxes: a sub-stage. *)
Definition wc_sub_bytes s : Z := ((Z.of_nat (wc_a_rows s)+Z.of_nat (tg_out_channels s))*wc_row_bytes s)%Z.
Definition wc_stage_bytes s : Z := (Z.of_nat (wc_chunks_per_stage s)*wc_sub_bytes s)%Z.
Definition wc_blocks s := if wc_tapreuseb s then (if Nat.eqb (tg_out_channels s) 32 then 2 else 1)
  else if wc_im2colb s then 1 else if Nat.eqb (wc_chunk s) 32 then 2 else 1.
(** ** The TMA store epilogue: one rollback switch
    [wc_tma_store_adopted] turns on the TMA store epilogue (analyses/numerics/WgmmaConvStore.v) for the one-block
    plans (#63). Its correctness rests on the h100@v0 bulk-store premise ([h100_tma_bulk_store_conformance],
    spec/target/TmaBulkStore.v), adopted 2026-11-15. Setting it to [false] prints the direct-store epilogue of v6,
    with the 12-stage ring, and no printed kernel then rests on the premise.
    Rolled back 2026-11-16 (H100 PCIe window 3): the premise's litmus passed, but the v7 #63 kernel printed with the
    switch on stopped with an illegal instruction (study/compiler_requests/h100-wgmma-conv/README.md). *)
Definition wc_tma_store_adopted : bool := false.
Definition wc_storesb s := wc_tma_store_adopted && negb (wc_im2colb s) && Nat.eqb (wc_blocks s) 1.
(** With the store epilogue the one-block ring is 4 x 32 KB, which leaves 64 KB for the two consumers' store
    buffers. *)
(** Two-block plans: [3] stages of [32] KB at [OC = 128]; [4] stages at [OC = 64] ([24] KB) and [OC = 32] ([20] KB). *)
Definition wc_stages s :=
  if wc_im2colb s then (if Nat.eqb (tg_out_channels s) 128 then 4 else 5) else
  if Nat.eqb (wc_blocks s) 2 then (if Nat.eqb (tg_out_channels s) 128 then 3 else 4) else if wc_storesb s then 4 else 6.
(** Post-issue checkpoints of the two im2col consumers. The last chunk already
    issued by the trailing group can still be live after wait_group 1. *)
Definition wc_pingpong_lag chunks stages := Nat.min (chunks/2) (stages-1).
Lemma wc_pingpong_checkpoints : forall chunks stages,1<chunks -> 1<stages ->
  let last:=chunks-1 in let lag:=wc_pingpong_lag chunks stages in
  last-lag<last /\ last<chunks /\ last-(last-lag)+1<=stages.
Proof.
  intros chunks stages C R;cbv zeta;unfold wc_pingpong_lag.
  assert (0<chunks/2<chunks) by (split;[apply Nat.div_str_pos|apply Nat.div_lt];lia).
  destruct (Nat.min_spec (chunks/2) (stages-1)) as [[Le ->]|[Le ->]];lia.
Qed.
Definition wc_store_buffer_bytes s : Z := if wc_storesb s then (2*64*4*Z.of_nat (tg_out_channels s))%Z else 0%Z.
(** The tap-reuse geometry. The block tile is [TW x TH] with [TW] in [{64, 128}] ([wc_tr_tw]: the fewer idle slots at
    the row end, [128] on a tie), so a consumer's half is 64 consecutive pixels of one output row. The region of a
    filter row has [TH] rows of [RW] pixels, [RW] the multiple of 8 at least [TW + KW - 1], plus 8 when [TH*RW] would
    not be a multiple of 16 (so the region is a whole number of 2048-byte check rounds); its row [y*RW + x] is pixel
    [(oh0 + y + kh - PH, ow0 + x - PW)] of the input. Half [h] reads rows [wc_tr_row0 h + kw + m] for [m < 64]. *)
Definition wc_tr_waste ow tw := ((ow+tw-1)/tw)*tw-ow.
Definition wc_tr_tw s := if Nat.ltb (wc_tr_waste (tg_out_w s) 64) (wc_tr_waste (tg_out_w s) 128) then 64 else 128.
Definition wc_tr_th s := 128/wc_tr_tw s.
Definition wc_tr_rw s :=
  let r8:=8*((wc_tr_tw s+wc_kw s-1+7)/8) in if Nat.eqb ((wc_tr_th s*r8) mod 16) 0 then r8 else r8+8.
Definition wc_tr_region_rows s := wc_tr_th s*wc_tr_rw s.
Definition wc_tr_row0 s half := ((64*half)/wc_tr_tw s)*wc_tr_rw s+(64*half) mod wc_tr_tw s.
(** Bytes: a region, an [A] stage (one region per channel chunk), a [B] tile and a [B] stage (one tile per channel
    chunk); [2] [A] stages and [8] [B] stages, the [B] ring after the [A] ring. *)
Definition wc_tr_region_bytes s : Z := (128*Z.of_nat (wc_tr_region_rows s))%Z.
Definition wc_tr_a_stage_bytes s : Z := (Z.of_nat (wc_cpt s)*wc_tr_region_bytes s)%Z.
Definition wc_tr_b_tile_bytes s : Z := (128*Z.of_nat (tg_out_channels s))%Z.
Definition wc_tr_b_stage_bytes s : Z := (Z.of_nat (wc_cpt s)*wc_tr_b_tile_bytes s)%Z.
Definition wc_tr_a_stages : nat := 2.
Definition wc_tr_b_stages : nat := 8.
Definition wc_tr_b_ring s : Z := (Z.of_nat wc_tr_a_stages*wc_tr_a_stage_bytes s)%Z.
Definition wc_ring_bytes s : Z :=
  if wc_tapreuseb s then (wc_tr_b_ring s+Z.of_nat wc_tr_b_stages*wc_tr_b_stage_bytes s)%Z
  else (Z.of_nat (wc_stages s)*wc_stage_bytes s)%Z.
Definition wc_tile_chunks s := wc_depth s/wc_chunk s.
Definition wc_tile_stages s := (wc_tile_chunks s+wc_chunks_per_stage s-1)/wc_chunks_per_stage s.
Definition wc_swizzle s := if Nat.eqb (wc_chunk s) 32 then WgSwizzle128 else WgSwizzle64.
(** The ring stage of step [st] of the [t/grid]-th block tile of its block, its sub-stage and its K slice. *)
Definition wc_stage s grid t st := ((t/grid)*wc_tile_stages s+st/wc_stage_steps s) mod wc_stages s.
Definition wc_sub s st := (st mod wc_stage_steps s)/wc_chunk_steps s.
Definition wc_slice s st := (st mod wc_stage_steps s) mod wc_chunk_steps s.
Definition wc_stage_base s (base:Z) stage : Z := (base+Z.of_nat stage*wc_stage_bytes s)%Z.

(** ** Descriptors and the plan
    Unit tile [ut = 2*t + half]. Rows of [4*CH] bytes, 8-row groups [8*4*CH] bytes apart (SBO). *)
Definition wc_a_descriptor s grid (base:Z) ut st : wg_descriptor :=
  {|wg_start:=((wc_stage_base s base (wc_stage s grid (ut/2) st)+Z.of_nat (wc_sub s st)*wc_sub_bytes s+
      64*wc_row_bytes s*Z.of_nat (ut mod wc_halves s)+32*Z.of_nat (wc_slice s st))/16)%Z;
    wg_leading:=1;wg_stride:=(8*wc_row_bytes s/16)%Z;wg_base_offset:=0;wg_swizzle_mode:=wc_swizzle s|}.
Definition wc_b_descriptor s grid (base:Z) ut st : wg_descriptor :=
  {|wg_start:=((wc_stage_base s base (wc_stage s grid (ut/2) st)+Z.of_nat (wc_sub s st)*wc_sub_bytes s+wc_a_bytes s+
      32*Z.of_nat (wc_slice s st))/16)%Z;
    wg_leading:=1;wg_stride:=(8*wc_row_bytes s/16)%Z;wg_base_offset:=0;wg_swizzle_mode:=wc_swizzle s|}.
(** The tap-reuse descriptors of unit tile [ut = 2*t + half] and step [st]: chunk [c = st/4] (tap [c / CPT] =
    [kh*KW + kw], channel chunk [cc = c mod CPT]) and K slice [st mod 4]. The [A] stage of filter row [kh] of the
    block's [t/grid]-th tile is the block's [A] stage [(t/grid)*KH + kh], in ring stage [mod 2]; the [B] stage of
    the tap is the block's [B] stage [(t/grid)*KH*KW + tap], in ring stage [mod 8]. *)
Definition wc_tr_chunk st := st/4.
Definition wc_tr_slice st := st mod 4.
Definition wc_tr_tap s st := wc_tr_chunk st/wc_cpt s.
Definition wc_tr_cc s st := wc_tr_chunk st mod wc_cpt s.
Definition wc_tr_kw s st := wc_tr_tap s st mod wc_kw s.
Definition wc_tr_kh s st := wc_tr_tap s st/wc_kw s.
Definition wc_tr_a_slot s grid ut st := ((ut/2/grid)*wc_kh s+wc_tr_kh s st) mod wc_tr_a_stages.
Definition wc_tr_b_slot s grid ut st := ((ut/2/grid)*wc_taps s+wc_tr_tap s st) mod wc_tr_b_stages.
(** The pattern boundary of the first row a half reads in its region ([P]), and the [A] and [B] start bytes. *)
Definition wc_tr_a_boundary s grid (base:Z) ut st : Z :=
  (base+Z.of_nat (wc_tr_a_slot s grid ut st)*wc_tr_a_stage_bytes s+Z.of_nat (wc_tr_cc s st)*wc_tr_region_bytes s+
   128*Z.of_nat (wc_tr_row0 s (ut mod 2)))%Z.
Definition wc_tr_a_address s grid (base:Z) ut st : Z :=
  (wc_tr_a_boundary s grid base ut st+128*Z.of_nat (wc_tr_kw s st)+32*Z.of_nat (wc_tr_slice st))%Z.
Definition wc_tr_b_boundary s grid (base:Z) ut st : Z :=
  (base+wc_tr_b_ring s+Z.of_nat (wc_tr_b_slot s grid ut st)*wc_tr_b_stage_bytes s+
   Z.of_nat (wc_tr_cc s st)*wc_tr_b_tile_bytes s)%Z.
Definition wc_tr_b_address s grid (base:Z) ut st : Z :=
  (wc_tr_b_boundary s grid base ut st+32*Z.of_nat (wc_tr_slice st))%Z.
Definition wc_tr_a_descriptor s grid (base:Z) ut st : wg_descriptor := wg_sw128_descriptor (wc_tr_a_address s grid base ut st).
Definition wc_tr_b_descriptor s grid (base:Z) ut st : wg_descriptor := wg_sw128_descriptor (wc_tr_b_address s grid base ut st).
Definition wc_plan s grid (base:Z) : wg_plan :=
  if wc_tapreuseb s then {|wg_plan_a:=wc_tr_a_descriptor s grid base;wg_plan_b:=wc_tr_b_descriptor s grid base|}
  else {|wg_plan_a:=wc_a_descriptor s grid base;wg_plan_b:=wc_b_descriptor s grid base|}.
Definition wc_base_validb s (base:Z) :=
  (0<=?base)%Z && (base mod 1024=?0)%Z && (base+wc_ring_bytes s<=?2^18)%Z.

(** The tap-reuse form needs [OC] in [{32, 64}]. *)
Lemma wc_tapreuse_oc : forall s,wc_tapreuseb s=true -> tg_out_channels s=64 \/ tg_out_channels s=32.
Proof.
  intros s T;unfold wc_tapreuseb in T;repeat rewrite andb_true_iff in T.
  destruct T as [[[[[_ _] Oc] _] _] _];apply orb_true_iff in Oc as [E|E];apply Nat.eqb_eq in E;auto.
Qed.
Lemma wc_tapreuse_oc128 : forall s,tg_out_channels s=128 -> wc_tapreuseb s=false.
Proof.
  intros s Oc;destruct (wc_tapreuseb s) eqn:T;[|reflexivity].
  destruct (wc_tapreuse_oc s T) as [E|E];lia.
Qed.

Lemma wc_ring_bytes_oc128 : forall s,tg_out_channels s=128 -> wc_im2colb s=false ->
  (wc_ring_bytes s=if Nat.eqb (wc_chunk s) 32 then 98304 else if wc_tma_store_adopted then 131072 else 196608)%Z.
Proof.
  intros s Oc I;pose proof (wc_tapreuse_oc128 s Oc) as T.
  unfold wc_ring_bytes,wc_stage_bytes,wc_sub_bytes,wc_chunks_per_stage,wc_stages,wc_storesb,wc_blocks,wc_a_rows;rewrite T,I.
  unfold wc_row_bytes,wc_chunk;rewrite Oc.
  destruct (Nat.eqb _ 0);vm_compute;reflexivity.
Qed.

(** The two-block rings of the one-ring [OC = 64] and [OC = 32] plans (32-word chunks): [4] stages of [24] and
    [20] KB. *)
Lemma wc_ring_bytes_oc64 : forall s,tg_out_channels s=64 -> wc_chunk s=32 -> wc_tapreuseb s=false -> wc_im2colb s=false ->
  wc_ring_bytes s=98304%Z.
Proof.
  intros s Oc Ch T I;unfold wc_ring_bytes,wc_stage_bytes,wc_sub_bytes,wc_chunks_per_stage,wc_stages,wc_blocks,wc_a_rows;
    rewrite T,I.
  unfold wc_row_bytes;rewrite Oc,Ch;reflexivity.
Qed.
Lemma wc_ring_bytes_oc32 : forall s,tg_out_channels s=32 -> wc_chunk s=32 -> wc_tapreuseb s=false -> wc_im2colb s=false ->
  wc_ring_bytes s=81920%Z.
Proof.
  intros s Oc Ch T I;unfold wc_ring_bytes,wc_stage_bytes,wc_sub_bytes,wc_chunks_per_stage,wc_stages,wc_blocks,wc_a_rows;
    rewrite T,I.
  unfold wc_row_bytes;rewrite Oc,Ch;reflexivity.
Qed.
(** The tap-reuse rings: [2] [A] stages of one region per channel chunk and [8] [B] stages of one [OC]-row tile per
    channel chunk. *)
Lemma wc_ring_bytes_tapreuse : forall s,wc_tapreuseb s=true ->
  wc_ring_bytes s=(Z.of_nat (wc_cpt s)*(256*Z.of_nat (wc_tr_region_rows s)+1024*Z.of_nat (tg_out_channels s)))%Z.
Proof.
  intros s T;unfold wc_ring_bytes;rewrite T.
  unfold wc_tr_b_ring,wc_tr_a_stage_bytes,wc_tr_region_bytes,wc_tr_b_stage_bytes,wc_tr_b_tile_bytes,wc_tr_a_stages,
    wc_tr_b_stages;lia.
Qed.

(** ** The tap-reuse descriptors are in the class of the shifted-descriptor premise
    Every [A] descriptor of the tap-reuse plan is [wg_sw128_descriptor] of a start [kw] rows and [slice] K slices
    past a pattern boundary, with [kw < KW <= 7]; every [B] descriptor is at a pattern boundary (shift [0]). For a
    1024-byte aligned base whose ring ends below [2^18] ([wc_base_validb]) they are in the class
    [wg_sw128_shiftedb h100_wgmma_sw128_shifts] of 64 and [OC] rows ([wc_tr_a_descriptor_shifted],
    [wc_tr_b_descriptor_shifted]). No premise is used here. *)
Lemma wc_tapreuse_facts : forall s,wc_tapreuseb s=true ->
  wc_chunk s=32 /\ (tg_out_channels s=64 \/ tg_out_channels s=32) /\ 2<=wc_kw s<=7 /\ 0<wc_cpt s.
Proof.
  intros s T;pose proof (wc_tapreuse_oc s T) as Oc.
  unfold wc_tapreuseb in T;repeat rewrite andb_true_iff in T.
  destruct T as [[[[[_ Ch] _] K2] K7] _];apply Nat.eqb_eq in Ch;apply Nat.leb_le in K2,K7.
  split;[exact Ch|split;[exact Oc|split;[lia|]]].
  unfold wc_cpt;rewrite Ch.
  assert (Ic:wc_ic s<>0) by (intros E;unfold wc_kw in K2;rewrite E in K2;cbn in K2;lia).
  assert (M:wc_ic s mod 32=0) by (unfold wc_chunk in Ch;destruct (Nat.eqb_spec (wc_ic s mod 32) 0);[assumption|discriminate]).
  pose proof (Nat.div_mod_eq (wc_ic s) 32);apply Nat.div_str_pos;lia.
Qed.

Lemma wc_tr_tw_cases : forall s,(wc_tr_tw s=64 /\ wc_tr_th s=2) \/ (wc_tr_tw s=128 /\ wc_tr_th s=1).
Proof. intros s;unfold wc_tr_th,wc_tr_tw;destruct (Nat.ltb _ _);[left|right];split;reflexivity. Qed.

Lemma wc_tr_rw_facts : forall s,wc_tr_rw s mod 8=0 /\ wc_tr_tw s+wc_kw s-1<=wc_tr_rw s.
Proof.
  intros s;unfold wc_tr_rw;set (x:=wc_tr_tw s+wc_kw s-1).
  assert (Up:x<=8*((x+7)/8)) by (pose proof (Nat.div_mod_eq (x+7) 8);pose proof (Nat.mod_upper_bound (x+7) 8);lia).
  destruct (Nat.eqb _ 0);split;try lia.
  - rewrite Nat.mul_comm;apply Nat.Div0.mod_mul.
  - replace (8*((x+7)/8)+8) with (((x+7)/8+1)*8) by lia;apply Nat.Div0.mod_mul.
Qed.

Lemma wc_tr_row0_cases : forall s half,half<2 ->
  wc_tr_row0 s half=if Nat.eqb (wc_tr_tw s) 64 then half*wc_tr_rw s else 64*half.
Proof.
  intros s half Half;unfold wc_tr_row0.
  destruct (wc_tr_tw_cases s) as [[Tw _]|[Tw _]];rewrite Tw;cbn [Nat.eqb];
    (destruct half as [|[|half]];[| |lia]);cbn;lia.
Qed.

(** The first row of a half is a multiple of 8, and the rows a half reads for a tap lie in the region. *)
Lemma wc_tr_row0_facts : forall s half kw,half<2 -> kw<wc_kw s ->
  wc_tr_row0 s half mod 8=0 /\ wc_tr_row0 s half+kw+64<=wc_tr_region_rows s.
Proof.
  intros s half kw Half Kw;destruct (wc_tr_rw_facts s) as [R8 Rw].
  rewrite (wc_tr_row0_cases s half Half);unfold wc_tr_region_rows.
  set (rw:=wc_tr_rw s) in *.
  assert (Rk:exists r,rw=8*r) by (exists (rw/8);pose proof (Nat.div_mod_eq rw 8);lia);destruct Rk as [r Rr].
  rewrite Rr in *;clear Rr R8.
  destruct (wc_tr_tw_cases s) as [[Tw Th]|[Tw Th]];rewrite Tw,Th in *;cbn [Nat.eqb];
    (destruct half as [|[|half]];[| |lia]);split;try lia.
  all:apply Nat.Lcm0.mod_divide;first [exists 0;lia|exists r;lia|exists 8;lia].
Qed.

Lemma wc_tr_in_shifts : forall kw,kw<7 -> In (Z.of_nat kw) h100_wgmma_sw128_shifts.
Proof. intros kw K;do 7 (destruct kw as [|kw];[cbn;tauto|]);lia. Qed.

Lemma wc_base_valid_facts : forall s base,wc_base_validb s base=true ->
  (0<=base /\ base mod 1024=0 /\ base+wc_ring_bytes s<=2^18)%Z.
Proof.
  intros s base V;unfold wc_base_validb in V;repeat rewrite andb_true_iff in V.
  destruct V as [[A B] C];apply Z.leb_le in A,C;apply Z.eqb_eq in B;auto.
Qed.

Lemma wc_tr_slot_facts : forall s grid ut st,wc_tapreuseb s=true ->
  wc_tr_a_slot s grid ut st<2 /\ wc_tr_b_slot s grid ut st<8 /\ wc_tr_cc s st<wc_cpt s /\ wc_tr_slice st<4 /\
  wc_tr_kw s st<wc_kw s /\ ut mod 2<2.
Proof.
  intros s grid ut st T;destruct (wc_tapreuse_facts s T) as [_ [_ [Kw Cpt]]].
  unfold wc_tr_a_slot,wc_tr_b_slot,wc_tr_a_stages,wc_tr_b_stages,wc_tr_cc,wc_tr_slice,wc_tr_kw.
  repeat split;apply Nat.mod_upper_bound;lia.
Qed.

Lemma wc_tr_region_rows8 : forall s,exists r,wc_tr_region_rows s=8*r.
Proof.
  intros s;destruct (wc_tr_rw_facts s) as [Rw8 _].
  unfold wc_tr_region_rows;exists (wc_tr_th s*(wc_tr_rw s/8));pose proof (Nat.div_mod_eq (wc_tr_rw s) 8);nia.
Qed.

(** The first row a half reads in its region is at a pattern boundary. *)
Lemma wc_tr_a_boundary_aligned : forall s grid base ut st,
  wc_tapreuseb s=true -> wc_base_validb s base=true -> (wc_tr_a_boundary s grid base ut st mod 1024=0)%Z.
Proof.
  intros s grid base ut st T V.
  destruct (wc_base_valid_facts s base V) as [B0 [BA _]].
  destruct (wc_tr_slot_facts s grid ut st T) as [_ [_ [_ [_ [KwLt HalfLt]]]]].
  set (half:=ut mod 2) in *.
  destruct (wc_tr_row0_facts s half (wc_tr_kw s st) HalfLt KwLt) as [R8 _].
  destruct (wc_tr_region_rows8 s) as [r Rr].
  assert (Row0:exists r0,wc_tr_row0 s half=8*r0)
    by (exists (wc_tr_row0 s half/8);pose proof (Nat.div_mod_eq (wc_tr_row0 s half) 8);lia).
  destruct Row0 as [r0 R0].
  assert (Bk:(base=1024*(base/1024))%Z) by (pose proof (Z.div_mod base 1024 ltac:(lia));lia).
  unfold wc_tr_a_boundary,wc_tr_a_stage_bytes,wc_tr_region_bytes;fold half;rewrite Rr,R0,Bk.
  replace (1024*(base/1024)+Z.of_nat (wc_tr_a_slot s grid ut st)*(Z.of_nat (wc_cpt s)*(128*Z.of_nat (8*r)))+
    Z.of_nat (wc_tr_cc s st)*(128*Z.of_nat (8*r))+128*Z.of_nat (8*r0))%Z with
    ((base/1024+Z.of_nat (wc_tr_a_slot s grid ut st)*Z.of_nat (wc_cpt s)*Z.of_nat r+Z.of_nat (wc_tr_cc s st)*Z.of_nat r+
      Z.of_nat r0)*1024)%Z by nia.
  apply Z.mod_mul;lia.
Qed.

Lemma wc_tr_a_descriptor_shifted : forall s grid base ut st,
  wc_tapreuseb s=true -> wc_base_validb s base=true ->
  wg_sw128_shiftedb h100_wgmma_sw128_shifts (wc_tr_a_descriptor s grid base ut st) 64=true.
Proof.
  intros s grid base ut st T V.
  destruct (wc_tapreuse_facts s T) as [Ch [Oc [Kw Cpt]]].
  destruct (wc_base_valid_facts s base V) as [B0 [BA Fit]].
  rewrite (wc_ring_bytes_tapreuse s T) in Fit.
  destruct (wc_tr_slot_facts s grid ut st T) as [SlotLt [_ [CcLt [SliceLt [KwLt HalfLt]]]]].
  set (kw:=wc_tr_kw s st) in *;set (half:=ut mod 2) in *.
  destruct (wc_tr_row0_facts s half kw HalfLt KwLt) as [R8 Rin].
  destruct (wc_tr_region_rows8 s) as [r Rr].
  assert (Row0:exists r0,wc_tr_row0 s half=8*r0)
    by (exists (wc_tr_row0 s half/8);pose proof (Nat.div_mod_eq (wc_tr_row0 s half) 8);lia).
  destruct Row0 as [r0 R0].
  assert (Bk:(base=1024*(base/1024))%Z) by (pose proof (Z.div_mod base 1024 ltac:(lia));lia).
  unfold wc_tr_a_descriptor,wc_tr_a_address;fold half kw.
  apply wg_sw128_descriptor_shifted.
  - unfold wc_tr_a_boundary,wc_tr_a_stage_bytes,wc_tr_region_bytes;nia.
  - unfold wc_tr_a_boundary,wc_tr_a_stage_bytes,wc_tr_region_bytes;fold half;rewrite Rr,R0.
    rewrite Bk.
    replace (1024*(base/1024)+Z.of_nat (wc_tr_a_slot s grid ut st)*(Z.of_nat (wc_cpt s)*(128*Z.of_nat (8*r)))+
      Z.of_nat (wc_tr_cc s st)*(128*Z.of_nat (8*r))+128*Z.of_nat (8*r0))%Z with
      ((base/1024+Z.of_nat (wc_tr_a_slot s grid ut st)*Z.of_nat (wc_cpt s)*Z.of_nat r+Z.of_nat (wc_tr_cc s st)*Z.of_nat r+
        Z.of_nat r0)*1024)%Z by nia.
    apply Z.mod_mul;lia.
  - lia.
  - lia.
  - apply wc_tr_in_shifts;lia.
  - lia.
  - reflexivity.
  - lia.
  - unfold wc_tr_a_boundary,wc_tr_a_stage_bytes,wc_tr_region_bytes;fold half.
    set (RB:=(128*Z.of_nat (wc_tr_region_rows s))%Z) in *.
    assert (In1:(128*Z.of_nat (wc_tr_row0 s half)+128*Z.of_nat kw+128*Z.of_nat 64<=RB)%Z) by (unfold RB;lia).
    assert (In2:(Z.of_nat (wc_tr_cc s st)*RB+RB<=Z.of_nat (wc_cpt s)*RB)%Z) by (unfold RB;nia).
    assert (In3:(Z.of_nat (wc_tr_a_slot s grid ut st)*(Z.of_nat (wc_cpt s)*RB)+Z.of_nat (wc_cpt s)*RB<=
      2*(Z.of_nat (wc_cpt s)*RB))%Z) by (unfold RB;nia).
    assert (In4:(2*(Z.of_nat (wc_cpt s)*RB)<=Z.of_nat (wc_cpt s)*(256*Z.of_nat (wc_tr_region_rows s)+
      1024*Z.of_nat (tg_out_channels s)))%Z) by (unfold RB;nia).
    lia.
Qed.

Lemma wc_tr_b_descriptor_shifted : forall s grid base ut st,
  wc_tapreuseb s=true -> wc_base_validb s base=true ->
  wg_sw128_shiftedb h100_wgmma_sw128_shifts (wc_tr_b_descriptor s grid base ut st) (tg_out_channels s)=true.
Proof.
  intros s grid base ut st T V.
  destruct (wc_tapreuse_facts s T) as [Ch [Oc [Kw Cpt]]].
  destruct (wc_base_valid_facts s base V) as [B0 [BA Fit]].
  rewrite (wc_ring_bytes_tapreuse s T) in Fit.
  destruct (wc_tr_slot_facts s grid ut st T) as [_ [SlotLt [CcLt [SliceLt _]]]].
  destruct (wc_tr_region_rows8 s) as [r Rr].
  assert (Bk:(base=1024*(base/1024))%Z) by (pose proof (Z.div_mod base 1024 ltac:(lia));lia).
  assert (O8:exists o,tg_out_channels s=8*o) by (destruct Oc as [E|E];[exists 8|exists 4];lia).
  destruct O8 as [o Oo].
  unfold wc_tr_b_descriptor,wc_tr_b_address.
  replace (wc_tr_b_boundary s grid base ut st+32*Z.of_nat (wc_tr_slice st))%Z with
    (wc_tr_b_boundary s grid base ut st+128*0+32*Z.of_nat (wc_tr_slice st))%Z by lia.
  apply wg_sw128_descriptor_shifted.
  - unfold wc_tr_b_boundary,wc_tr_b_ring,wc_tr_a_stage_bytes,wc_tr_region_bytes,wc_tr_b_stage_bytes,wc_tr_b_tile_bytes;nia.
  - unfold wc_tr_b_boundary,wc_tr_b_ring,wc_tr_a_stage_bytes,wc_tr_region_bytes,wc_tr_b_stage_bytes,wc_tr_b_tile_bytes,
      wc_tr_a_stages;rewrite Rr,Oo,Bk.
    replace (1024*(base/1024)+Z.of_nat 2*(Z.of_nat (wc_cpt s)*(128*Z.of_nat (8*r)))+
      Z.of_nat (wc_tr_b_slot s grid ut st)*(Z.of_nat (wc_cpt s)*(128*Z.of_nat (8*o)))+
      Z.of_nat (wc_tr_cc s st)*(128*Z.of_nat (8*o)))%Z with
      ((base/1024+2*Z.of_nat (wc_cpt s)*Z.of_nat r+Z.of_nat (wc_tr_b_slot s grid ut st)*Z.of_nat (wc_cpt s)*Z.of_nat o+
        Z.of_nat (wc_tr_cc s st)*Z.of_nat o)*1024)%Z by nia.
    apply Z.mod_mul;lia.
  - lia.
  - lia.
  - cbn;tauto.
  - destruct Oc as [E|E];rewrite E;lia.
  - destruct Oc as [E|E];rewrite E;reflexivity.
  - destruct Oc as [E|E];rewrite E;lia.
  - unfold wc_tr_b_boundary,wc_tr_b_ring,wc_tr_a_stage_bytes,wc_tr_region_bytes,wc_tr_b_stage_bytes,wc_tr_b_tile_bytes,
      wc_tr_a_stages.
    set (BT:=(128*Z.of_nat (tg_out_channels s))%Z) in *.
    assert (In2:(Z.of_nat (wc_tr_cc s st)*BT+BT<=Z.of_nat (wc_cpt s)*BT)%Z) by (unfold BT;nia).
    assert (In3:(Z.of_nat (wc_tr_b_slot s grid ut st)*(Z.of_nat (wc_cpt s)*BT)+Z.of_nat (wc_cpt s)*BT<=
      8*(Z.of_nat (wc_cpt s)*BT))%Z) by (unfold BT;nia).
    assert (In4:(Z.of_nat 2*(Z.of_nat (wc_cpt s)*(128*Z.of_nat (wc_tr_region_rows s)))+8*(Z.of_nat (wc_cpt s)*BT)<=
      Z.of_nat (wc_cpt s)*(256*Z.of_nat (wc_tr_region_rows s)+1024*Z.of_nat (tg_out_channels s)))%Z) by (unfold BT;nia).
    lia.
Qed.

From Kcert.Analyses.wgmma Require Export WgmmaConvPhaseLayout.
