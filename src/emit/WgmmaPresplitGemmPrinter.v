(** * Native pre-split TF32 [wgmma] GEMM printer for [sm_90a] (#798, part B3; part of #594 and #598).
    Prints the kernel of spec/machine/WgmmaPresplitContraction.v for the
    pre-split GEMM source (spec/machine/PresplitTf32Gemm.v): the operands are
    the two-plane workspaces of the pre-split stage, word [r*Kp + k] the hi
    word and [LO + r*Kp + k] the lo word of row [r] at term [k]. The plan,
    its descriptors, the TMA boxes and the staging lemma are
    analyses/wgmma/WgmmaPresplitPlan.v; the output relation is
    analyses/numerics/WgmmaPresplitNumerics.v ([wps_run_related]).

    The correspondence between this text and the machine is part of the
    external printer and backend boundary, as for the other [wgmma] printers.
    The bulk copies, the mbarriers and their phases, the named barriers,
    [setmaxnreg], [wgmma.fence], [wgmma.commit_group], [wgmma.wait_group],
    the fixed-point fold and the votes are printer details outside the proofs.

    The kernel, per block of 384 threads (persistent over the block tiles
    [bid, bid+grid, ...] of [128 x 160]):
    - [D = 32*max(1, ceil(kact/32))], [pad = D - kact], [D/32] chunks of 32
      terms. The fast path needs [kact mod 4 = 0] (every box start is then a
      multiple of 4 words, [wpl_box_k_aligned]); otherwise no box is issued
      and every tile takes the fallback;
    - warpgroup 0 is the producer. It drops to 24 registers; thread 0 issues,
      per chunk [c] of a tile, one rank-3 [SWIZZLE_128B] box of each workspace
      ([32] terms x [128] rows (A) or [160] columns (B) x the two planes) at the
      coordinates [(32*c - pad, row0, 0)] straight into operand stage [g mod 3]
      of the ring (A hi, A lo, B hi, B lo), completing on its full mbarrier,
      after the consumers released the stage on its empty mbarrier. No word is
      rounded: the out-of-bounds elements (the leading [pad] terms, the rows and
      columns beyond the matrix) are [+0];
    - warpgroups 1 and 2 are the consumers. They rise to 240 registers (the
      [64 x 160] accumulator and its promoted sum are 160). Consumer [j] owns
      the [64]-row half [j] of the block tile. The chunks of a tile run in
      promotion groups of 4 (48 instructions, [wsp_group]; the last group of
      a tile may be shorter), an inner loop per group whose only carried
      accumulator is the [wgmma] chain. Per chunk the consumer waits for the
      stage and issues the chunk's 12 chained [m64n160k8] instructions as one
      group: for each K slice [q], part 0 (A lo, B hi), part 1 (A hi, B lo),
      part 2 (A hi, B hi). [wgmma.wait_group 1] then frees the stage of the
      chunk before (every consumer thread arrives on its empty mbarrier).
      Only then, while the chunk's group runs, it reads its share of the
      chunk's staged words (its A half of both planes, and half of the B
      tiles; 16-byte loads) and folds whether each is a TF32 fixed point
      admitted by the machine guard (an OR of the words, and the unsigned
      maximum of the magnitudes and minimum of the magnitudes minus one),
      decides the guard of the chunk's words and and-s it into one carried
      flag per operand. The stage of a chunk is freed only after its words
      were read: in the next chunk, or after the tile's last group;
    - after each group, [wgmma.wait_group 0] and [fma(1.0, d, acc)] promote
      the accumulator;
    - at the end of a tile each consumer votes on its A flags and the B flags
      of both consumers, and either stores its registers or recomputes its
      [64 x 160] outputs by the declared pre-split chain over the workspace
      words (round the four words with [tf32-rna/v1], then the three FMAs).

    The order of the guard fold and the instructions of a chunk is a printer
    detail: the instructions' results are kept only when the vote at the end
    of the tile admits every word, as before. Checking after the issue takes
    the shared-memory reads of the fold off the path from a full stage to
    its instructions. The promotion groups and the stage of every chunk are
    the plan's, so the proofs are unchanged. Before, the promotion was a
    branch inside one chunk loop that carried both register sets; ptxas then
    waited for every chunk's group to complete ([WARPGROUP.DEPBAR.LE gsb0,
    0x0] on every iteration), so no group of a warpgroup overlapped the next
    chunk.

    The consumers count chunks and form shared-memory addresses and
    descriptor bases in [i32], so that no loop-carried or loop-invariant value
    takes a 64-bit register pair; with the one-bit guard flags this keeps the
    chunk loop free of spills at the 240-register budget.

    The shared memory is one dynamic arena: [// kcert.dynamic_smem_bytes]
    names its size, which includes 1024 bytes to align the ring to the
    swizzle atom at run time.

    Batched GEMMs (L1 #3, [gps_batch_rows > 0]): the rows of A and C are
    flattened over the batches and a batch has a multiple of 128 rows, so a
    block tile lies in one batch [b = row0 / RB]. The B box is rank 4,
    [32 x 160 x 1 x 2] over the map [Kp, N, batches, 2], at
    [(32*c - pad, col0, b, 0)]: the column edge of a batch reads +0, not the
    next batch (WgmmaPresplitPlan.v [wpl_bimage_b]). The fallback reads the B
    words of batch [b] ([b*SB + c*Kp + k], [gps_bchain]). An unbatched plan
    prints exactly what it printed before. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require ByteEncoding Memref AddressBinding FiniteMemory.
From Kcert.Spec.problem Require InputContract.
From Kcert.Analyses Require base.NativeArgumentAlignment.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction PresplitTf32Gemm.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmPresplitTemplate GemmPresplitRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan WgmmaPresplitPlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter ContractBoundsPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** The plan of a pre-split kernel
    What selection gives the printer: the source's constants ([gps_shape]),
    the grid, and the SSA names, extents and parameter positions of the two
    workspaces, C, the rows and the depth [kact]. *)
Record wp_print_plan := {
  wpp_shape:gps_shape;
  wpp_grid:nat;
  wpp_a:nat; wpp_b:nat; wpp_c:nat; wpp_rows:nat; wpp_count:nat;
  wpp_a_extent:Z; wpp_b_extent:Z; wpp_c_extent:Z;
  wpp_a_position:nat; wpp_b_position:nat; wpp_rows_position:nat; wpp_count_position:nat;
  wpp_c_position:nat
}.

(** The geometry (analyses/wgmma/WgmmaPresplitPlan.v): byte offsets in the
    aligned arena of the two operand stages, the full and empty mbarriers and
    the vote words (two sets of 8 warps x 2 flags). *)
Definition wp_bn : nat := 160.
Definition wp_ch : nat := 32.
Definition wp_b_off : nat := 32768.

Definition wp_line text := wg_line text.
Definition wp_name text := "%kwp_" ++ text.
Definition wp_c (n:nat) := wp_name ("c" ++ wg_n n).
(** The [i32] constant [n]: the consumers' chunk loop counts and addresses in [i32] (every shared-memory
    address and chunk number fits), so that no loop-invariant takes a 64-bit register pair. *)
Definition wp_w (n:nat) := wp_name ("w" ++ wg_n n).
Definition wp_op op result a b ty := wp_line (result ++ " = arith." ++ op ++ " " ++ a ++ ", " ++ b ++ " : " ++ ty).
Definition wp_idx op result a b := wp_op op result a b "index".
Definition wp_cmp pred result a b ty := wp_line (result ++ " = arith.cmpi " ++ pred ++ ", " ++ a ++ ", " ++ b ++ " : " ++ ty).
Definition wp_each (f:nat->string) n := tc_join (map f (seq 0 n)).
(** The accumulator of one [m64n160k8] chain: [wg_d_registers wp_bn] = 80 words per thread. *)
Definition wp_struct := "!llvm.struct<(" ++ normalized_join ", " (repeat "f32" (wg_d_registers wp_bn)) ++ ")>".
Definition wp_tm_type := ww_tm_type.

(** ** The tensor maps of a pre-split plan
    One rank-3 map per workspace: [Kp] terms (inner), the rows ([rows] for
    A, [N] for B) at the stride [Kp], and the two planes at the stride [LO];
    box [32 x 128 x 2] (A) or [32 x 160 x 2] (B) with the 128-byte swizzle,
    landing at stage 0 (A at word 0, B at word 8192). A batched plan's B map
    is rank 4: its third dimension is the [gps_batches] batches at the
    stride [SB], box [32 x 160 x 1 x 2]. *)
Definition wp_tma_maps (plan:wp_print_plan) : list wg_tma_map :=
  let gs:=wpp_shape plan in
  [{|wgm_operand:="A";wgm_view:=wpp_a_position plan;wgm_inner:=WgTmaConstant (gps_pitch gs);
     wgm_outer:=WgTmaArgument (wpp_rows_position plan);wgm_stride:=gps_pitch gs;
     wgm_box_inner:=wp_ch;wgm_box_outer:=128;wgm_stage_word:=0;
     wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=gps_a_lo gs;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|};
   {|wgm_operand:="B";wgm_view:=wpp_b_position plan;wgm_inner:=WgTmaConstant (gps_pitch gs);
     wgm_outer:=WgTmaConstant (gps_columns gs);wgm_stride:=gps_pitch gs;
     wgm_box_inner:=wp_ch;wgm_box_outer:=wp_bn;wgm_stage_word:=wp_b_off/4;
     wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=gps_b_lo gs;
     wgm_batches:=if Nat.eqb (gps_batch_rows gs) 0 then 0 else gps_batches gs;wgm_batch_stride:=gps_batch_stride gs;wgm_box_depth:=0|}].

(** ** Selection
    The pre-split kernel is printed for a stage whose recipe is the pre-split
    recipe ([gps_check_recipe], analyses/ordered_gemm/GemmPresplitRecipe.v)
    of a source matching the immutable original ([gps_origin_matchesb]) and
    carrying the split annotation (which the [["presplit"]] request of
    forms/tf32_wgmma/Extension.v adds), mapped with blocks of 384 threads,
    with:
    - [kact <= Kp <= wsp_depth_limit] and [Kp] a multiple of 16 (the 16-byte
      TMA strides);
    - planes that do not overlap: [(rows_upper - 1)*Kp <= LOA], [batches*N*Kp <= LOB];
    - a batched source (L1 #3) has batches of a multiple of 128 rows and
      [SB = N*Kp] ([wp_batch_gateb]);
    - every index the source computes below [2^62] ([wp_sizes_boundb]).
    The split template of the wide split kernel has another body
    (GemmPresplitTemplate.v [gps_body_length]), so its recipe never checks a
    pre-split source. *)
Definition wp_sizes_boundb (gs:gps_shape) (rows_upper count_upper:Z) :=
  let pitch:=tc_fast_z (gps_pitch gs) in let n:=tc_fast_z (gps_columns gs) in
  let alo:=tc_fast_z (gps_a_lo gs) in let blo:=tc_fast_z (gps_b_lo gs) in
  let rb:=tc_fast_z (gps_batch_rows gs) in let sb:=tc_fast_z (gps_batch_stride gs) in
  (pitch+n+alo+blo+rows_upper+rows_upper*pitch+rows_upper*n+n+count_upper+n*pitch+rows_upper*sb+rb+sb<?4611686018427387904)%Z.
Definition wp_batch_gateb (gs:gps_shape) :=
  match gps_batch_rows gs with
  | O=>true
  | S _=>Nat.eqb (gps_batch_rows gs mod 128) 0 && Nat.eqb (gps_batch_stride gs) (gps_columns gs*gps_pitch gs) end.
Definition wp_shape_gateb (gs:gps_shape) (rows_upper count_upper:Z) :=
  (count_upper-1<=?tc_fast_z (gps_pitch gs))%Z && Nat.leb (gps_pitch gs) wsp_depth_limit &&
  Nat.eqb (gps_pitch gs mod 16) 0 && (0<?rows_upper-1)%Z &&
  ((rows_upper-1)*tc_fast_z (gps_pitch gs)<=?tc_fast_z (gps_a_lo gs))%Z &&
  Nat.leb (gps_batches gs*(gps_columns gs*gps_pitch gs)) (gps_b_lo gs) && wp_batch_gateb gs &&
  wp_sizes_boundb gs rows_upper count_upper.
Definition wp_native_plan_of origin (bits:Z) (flags:list bool) sites function : option wp_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 && wg_split_requestedb function then match gps_check_recipe function with
    | Some recipe=>
      let positions:=gpr_positions recipe in let syntax:=gpr_syntax recipe in
      let parameters:=decoded_function_parameters (gpr_decoded recipe) in
      if gps_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let gs:=gps_machine_shape (gpr_dims recipe) (Z.to_nat (rows_upper-1)) in
        if Z.eqb block (Z.of_nat ww_print_threads) && (0<?grid)%Z && wp_shape_gateb gs rows_upper count_upper then
          Some {|wpp_shape:=gs;wpp_grid:=Z.to_nat grid;
            wpp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            wpp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            wpp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            wpp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            wpp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            wpp_a_extent:=a_extent;wpp_b_extent:=b_extent;wpp_c_extent:=c_extent;
            wpp_a_position:=gpos_a positions;wpp_b_position:=gpos_b positions;
            wpp_rows_position:=gpos_rows positions;wpp_count_position:=gpos_count positions;
            wpp_c_position:=gpos_c positions|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem wp_native_plan_requires_recipe : forall origin bits flags sites function plan,
  wp_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ wg_split_requestedb function=true /\
  gps_check_recipe function=Some recipe /\
  gps_origin_matchesb original recipe=true /\ nth (gpos_c (gpr_positions recipe)) flags false=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gpr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gpr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gpr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gpr_positions recipe)) (wf_rows (gpr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gpr_positions recipe)) (wf_count (gpr_syntax recipe)) sites=Some count_upper /\
  wpp_shape plan=gps_machine_shape (gpr_dims recipe) (Z.to_nat (rows_upper-1)) /\
  block=Z.of_nat ww_print_threads /\ (0<grid)%Z /\ wpp_grid plan=Z.to_nat grid /\
  wp_shape_gateb (wpp_shape plan) rows_upper count_upper=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold wp_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wg_split_requestedb function) eqn:Split;[|discriminate];cbn [andb] in Selected.
  destruct (gps_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gps_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[Block Grid] Shape].
  injection Selected as <-.
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

(** ** The paired epilogue and its alignment fact
    [wp_c_pairsb plan aligned] holds when the plan's column count [N] is even and the contract's
    alignment plan ([contract_native_alignment_plan], emit/ContractBoundsPrinter.v: every valid caller maps
    the parameter at a multiple of the schema's buffer alignment) gives C's parameter an alignment that is a
    multiple of 8. Only then does the kernel publish column pairs with 8-byte stores ([wp_epilogue_pairs]);
    otherwise it prints the 4-byte epilogue, exactly as before. *)
Definition wp_c_pairsb (plan:wp_print_plan) (aligned:list native_alignment_site) :=
  Nat.even (gps_columns (wpp_shape plan)) &&
  existsb (fun site:native_alignment_site=>Nat.eqb (fst (fst site)) (wpp_c_position plan) &&
    Z.eqb (Z.modulo (fst (snd site)) 8) 0) aligned.


Record wpi_print_plan := {
  wpip_shape:gt_shape;   (* the split GEMM shape of the source *)
  wpip_count:nat;        (* Kc: the capacity of the active terms *)
  wpip_grid:nat;
  wpip_a:nat; wpip_b:nat; wpip_c:nat; wpip_rows:nat; wpip_kact:nat;
  wpip_a_extent:Z; wpip_b_extent:Z; wpip_c_extent:Z;
  wpip_a_position:nat; wpip_b_position:nat; wpip_rows_position:nat; wpip_count_position:nat;
  wpip_c_position:nat;
  wpip_converters:nat;   (* the converter warpgroups: 1, or 2 under ["presplit-inkernel-2c"] (#990) *)
  wpip_early:bool        (* R0's early protocol on every layout, ["presplit-inkernel-2c-r0"] (#990); two converters only *)
}.
Definition wpi_print_threads : nat := 384.
(** The two-converter form (#990, ["presplit-inkernel-2c"]): blocks of 512 threads, the converter warpgroups 0
    and 3 and the consumer warpgroups 1 and 2 (whose code is unchanged). *)
Definition wpi_print_threads_2c : nat := 512.
Definition wpi_threads_of (converters:nat) : nat := if Nat.eqb converters 2 then wpi_print_threads_2c else wpi_print_threads.
Definition wpi_pitch (K:nat) : nat := 16*((K+15)/16).
(** The workspace shape the in-kernel words stand for: the pre-split shape of the same GEMM
    (spec/machine/PresplitTf32Gemm.v), [Kp = 16*ceil(Kc/16)], lo planes after the rows of A and after the
    [batches*N] rows of B, a batch of [N*Kp] words. *)
Definition wpi_batches (gc:gt_shape) : nat :=
  match gt_batch_rows (gt_operands gc) with O=>1 | S _=>(gt_rows_cap gc+gt_batch_rows (gt_operands gc)-1)/gt_batch_rows (gt_operands gc) end.
(** A slice-batched TN B (the split-K Linear weight W [N, K] of the Level 2 GEMM chains): batch [q] of the B
    rows is slice [q] of every row of one [N x Q] matrix, [B[q*SB + c*Q + k]], with [SB < Q] and every slice's
    chunked terms inside the row, [(batches-1)*SB + 32*ceil(Kc/32) <= Q], next to a split-K A ([gt_a_batched]),
    whose fast path has no pad terms ([kact mod 32 = 0], [wpi_geometry]). Its raw map is then the rank-2 TN map
    [Q x N] (the slice is the K coordinate [q*SB + 32c], as for the split-K A), which covers B once; the rank-3
    batched map would overlap its batches. Every box element the fast path loads is the same caller word as in
    the rank-3 map (the same address [q*SB + c*Q + k] with [0 <= k < 32*ceil(Kc/32)], the same zero fill past
    [N], none past the terms), so the staged images are unchanged. *)
Definition wpi_bsliceb (gc:gt_shape) (Kc:nat) : bool :=
  let o:=gt_operands gc in
  gt_b_transposed o && gt_a_batched o && negb (Nat.eqb (gt_batch_rows o) 0) &&
  Nat.ltb (gt_batch_stride o) (gt_b_pitch o) &&
  Nat.leb ((wpi_batches gc-1)*gt_batch_stride o+32*((Kc+31)/32)) (gt_b_pitch o).
Definition wpi_presplit_shape (gc:gt_shape) (K:nat) : gps_shape :=
  {|gps_rows_cap:=gt_rows_cap gc;gps_columns:=gt_columns gc;gps_pitch:=wpi_pitch K;
    gps_a_lo:=gt_rows_cap gc*wpi_pitch K;gps_b_lo:=wpi_batches gc*gt_columns gc*wpi_pitch K;
    gps_batch_rows:=gt_batch_rows (gt_operands gc);
    gps_batch_stride:=if Nat.eqb (gt_batch_rows (gt_operands gc)) 0 then 0 else gt_columns gc*wpi_pitch K|}.
(** The constants of the shared kernel parts: the plan of the pre-split kernel of the same shape (its
    workspace positions are the raw operands' here; only the fallback reads them, and it is replaced). *)
Definition wpi_wp_plan (plan:wpi_print_plan) : wp_print_plan :=
  {|wpp_shape:=wpi_presplit_shape (wpip_shape plan) (wpip_count plan);wpp_grid:=wpip_grid plan;
    wpp_a:=wpip_a plan;wpp_b:=wpip_b plan;wpp_c:=wpip_c plan;wpp_rows:=wpip_rows plan;wpp_count:=wpip_kact plan;
    wpp_a_extent:=wpip_a_extent plan;wpp_b_extent:=wpip_b_extent plan;wpp_c_extent:=wpip_c_extent plan;
    wpp_a_position:=wpip_a_position plan;wpp_b_position:=wpip_b_position plan;
    wpp_rows_position:=wpip_rows_position plan;wpp_count_position:=wpip_count_position plan;
    wpp_c_position:=wpip_c_position plan|}.


(** ** The tensor maps of an in-kernel plan
    Raw FP32 maps over the caller's A and B, with the 128-byte swizzle, landing in stage 0:
    - a row-major A: [P] terms (inner) by the active rows (outer, the rows argument) at the stride [P], box
      [32 x 128] into the A hi tile (word 0); a split-K A (L1 #6): the [P] words of a row by the [RB] rows of a
      slice, box [32 x 128] (the slice is the K coordinate [q*SA + ...]);
    - a transposed A: the active rows (inner) by [Kc] terms at the stride [P], box [32 x 32] into the A lo
      tile (word 4096);
    - a TN B: [Q] terms by [N] columns at the stride [Q], box [32 x 160] into the B hi tile (word 8192);
    - an NN B: [N] columns by [Kc] terms at the stride [N], box [32 x 32] into the B lo tile (word 13312);
    - a batched B has a third dimension, the batches at the stride [SB], box extent 1 (no planes:
      [wgm_plane_stride = 0], so the map is rank 3 [inner, outer, batches]), except a slice-batched TN B
      ([wpi_bsliceb]), whose map is the rank-2 TN map (the slice is the K coordinate [q*SB + ...]). *)
Definition wpi_tma_maps (plan:wpi_print_plan) : list wg_tma_map :=
  let gc:=wpip_shape plan in let o:=gt_operands gc in let Kc:=wpip_count plan in
  let batches:=if Nat.eqb (gt_batch_rows o) 0 || wpi_bsliceb gc Kc then 0%nat else wpi_batches gc in
  [if gt_a_transposed o then
     {|wgm_operand:="A";wgm_view:=wpip_a_position plan;wgm_inner:=WgTmaArgument (wpip_rows_position plan);
       wgm_outer:=WgTmaConstant Kc;wgm_stride:=gt_pitch gc;wgm_box_inner:=wp_ch;wgm_box_outer:=32;wgm_stage_word:=4096;
       wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|}
   else
     {|wgm_operand:="A";wgm_view:=wpip_a_position plan;wgm_inner:=WgTmaConstant (gt_pitch gc);
       wgm_outer:=if gt_a_batched o then WgTmaConstant (gt_batch_rows o) else WgTmaArgument (wpip_rows_position plan);
       wgm_stride:=gt_pitch gc;wgm_box_inner:=wp_ch;wgm_box_outer:=128;wgm_stage_word:=0;
       wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;wgm_batches:=0;wgm_batch_stride:=0;wgm_box_depth:=0|};
   if gt_b_transposed o then
     {|wgm_operand:="B";wgm_view:=wpip_b_position plan;wgm_inner:=WgTmaConstant (gt_b_pitch o);
       wgm_outer:=WgTmaConstant (gt_columns gc);wgm_stride:=gt_b_pitch o;wgm_box_inner:=wp_ch;wgm_box_outer:=wp_bn;
       wgm_stage_word:=wp_b_off/4;wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;wgm_batches:=batches;
       wgm_batch_stride:=gt_batch_stride o;wgm_box_depth:=0|}
   else
     {|wgm_operand:="B";wgm_view:=wpip_b_position plan;wgm_inner:=WgTmaConstant (gt_columns gc);
       wgm_outer:=WgTmaConstant Kc;wgm_stride:=gt_columns gc;wgm_box_inner:=wp_ch;wgm_box_outer:=32;
       wgm_stage_word:=13312;wgm_swizzle:=WgSwizzle128;wgm_plane_stride:=0;wgm_batches:=batches;
       wgm_batch_stride:=gt_batch_stride o;wgm_box_depth:=0|}].

(** ** Selection of the in-kernel form
    The kernel is printed for a stage whose recipe is the ordered GEMM recipe ([gm_check_recipe]) with the
    split body ([GtSplitTf32]) and no mask, of a source matching the immutable original
    ([gm_origin_matchesb]), carrying the TMA annotation [kcert.wgmma_tma] (which the [["presplit-inkernel"]]
    request of forms/tf32_wgmma/Extension.v adds; the wide kernels of the TMA family take only the
    single-TF32 body, [ww_recipe_of]), mapped with blocks of 384 threads (512 under [["presplit-inkernel-2c"]],
    and under [["presplit-inkernel-2c-r0"]], which carries the split annotation instead: [wpi_markedb]), with:
    - the layouts the boxes read: a row-major A (flattened over batches), a split-K A ([gf_ab], not
      transposed), or a transposed A without batches; a TN or NN B, batched or not;
    - 16-byte TMA strides: [P], the B pitch ([Q] or [N]), [SA] and [SB] multiples of 4 words; the terms of a
      row within its pitch; a batch of a multiple of 128 rows, and whole batches;
    - [16*ceil(Kc/16) <= wsp_depth_limit], the view extents the source reads ([gt_extents_validb]) and every
      index below [2^62] ([wpi_sizes_boundb]). *)
Definition wpi_recipe_formb (recipe:gm_recipe) :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtSplitTf32,GtMaskNone=>let f:=gm_form_of (gmr_syntax recipe) in
    negb (gf_at f && (gf_ab f || gf_batched f))
  | _,_=>false end.
Definition wpi_sizes_boundb (gc:gt_shape) (rows_upper count_upper:Z) :=
  let o:=gt_operands gc in
  let p:=tc_fast_z (gt_pitch gc) in let n:=tc_fast_z (gt_columns gc) in let q:=tc_fast_z (gt_b_pitch o) in
  let rb:=tc_fast_z (gt_batch_rows o) in let sb:=tc_fast_z (gt_batch_stride o) in let sa:=tc_fast_z (gt_a_batch_stride o) in
  (p+n+q+rb+sb+sa+rows_upper+count_upper+rows_upper*p+rows_upper*n+rows_upper*sb+rows_upper*sa+count_upper*p+
   count_upper*n+n*q+64*160*128<?4611686018427387904)%Z.
Definition wpi_shape_gateb (gc:gt_shape) (rows_upper count_upper:Z) :=
  let o:=gt_operands gc in let Kc:=Z.to_nat (count_upper-1) in
  (0<?rows_upper-1)%Z && (0<?count_upper-1)%Z && Nat.ltb 0 (gt_columns gc) &&
  Nat.leb (wpi_pitch Kc) wsp_depth_limit &&
  Nat.eqb (gt_pitch gc mod 4) 0 &&
  (if gt_a_transposed o then Nat.leb (Z.to_nat (rows_upper-1)) (gt_pitch gc) else Nat.leb Kc (gt_pitch gc)) &&
  (if gt_b_transposed o then Nat.eqb (gt_b_pitch o mod 4) 0 && Nat.leb Kc (gt_b_pitch o)
   else Nat.eqb (gt_columns gc mod 4) 0) &&
  (match gt_batch_rows o with
   | O=>negb (gt_a_batched o)
   | S _=>Nat.eqb (gt_batch_rows o mod 128) 0 && Nat.eqb (gt_batch_stride o mod 4) 0 &&
       Nat.eqb (Z.to_nat (rows_upper-1) mod gt_batch_rows o) 0 &&
       (if gt_a_batched o then Nat.eqb (gt_a_batch_stride o mod 4) 0 && Nat.leb Kc (gt_a_batch_stride o) else true) end) &&
  wpi_sizes_boundb gc rows_upper count_upper.
(** The marks of the in-kernel form: the TMA annotation ([["presplit-inkernel"]], [["presplit-inkernel-2c"]]),
    or, for blocks of 512 threads only, the split annotation [kcert.wgmma_split], which the
    [["presplit-inkernel-2c-r0"]] request adds in its place to select R0's early protocol on every layout
    ([wpip_early], #990). As for the pre-split and split requests, which already share that annotation, the source
    body and the block tell the forms apart; the annotation has no execution semantics. *)
Definition wpi_markedb (function:normalized_function) := wg_tma_requestedb function || wg_split_requestedb function.
Definition wpi_native_plan_of origin (bits:Z) (flags:list bool) sites function : option wpi_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 && wpi_markedb function then match gm_check_recipe function with
    | Some recipe=>
      let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false && wpi_recipe_formb recipe then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let gc:=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) in
        let converters:=if Z.eqb block (Z.of_nat wpi_print_threads_2c) then 2%nat else 1%nat in
        let early:=wg_split_requestedb function in
        if Z.eqb block (Z.of_nat (wpi_threads_of converters)) && (negb early || Nat.eqb converters 2) &&
          (0<?grid)%Z && wpi_shape_gateb gc rows_upper count_upper &&
          gt_extents_validb gc (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|wpip_shape:=gc;wpip_count:=Z.to_nat (count_upper-1);wpip_grid:=Z.to_nat grid;
            wpip_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            wpip_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            wpip_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            wpip_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            wpip_kact:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            wpip_a_extent:=a_extent;wpip_b_extent:=b_extent;wpip_c_extent:=c_extent;
            wpip_a_position:=gpos_a positions;wpip_b_position:=gpos_b positions;
            wpip_rows_position:=gpos_rows positions;wpip_count_position:=gpos_count positions;
            wpip_c_position:=gpos_c positions;wpip_converters:=converters;wpip_early:=early|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem wpi_native_plan_requires_recipe : forall origin bits flags sites function plan,
  wpi_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ wpi_markedb function=true /\
  gm_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  wpi_recipe_formb recipe=true /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  wpip_shape plan=wg_recipe_shape recipe (Z.to_nat (rows_upper-1)) /\
  wpip_count plan=Z.to_nat (count_upper-1) /\
  block=Z.of_nat (wpi_threads_of (wpip_converters plan)) /\ (0<grid)%Z /\ wpip_grid plan=Z.to_nat grid /\
  wpi_shape_gateb (wpip_shape plan) rows_upper count_upper=true /\
  gt_extents_validb (wpip_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold wpi_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (wpi_markedb function) eqn:Tma;[|discriminate];cbn [andb] in Selected.
  destruct (gm_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gm_origin_matchesb original recipe && _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Form];apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[Block _] Grid] Shape] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block;apply Z.ltb_lt in Grid.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;assumption.
Qed.

(** ** The tensor maps of the selected module *)
Definition wp_module_tma_maps (wgmma tma:bool) origin (bits:Z) (flags:list bool) sites (source:normalized_module) : list wg_tma_map :=
  if wgmma && tma then
  match module_items source with [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
    match wp_native_plan_of origin bits flags sites function with
    | Some plan=>wp_tma_maps plan
    | None=>match wpi_native_plan_of origin bits flags sites function with
      | Some plan=>wpi_tma_maps plan
      | None=>ww_module_tma_maps wgmma tma origin bits flags sites source end end
  | _=>ww_module_tma_maps wgmma tma origin bits flags sites source end
  | _=>ww_module_tma_maps wgmma tma origin bits flags sites source end
  else ww_module_tma_maps wgmma tma origin bits flags sites source.
