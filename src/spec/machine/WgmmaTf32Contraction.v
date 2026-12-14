(** * Native machine for a TF32 [wgmma] contraction on Hopper (#578, part of #560).
    The reference scalar IR is unchanged. This machine models a persistent
    TN GEMM [D[m][n] = sum_k A[m][k]*B[n][k]] (A is [M x K] row-major and B is
    [N x K] row-major, so both are K-major) computed by chained
    [wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32] instructions with
    both multiplicands in shared memory (the SS form):

    - the output is cut into tiles of [64] rows by [NT] columns, with [NT] in
      [{8, 16, ..., 256}]; block [bid] of [G] blocks runs tiles [bid, bid+G, ...]
      with one warpgroup of [128] threads;
    - every operand is rounded with [tf32_rna_word] (tf32-rna/v1) by integer
      operations, and operands beyond the matrix are staged as [+0];
    - a block-uniform guard requires every raw operand word of the tile to
      have magnitude bits below [tc_limit] (|value| < 2^56) and to round to a
      zero or normal TF32 word. Then the output is the result of [K/8]
      chained instructions from [+0]. Instruction [st] reads A and B from a
      shared-memory image through the matrix descriptors that the plan gives
      for step [st], with the address map of the PTX ISA below, and the
      thread registers of D follow the PTX accumulator fragment layout;
    - otherwise the output is the declared source chain: [K] FP32 FMAs from
      [+0] in source order [k].

    [native] is the instruction relation of one scalar output. The machine
    asserts nothing about it; theorems that need its behavior take the device
    premise [wgmma_tf32_numerical_conformance params native] as a hypothesis.

    Outside the model, as printer details inside the external correspondence
    boundary (as staging is for [Tf32MmaContraction]): how the image of each
    step is written (TMA [cp.async.bulk.tensor], [cp.async] or plain stores),
    the mbarriers and pipeline stages, the generic-to-async proxy fence
    [fence.proxy.async], [wgmma.fence], [wgmma.commit_group] and
    [wgmma.wait_group], and the output stores. The machine only requires
    that each instruction reads an image that holds the staged operands at
    the addresses of its descriptors ([wg_staged]).

    Addresses are bytes of the shared-memory window. The layout definitions
    transcribe the PTX ISA 9.5 sections 9.7.17.5.1.1.2 (register fragments of
    m64nNk8), 9.7.17.5.1.2 (shared memory matrix layout, canonical K-major
    layouts) and 9.7.17.5.1.2.2 (matrix descriptor format); see
    docs/validation/wgmma_tf32_model/README.md. TF32 [wgmma] has no transpose
    ("The transpose operation is only supported for the wgmma.mma_async
    variants with .f16/ .bf16 types"), so only K-major layouts occur. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
Import ListNotations.
Open Scope nat_scope.

(** ** Register fragments of m64nNk8
    Thread [t < 128] of the warpgroup is lane [t mod 32] of warp [t / 32];
    [g = (t mod 32) / 4] and [q = t mod 4]. Accumulator D (64 x N, N/2
    registers per thread): [d_i] holds [D[16*(t/32) + g + 8*((i/2) mod 2)]
    [8*(i/4) + 2*q + i mod 2]] (Figure 154). Multiplicand A from registers
    (64 x 8, four registers): [a_i] holds [A[16*(t/32) + g + 8*(i mod 2)]
    [q + 4*(i/2)]] (Figure 153). The machine below reads A from shared
    memory; the A fragment is the layout of the register (RS) form. *)
Definition wg_d_registers (tile_n:nat) := tile_n/2.
Definition wg_d_row t i := 16*(t/32)+(t mod 32)/4+8*((i/2) mod 2).
Definition wg_d_col t i := 8*(i/4)+2*(t mod 4)+i mod 2.
Definition wg_d_thread row col := 32*(row/16)+4*(row mod 8)+(col mod 8)/2.
Definition wg_d_register row col := 4*(col/8)+2*((row mod 16)/8)+col mod 2.
Definition wg_a_row t i := 16*(t/32)+(t mod 32)/4+8*(i mod 2).
Definition wg_a_col t i := t mod 4+4*(i/2).
Definition wg_a_thread row col := 32*(row/16)+4*(row mod 8)+col mod 4.
Definition wg_a_register row col := (row mod 16)/8+2*(col/4).

(** ** Matrix descriptors
    A descriptor is a 64-bit word: bits 13-0 the start address, 29-16 the
    leading dimension byte offset (LBO), 45-32 the stride dimension byte
    offset (SBO), each as [matrix-descriptor-encode(x) = (x & 0x3FFFF) >> 4];
    bits 51-49 the matrix base offset; bits 63-62 the swizzle mode (0 none,
    1 128-byte, 2 64-byte, 3 32-byte). [wg_descriptor] holds the decoded
    fields; byte quantities are [16] times a field. *)
Inductive wg_swizzle := WgSwizzleNone | WgSwizzle32 | WgSwizzle64 | WgSwizzle128.
Definition wg_swizzle_code mode : Z := match mode with
  | WgSwizzleNone=>0 | WgSwizzle128=>1 | WgSwizzle64=>2 | WgSwizzle32=>3 end.
Definition wg_swizzle_decode (code:Z) := match code with
  | 1%Z=>WgSwizzle128 | 2%Z=>WgSwizzle64 | 3%Z=>WgSwizzle32 | _=>WgSwizzleNone end.
(** [B] of the swizzle functor [Swizzle<B,4,3>] of the canonical layouts. *)
Definition wg_swizzle_bits mode : Z := match mode with
  | WgSwizzleNone=>0 | WgSwizzle32=>1 | WgSwizzle64=>2 | WgSwizzle128=>3 end.
(** Bytes of one row of a swizzle atom (16 for no swizzle: one core matrix row). *)
Definition wg_swizzle_width mode : Z := (16*2^wg_swizzle_bits mode)%Z.
(** Bytes of the repeating pattern: 8 rows of [wg_swizzle_width]. *)
Definition wg_swizzle_atom mode : Z := (8*wg_swizzle_width mode)%Z.

Record wg_descriptor := {
  wg_start:Z;      (* start address >> 4 *)
  wg_leading:Z;    (* LBO >> 4 *)
  wg_stride:Z;     (* SBO >> 4 *)
  wg_base_offset:Z;
  wg_swizzle_mode:wg_swizzle
}.
Definition wg_field_encode (bytes:Z) : Z := (Z.land bytes 262143/16)%Z.
Definition wg_descriptor_encode d : Z :=
  (wg_start d+2^16*wg_leading d+2^32*wg_stride d+2^49*wg_base_offset d+2^62*wg_swizzle_code (wg_swizzle_mode d))%Z.
Definition wg_descriptor_decode (word:Z) : wg_descriptor :=
  {|wg_start:=(word mod 2^14)%Z;wg_leading:=((word/2^16) mod 2^14)%Z;wg_stride:=((word/2^32) mod 2^14)%Z;
    wg_base_offset:=((word/2^49) mod 8)%Z;wg_swizzle_mode:=wg_swizzle_decode ((word/2^62) mod 4)%Z|}.
Definition wg_fields_rangeb d :=
  (0<=?wg_start d)%Z && (wg_start d<?2^14)%Z && (0<=?wg_leading d)%Z && (wg_leading d<?2^14)%Z &&
  (0<=?wg_stride d)%Z && (wg_stride d<?2^14)%Z && (0<=?wg_base_offset d)%Z && (wg_base_offset d<?8)%Z.

(** ** The swizzle XOR pattern
    [Swizzle<B,4,3>] on a byte address: bits [4, 4+B) are XORed with bits
    [7, 7+B). For B = 0 it is the identity. *)
Definition wg_xor_swizzle (bits:Z) (address:Z) : Z :=
  Z.lxor address (((address/128) mod 2^bits)*16)%Z.

(** ** Element addresses of the canonical K-major layouts
    Element [(r, k)] of an [R x 8] K-major TF32 operand, [r < R] its row (the
    [m] of A or the [n] of B) and [k < 8]. With [S = 16*start], [SBO] and
    [LBO] in bytes:
    - no swizzle, [((8,m),(T,2)):((1T,SBO),(1,LBO))] with [T = 4]:
      [S + (r/8)*SBO + (r mod 8)*16 + (k/4)*LBO + (k mod 4)*4];
    - 32/64/128-byte swizzle of width [W], [((8,m),(T,2)):((W/16*T,SBO),(1,T))]:
      [Swizzle<B,4,3>(S + (r/8)*SBO + (r mod 8)*W + 4*k)]. *)
Definition wg_linear_address d (r k:nat) : Z :=
  let S:=(16*wg_start d)%Z in let SBO:=(16*wg_stride d)%Z in let LBO:=(16*wg_leading d)%Z in
  match wg_swizzle_mode d with
  | WgSwizzleNone=>(S+Z.of_nat (r/8)*SBO+Z.of_nat (r mod 8)*16+Z.of_nat (k/4)*LBO+Z.of_nat (k mod 4)*4)%Z
  | mode=>(S+Z.of_nat (r/8)*SBO+Z.of_nat (r mod 8)*wg_swizzle_width mode+4*Z.of_nat k)%Z
  end.
Definition wg_k_address d (r k:nat) : Z :=
  wg_xor_swizzle (wg_swizzle_bits (wg_swizzle_mode d)) (wg_linear_address d r k).

(** ** Descriptor constraints of the model
    Conservative constraints under which the address map is proved
    injective and in bounds (analyses/wgmma/WgmmaLayout.v):
    - fields in range, base offset [0], [R] a positive multiple of 8;
    - no swizzle: the [2*(R/8)] core matrices of [128] bytes are pairwise
      disjoint;
    - swizzled: the start is 32-byte aligned (a K-slice of 32 bytes in a row
      of [W] bytes), the row line of the start is aligned to the repeating
      pattern [8*W], and, when there are several 8-row groups, SBO is a
      positive multiple of [8*W] (one group leaves SBO unused). Each 8-row
      group is then one swizzle atom that starts at a pattern boundary, the
      case in which PTX sets base offset [0];
    - the footprint [wg_footprint_low, wg_footprint_high) ends below [2^18]. *)
Definition wg_core_offset d (g j:nat) : Z := (Z.of_nat g*(16*wg_stride d)+Z.of_nat j*(16*wg_leading d))%Z.
Definition wg_cores_disjointb d (groups:nat) :=
  forallb (fun g1=>forallb (fun g2=>forallb (fun j1=>forallb (fun j2=>
    (Nat.eqb g1 g2 && Nat.eqb j1 j2) || (128<=?Z.abs (wg_core_offset d g1 j1-wg_core_offset d g2 j2))%Z)
    (seq 0 2)) (seq 0 2)) (seq 0 groups)) (seq 0 groups).
Definition wg_footprint_low d : Z :=
  (16*wg_start d-(16*wg_start d) mod wg_swizzle_width (wg_swizzle_mode d))%Z.
Definition wg_footprint_high d (rows:nat) : Z :=
  let groups:=(Z.of_nat (rows/8)-1)%Z in
  match wg_swizzle_mode d with
  | WgSwizzleNone=>(16*wg_start d+groups*(16*wg_stride d)+16*wg_leading d+128)%Z
  | mode=>(wg_footprint_low d+groups*(16*wg_stride d)+wg_swizzle_atom mode)%Z
  end.
Definition wg_descriptor_validb d (rows:nat) :=
  wg_fields_rangeb d && (wg_base_offset d=?0)%Z && Nat.ltb 0 rows && Nat.eqb (rows mod 8) 0 &&
  match wg_swizzle_mode d with
  | WgSwizzleNone=>wg_cores_disjointb d (rows/8)
  | mode=>((16*wg_start d) mod 32=?0)%Z && (wg_footprint_low d mod wg_swizzle_atom mode=?0)%Z &&
      (Nat.leb (rows/8) 1 || ((16*wg_stride d) mod wg_swizzle_atom mode=?0)%Z && (wg_swizzle_atom mode<=?16*wg_stride d)%Z)
  end && (wg_footprint_high d rows<=?2^18)%Z.

(** ** Shapes, tiles and operands *)
Record wg_shape := {
  wg_rows:nat;    (* M *)
  wg_cols:nat;    (* N *)
  wg_depth:nat;   (* K *)
  wg_tile_n:nat   (* N of one instruction *)
}.
Definition wg_steps s := wg_depth s/8.
Definition wg_tile_n_validb n := Nat.eqb (n mod 8) 0 && Nat.ltb 0 n && Nat.leb n 256.
(** Accepted shapes: at most 16384 terms (2048 instructions, #583). With
    operands below [2^56] the norm of an output is then at most [2^424]
    units, which leaves the headroom that analyses/wgmma/WgmmaTf32Output.v
    proves for the chained envelope and the FP32 source chain. The limit
    is written [2048*8]: a [nat] literal above 5000 is abstracted. *)
Definition wg_depth_limit : nat := 2048*8.
Definition wg_shape_validb s :=
  wg_tile_n_validb (wg_tile_n s) && Nat.eqb (wg_depth s mod 8) 0 && Nat.ltb 0 (wg_depth s) &&
  Nat.leb (wg_depth s) wg_depth_limit && Nat.ltb 0 (wg_rows s) && Nat.ltb 0 (wg_cols s).
Definition wg_row_tiles s := (wg_rows s+63)/64.
Definition wg_col_tiles s := (wg_cols s+wg_tile_n s-1)/wg_tile_n s.
Definition wg_tiles s := wg_row_tiles s*wg_col_tiles s.
Definition wg_tile_row s tile := 64*(tile/wg_col_tiles s).
Definition wg_tile_col s tile := wg_tile_n s*(tile mod wg_col_tiles s).
(** Caller words: [a] at [m*K + k] and [b] at [n*K + k]. *)
Definition wg_index s row k := row*wg_depth s+k.
(** Staged words of tile row [m < 64] (or tile column [n < NT]) and term [k]. *)
Definition wg_a_word s (a:nat->Z) tile m k : Z :=
  if Nat.ltb (wg_tile_row s tile+m) (wg_rows s) then tf32_rna_word (a (wg_index s (wg_tile_row s tile+m) k)) else 0%Z.
Definition wg_b_word s (b:nat->Z) tile n k : Z :=
  if Nat.ltb (wg_tile_col s tile+n) (wg_cols s) then tf32_rna_word (b (wg_index s (wg_tile_col s tile+n) k)) else 0%Z.

(** ** Plans and staged images
    A plan gives the A and B descriptors of each tile and step. The image of
    step [st] maps byte addresses to words; staging (a printer detail) must
    leave the staged operands of the step at the descriptor addresses. *)
Record wg_plan := {
  wg_plan_a:nat->nat->wg_descriptor;
  wg_plan_b:nat->nat->wg_descriptor
}.
Definition wg_plan_validb s plan tile :=
  forallb (fun st=>wg_descriptor_validb (wg_plan_a plan tile st) 64 &&
    wg_descriptor_validb (wg_plan_b plan tile st) (wg_tile_n s)) (seq 0 (wg_steps s)).
Definition wg_staged s plan (a b:nat->Z) tile (image_a image_b:nat->Z->Z) : Prop :=
  forall st,st<wg_steps s ->
    (forall m k,m<64 -> k<8 -> image_a st (wg_k_address (wg_plan_a plan tile st) m k)=wg_a_word s a tile m (8*st+k)) /\
    (forall n k,n<wg_tile_n s -> k<8 -> image_b st (wg_k_address (wg_plan_b plan tile st) n k)=wg_b_word s b tile n (8*st+k)).

(** The instruction input of output [(m, n)] of the tile at step [st]. *)
Definition wg_step_input plan tile (image_a image_b:nat->Z->Z) st seed m n : mma_tf32_dot :=
  {|mma_tf32_left:=map (fun k=>image_a st (wg_k_address (wg_plan_a plan tile st) m k)) (seq 0 8);
    mma_tf32_right:=map (fun k=>image_b st (wg_k_address (wg_plan_b plan tile st) n k)) (seq 0 8);
    mma_tf32_accumulator:=seed|}.
Inductive wg_native_chain (native:mma_tf32_dot->Z->Prop) plan tile image_a image_b m n : list nat -> Z -> Z -> Prop :=
| WgChainDone : forall seed,wg_native_chain native plan tile image_a image_b m n [] seed seed
| WgChainStep : forall st rest seed middle final,
    native (wg_step_input plan tile image_a image_b st seed m n) middle ->
    wg_native_chain native plan tile image_a image_b m n rest middle final ->
    wg_native_chain native plan tile image_a image_b m n (st::rest) seed final.

(** ** Guard and declared source chain *)
Definition wg_operand_okb raw := tc_smallb raw && wgmma_tf32_not_subnormalb (tf32_rna_word raw).
Definition wg_guardb s (a b:nat->Z) tile :=
  forallb (fun m=>if Nat.ltb (wg_tile_row s tile+m) (wg_rows s) then
      forallb (fun k=>wg_operand_okb (a (wg_index s (wg_tile_row s tile+m) k))) (seq 0 (wg_depth s)) else true)
    (seq 0 64) &&
  forallb (fun n=>if Nat.ltb (wg_tile_col s tile+n) (wg_cols s) then
      forallb (fun k=>wg_operand_okb (b (wg_index s (wg_tile_col s tile+n) k))) (seq 0 (wg_depth s)) else true)
    (seq 0 (wg_tile_n s)).
Definition wg_source_step s (a b:nat->Z) row col acc k :=
  fp32_fma_word (tf32_rna_word (a (wg_index s row k))) (tf32_rna_word (b (wg_index s col k))) acc.
Definition wg_source_value s a b row col := fold_left (wg_source_step s a b row col) (seq 0 (wg_depth s)) 0%Z.

(** ** Publications
    Register [i] of thread [t] holds tile output [(wg_d_row t i, wg_d_col t i)];
    the warpgroup publishes it when it lies inside the matrix. *)
Definition wg_output_index s row col := row*wg_cols s+col.
Definition wg_tile_outputs s tile (value:nat->nat->Z) : list (nat*Z) :=
  flat_map (fun t=>flat_map (fun i=>
    let row:=wg_tile_row s tile+wg_d_row t i in let col:=wg_tile_col s tile+wg_d_col t i in
    if Nat.ltb row (wg_rows s) && Nat.ltb col (wg_cols s) then [(wg_output_index s row col,value t i)] else [])
    (seq 0 (wg_d_registers (wg_tile_n s)))) (seq 0 128).
(** The register values a warpgroup may publish for a tile. *)
Definition wg_tile_values native s plan a b tile image_a image_b (value:nat->nat->Z) : Prop :=
  forall t i,t<128 -> i<wg_d_registers (wg_tile_n s) ->
    wg_tile_row s tile+wg_d_row t i<wg_rows s -> wg_tile_col s tile+wg_d_col t i<wg_cols s ->
    if wg_guardb s a b tile then
      wg_native_chain native plan tile image_a image_b (wg_d_row t i) (wg_d_col t i) (seq 0 (wg_steps s)) 0%Z (value t i)
    else value t i=wg_source_value s a b (wg_tile_row s tile+wg_d_row t i) (wg_tile_col s tile+wg_d_col t i).

Record wg_state := {
  wg_progress:nat->nat;   (* tiles completed by block *)
  wg_log:list (nat*Z)     (* published outputs, latest first *)
}.
Definition wg_initial : wg_state := {|wg_progress:=fun _=>0;wg_log:=[]|}.
Definition wg_block_tile grid bid count := bid+count*grid.
Definition wg_set_progress (progress:nat->nat) bid value := fun bid'=>if Nat.eqb bid' bid then value else progress bid'.
(** Physical action: the warpgroup of block [bid] completes its next tile,
    each of its instructions reading a staged image. *)
Inductive wg_step native s plan grid a b : nat -> wg_state -> wg_state -> Prop :=
| WgStep : forall bid state image_a image_b value,
    bid<grid ->
    let tile:=wg_block_tile grid bid (wg_progress state bid) in
    tile<wg_tiles s ->
    wg_staged s plan a b tile image_a image_b ->
    wg_tile_values native s plan a b tile image_a image_b value ->
    wg_step native s plan grid a b bid state
      {|wg_progress:=wg_set_progress (wg_progress state) bid (S (wg_progress state bid));
        wg_log:=rev (wg_tile_outputs s tile value)++wg_log state|}.
Inductive wg_run native s plan grid a b : list nat -> wg_state -> wg_state -> Prop :=
| WgRunDone : forall state,wg_run native s plan grid a b [] state state
| WgRunStep : forall action actions state middle final,
    wg_step native s plan grid a b action state middle ->
    wg_run native s plan grid a b actions middle final ->
    wg_run native s plan grid a b (action::actions) state final.
Definition wg_block_count s grid bid :=
  if Nat.ltb bid (wg_tiles s) then (wg_tiles s-bid+grid-1)/grid else 0.
Definition wg_finished s grid state :=
  forall bid,bid<grid -> wg_progress state bid=wg_block_count s grid bid.
