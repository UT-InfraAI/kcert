(** * Native machine for the TF32 tensor-core Conv1d contraction (#366).
    The reference scalar IR is unchanged. This optional native machine models
    the persistent kernel printed by emit/Tf32MmaPrinter.v:

    - output row [r = b*OC + oc] and position [j] of a batch [b] form tiles
      of [16] channels by [NT] positions; block [bid] of [G] blocks runs tiles
      [bid, bid+G, ...] and its warp [wp] owns channels [16*wp .. 16*wp+15];
    - every operand is rounded with [tf32_rna_word] (tf32-rna/v1) by integer
      operations; the tile window of the input is staged, with zero words
      beyond the input row;
    - a block-uniform guard requires every raw weight and staged input word to
      have magnitude bits below [tc_limit] (that is, |value| < 2^56); then the
      output is the result of [steps] chained
      [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] instructions from
      [+0], whose lane registers follow the PTX fragment layout below;
    - otherwise the output is the declared source chain: [terms] FP32 FMAs
      from [+0] in source [(ic, k)] order.

    [native] is the instruction relation of one scalar output. The machine
    asserts nothing about it; theorems that need its behavior take the device
    premise [a100_mma_tf32_numerical_conformance native] as a hypothesis.
    Shared-memory staging, barriers, the warp vote and output staging are
    printer details inside the external correspondence boundary. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
Import ListNotations.
Open Scope nat_scope.

Record tc_shape := {
  tc_out_channels:nat;
  tc_in_channels:nat;
  tc_kernel:nat;
  tc_length:nat;
  tc_tile:nat
}.
Definition tc_terms s := tc_in_channels s*tc_kernel s.
Definition tc_out_length s := tc_length s-tc_kernel s+1.
Definition tc_warps s := tc_out_channels s/16.
Definition tc_channel_blocks s := tc_in_channels s/8.
Definition tc_steps s := tc_channel_blocks s*tc_kernel s.
Definition tc_tiles_per_row s := (tc_out_length s+tc_tile s-1)/tc_tile s.
(** Accepted shapes. At most 4096 terms (512 instructions). The tile is 64 positions; the kernel stages
    the window [NT+KW-1] rounded up to four positions, at most [NT+4], so [KW <= 5]. *)
Definition tc_shape_validb s :=
  Nat.eqb (tc_out_channels s mod 16) 0 && Nat.ltb 0 (tc_out_channels s) && Nat.leb (tc_out_channels s) 512 &&
  Nat.eqb (tc_in_channels s mod 8) 0 && Nat.ltb 0 (tc_in_channels s) &&
  Nat.ltb 0 (tc_kernel s) && Nat.leb (tc_kernel s) 5 && Nat.leb (tc_kernel s) (tc_length s) &&
  Nat.eqb (tc_tile s) 64 && Nat.leb (tc_in_channels s*tc_kernel s) 4096.

(** K order of instruction step [st] and column [c < 8]: tap outer, channel inner. *)
Definition tc_step_channel s st c := (st mod tc_channel_blocks s)*8+c.
Definition tc_step_tap s st := st/tc_channel_blocks s.
Definition tc_term s ic k := ic*tc_kernel s+k.

(** Caller words: [x] at input element indices and [w] at weight element indices. *)
Definition tc_weight_index s oc ic k := oc*tc_terms s+tc_term s ic k.
Definition tc_input_index s b ic position := (b*tc_in_channels s+ic)*tc_length s+position.
Definition tc_staged s (x:nat->Z) b n0 ic p : Z :=
  if Nat.ltb (n0+p) (tc_length s) then tf32_rna_word (x (tc_input_index s b ic (n0+p))) else 0%Z.

(** ** PTX fragment layout of m16n8k8 with row-major A and column-major B
    Lane [l = 4*g + t]. A (16x8): a0=A[g][t], a1=A[g+8][t], a2=A[g][t+4],
    a3=A[g+8][t+4]. B (8x8, k by n): b0=B[t][g], b1=B[t+4][g]. C and D (16x8):
    c0=D[g][2t], c1=D[g][2t+1], c2=D[g+8][2t], c3=D[g+8][2t+1]. *)
Definition ptx_a_lane row col := (row mod 8)*4+col mod 4.
Definition ptx_a_register row col := row/8+2*(col/4).
Definition ptx_b_lane k n := n*4+k mod 4.
Definition ptx_b_register k := k/4.
Definition ptx_d_lane row col := (row mod 8)*4+col/2.
Definition ptx_d_register row col := 2*(row/8)+col mod 2.
Definition ptx_mma_input (a:nat->nat->Z) (b:nat->nat->Z) (seed:Z) row col : mma_tf32_dot :=
  {|mma_tf32_left:=map (fun c=>a (ptx_a_lane row c) (ptx_a_register row c)) (seq 0 8);
    mma_tf32_right:=map (fun k=>b (ptx_b_lane k col) (ptx_b_register k)) (seq 0 8);
    mma_tf32_accumulator:=seed|}.

(** Registers the kernel loads. Warp [wp], step [st], lane [l], register [i]. *)
Definition tc_a_register s (w:nat->Z) wp st l i :=
  let g:=l/4 in let t:=l mod 4 in
  let oc:=16*wp+g+8*(i mod 2) in let c:=t+4*(i/2) in
  tf32_rna_word (w (tc_weight_index s oc (tc_step_channel s st c) (tc_step_tap s st))).
Definition tc_b_register s (x:nat->Z) b n0 st q l i :=
  let g:=l/4 in let t:=l mod 4 in
  tc_staged s x b n0 (tc_step_channel s st (t+4*i)) (q*8+g+tc_step_tap s st).
Definition tc_step_input s w x b n0 wp st q seed row col :=
  ptx_mma_input (tc_a_register s w wp st) (tc_b_register s x b n0 st q) seed row col.

(** The chained instructions of one scalar output: tile row [row < 16] of warp
    [wp], column [col < 8] of the eight-position group [q]. *)
Inductive tc_native_chain (native:mma_tf32_dot->Z->Prop) s w x b n0 wp q row col : list nat -> Z -> Z -> Prop :=
| TcChainDone : forall seed,tc_native_chain native s w x b n0 wp q row col [] seed seed
| TcChainStep : forall st rest seed middle final,
    native (tc_step_input s w x b n0 wp st q seed row col) middle ->
    tc_native_chain native s w x b n0 wp q row col rest middle final ->
    tc_native_chain native s w x b n0 wp q row col (st::rest) seed final.

(** ** Guard and declared source chain
    The guard reads exactly the input window of a tile, [NT+KW-1] positions per
    channel (#396; it read [NT+4] positions before). *)
Definition tc_window s := tc_tile s+tc_kernel s-1.
Definition tc_limit : Z := 1535115264%Z.
Definition tc_smallb raw := (Z.land raw tf32_magnitude_mask <? tc_limit)%Z.
(** The operand check of the guarded [mma.sync] tile (#1116): small, and zero or normal. Since #1026 the
    [mma.sync] premise covers zero-or-normal operands only ([mma_tf32_operandb]); checking the class in the guard
    sends a tile with a subnormal word to the exact fallback, as the [wgmma] guard does ([wg_operand_okb]). *)
Definition tc_okb raw := tc_smallb raw && mma_tf32_not_subnormalb raw.
Definition tc_guardb s (w:nat->Z) (x:nat->Z) b n0 :=
  forallb (fun index=>tc_okb (w index)) (seq 0 (tc_out_channels s*tc_terms s)) &&
  forallb (fun ic=>forallb (fun p=>if Nat.ltb (n0+p) (tc_length s) then tc_okb (x (tc_input_index s b ic (n0+p))) else true)
    (seq 0 (tc_window s))) (seq 0 (tc_in_channels s)).
Definition fp32_fma_word a b c := match floating_compute_fma Binary32 NearestEven a b c with Some r=>r | None=>0%Z end.
Definition tc_source_step s (w:nat->Z) (x:nat->Z) b oc j acc t :=
  fp32_fma_word (tf32_rna_word (w (oc*tc_terms s+t)))
    (tf32_rna_word (x (tc_input_index s b (t/tc_kernel s) (j+t mod tc_kernel s)))) acc.
Definition tc_source_value s w x b oc j := fold_left (tc_source_step s w x b oc j) (seq 0 (tc_terms s)) 0%Z.

(** ** Work items and the persistent launch
    Tile [tile < tiles] is batch [tile / TPR] and positions from
    [(tile mod TPR) * NT]; [tiles] covers every batch with an active row. *)
Definition tc_active_batches s rows := (rows+tc_out_channels s-1)/tc_out_channels s.
Definition tc_tiles s rows := tc_active_batches s rows*tc_tiles_per_row s.
Definition tc_tile_batch s tile := tile/tc_tiles_per_row s.
Definition tc_tile_start s tile := (tile mod tc_tiles_per_row s)*tc_tile s.
(** One published output: element index of [r*LOUT + j] and its word. *)
Definition tc_output_index s r j := r*tc_out_length s+j.
(** A warp publishes every active output of its 16 rows of the tile. [value]
    gives the word of tile row [row] and tile position [p]. *)
Definition tc_warp_outputs s rows tile wp (value:nat->nat->Z) : list (nat*Z) :=
  let b:=tc_tile_batch s tile in let n0:=tc_tile_start s tile in
  flat_map (fun row=>flat_map (fun p=>
    let r:=b*tc_out_channels s+16*wp+row in let j:=n0+p in
    if Nat.ltb r rows && Nat.ltb j (tc_out_length s) then [(tc_output_index s r j,value row p)] else [])
    (seq 0 (tc_tile s))) (seq 0 16).
(** The values a warp may publish for a tile. *)
Definition tc_warp_values native s rows w x tile wp (value:nat->nat->Z) : Prop :=
  let b:=tc_tile_batch s tile in let n0:=tc_tile_start s tile in
  forall row p,row<16 -> p<tc_tile s ->
    b*tc_out_channels s+16*wp+row<rows -> n0+p<tc_out_length s ->
    if tc_guardb s w x b n0 then
      tc_native_chain native s w x b n0 wp (p/8) row (p mod 8) (seq 0 (tc_steps s)) 0%Z (value row p)
    else value row p=tc_source_value s w x b (16*wp+row) (n0+p).

Record tc_state := {
  tc_progress:nat->nat->nat;  (* tiles completed by block and warp *)
  tc_log:list (nat*Z)          (* published outputs, latest first *)
}.
Definition tc_initial : tc_state := {|tc_progress:=fun _ _=>0;tc_log:=[]|}.
Definition tc_block_tile grid bid count := bid+count*grid.
Definition tc_set_progress (progress:nat->nat->nat) bid wp value :=
  fun bid' wp'=>if Nat.eqb bid' bid && Nat.eqb wp' wp then value else progress bid' wp'.
(** Physical action: warp [wp] of block [bid] completes its next tile. *)
Inductive tc_step native s rows grid w x : nat*nat -> tc_state -> tc_state -> Prop :=
| TcStep : forall bid wp state value,
    bid<grid -> wp<tc_warps s ->
    let tile:=tc_block_tile grid bid (tc_progress state bid wp) in
    tile<tc_tiles s rows ->
    tc_warp_values native s rows w x tile wp value ->
    tc_step native s rows grid w x (bid,wp) state
      {|tc_progress:=tc_set_progress (tc_progress state) bid wp (S (tc_progress state bid wp));
        tc_log:=rev (tc_warp_outputs s rows tile wp value)++tc_log state|}.
Inductive tc_run native s rows grid w x : list (nat*nat) -> tc_state -> tc_state -> Prop :=
| TcRunDone : forall state,tc_run native s rows grid w x [] state state
| TcRunStep : forall action actions state middle final,
    tc_step native s rows grid w x action state middle ->
    tc_run native s rows grid w x actions middle final ->
    tc_run native s rows grid w x (action::actions) state final.
(** Number of tiles assigned to block [bid]. *)
Definition tc_block_count s rows grid bid :=
  if Nat.ltb bid (tc_tiles s rows) then (tc_tiles s rows-bid+grid-1)/grid else 0.
Definition tc_finished s rows grid state :=
  forall bid wp,bid<grid -> wp<tc_warps s -> tc_progress state bid wp=tc_block_count s rows grid bid.
(** Final output words: the latest publication of an index, if any. *)
Fixpoint tc_log_word (log:list (nat*Z)) index : option Z := match log with
  | []=>None
  | (written,word)::older=>if Nat.eqb written index then Some word else tc_log_word older index end.
