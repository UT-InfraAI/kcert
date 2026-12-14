(** * Packed-slot guard-free native machine of the generalized TF32 convolution (#534).
    The guard-free machine of [Tf32ConvUnguarded] with packed tiles. The native instruction
    chains of [steps] chained [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] from [+0], the
    PTX fragment layout, the operand words, the bias epilogue, the persistent block assignment and
    the publication are those of [Tf32ConvContraction]; only the slots of a tile differ:

    - the outputs of the active batches are read as one sequence of [active_batches*OP]
      (batch, position) pairs, pair [q] being batch [q / OP] and position [q mod OP];
    - a tile is one block of [mblock] output channels ([t mod MB]) of the [slots] consecutive pairs
      of slot group [t / MB]: slot [n < slots] is pair [(t / MB)*slots + n], active when that pair
      is below [active_batches*OP]. A tile can therefore cover outputs of several rows and of
      two or more batches.

    There is no operand guard and no source fallback: every tile publishes the epilogue of its
    native chains. This machine models the packed row-run kernel the printer selects when the
    caller contract carries value premises that discharge the guard; theorems that relate it to
    the source take the premises as hypotheses. [native] is the instruction relation of one
    scalar output; the machine asserts nothing about it. Chunking, staging, barriers and output
    staging are printer details inside the external correspondence boundary. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** ** Packed tiles *)
Definition tgk_pairs s rows := tg_active_batches s rows*tg_out_plane s.
Definition tgk_groups s g rows := (tgk_pairs s rows+tg_slots g-1)/tg_slots g.
Definition tgk_tiles s g rows := tgk_groups s g rows*tg_mblocks s g.
Definition tgk_tile_mblock s g t := t mod tg_mblocks s g.
Definition tgk_tile_group s g t := t/tg_mblocks s g.
Definition tgk_tile_channel s g t m := tgk_tile_mblock s g t*tg_mblock g+m.
(** Slot [n] of tile [t]: its pair, whether it is active, and the pair's batch and position. *)
Definition tgk_slot_pair s g t n := tgk_tile_group s g t*tg_slots g+n.
Definition tgk_slot_activeb s g rows t n := Nat.ltb (tgk_slot_pair s g t n) (tgk_pairs s rows).
Definition tgk_slot_batch s g t n := tgk_slot_pair s g t n/tg_out_plane s.
Definition tgk_slot_position s g t n := tgk_slot_pair s g t n mod tg_out_plane s.

(** ** PTX fragment registers of one tile
    The A registers are [tg_a_register]; the B registers of the n-tile starting at slot [n0] read
    the input words of each active slot's own batch and position. Inactive slots read zero. *)
Definition tgk_b_register s g rows (x:nat->Z) tile n0 st l i :=
  let q:=l/4 in let t:=l mod 4 in
  if tgk_slot_activeb s g rows tile (n0+q) then
    tg_b_word s x (tgk_slot_batch s g tile (n0+q)) (tgk_slot_position s g tile (n0+q)) (8*st+t+4*i)
  else 0%Z.
Definition tgk_step_input s g rows w x tile m0 n0 st seed row col :=
  ptx_mma_input (tg_a_register s w m0 st) (tgk_b_register s g rows x tile n0 st) seed row col.
(** The chained instructions of one scalar output: row [row < 16] of the m-tile at [m0] and
    column [col < 8] of the n-tile at [n0]. *)
Inductive tgk_native_chain (native:mma_tf32_dot->Z->Prop) s g rows w x tile m0 n0 row col : list nat -> Z -> Z -> Prop :=
| TgkChainDone : forall seed,tgk_native_chain native s g rows w x tile m0 n0 row col [] seed seed
| TgkChainStep : forall st rest seed middle final,
    native (tgk_step_input s g rows w x tile m0 n0 st seed row col) middle ->
    tgk_native_chain native s g rows w x tile m0 n0 row col rest middle final ->
    tgk_native_chain native s g rows w x tile m0 n0 row col (st::rest) seed final.

(** ** Work items and the persistent launch
    A block publishes every active output of its tile, of its active channels and rows; [value m n]
    is the word of channel [m] of the block and slot [n]. *)
Definition tgk_tile_outputs s g rows t (value:nat->nat->Z) : list (nat*Z) :=
  flat_map (fun m=>flat_map (fun n=>
    let r:=tgk_slot_batch s g t n*tg_out_channels s+tgk_tile_channel s g t m in
    if tgk_slot_activeb s g rows t n && Nat.ltb (tgk_tile_channel s g t m) (tg_out_channels s) && Nat.ltb r rows
    then [(tg_output_index s r (tgk_slot_position s g t n),value m n)] else [])
    (seq 0 (tg_slots g))) (seq 0 (tg_mblock g)).
(** The values a block may publish for a tile: the epilogue of the native chain. *)
Definition tgk_tile_values native s g rows w x e t (value:nat->nat->Z) : Prop :=
  forall m n,m<tg_mblock g -> n<tg_slots g -> tgk_slot_activeb s g rows t n=true ->
    tgk_tile_channel s g t m<tg_out_channels s ->
    tgk_slot_batch s g t n*tg_out_channels s+tgk_tile_channel s g t m<rows ->
    let oc:=tgk_tile_channel s g t m in
    exists chain,tgk_native_chain native s g rows w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8)
      (seq 0 (tg_steps s)) 0%Z chain /\ value m n=tg_epilogue s e oc chain.

(** Physical action: block [bid] completes its next tile. *)
Inductive tgk_step native s g rows grid w x e : nat -> tg_state -> tg_state -> Prop :=
| TgkStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tgk_tiles s g rows ->
    tgk_tile_values native s g rows w x e t value ->
    tgk_step native s g rows grid w x e bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tgk_tile_outputs s g rows t value)++tg_log state|}.
Inductive tgk_run native s g rows grid w x e : list nat -> tg_state -> tg_state -> Prop :=
| TgkRunDone : forall state,tgk_run native s g rows grid w x e [] state state
| TgkRunStep : forall action actions state middle final,
    tgk_step native s g rows grid w x e action state middle ->
    tgk_run native s g rows grid w x e actions middle final ->
    tgk_run native s g rows grid w x e (action::actions) state final.
(** Number of tiles assigned to block [bid]. *)
Definition tgk_block_count s g rows grid bid :=
  if Nat.ltb bid (tgk_tiles s g rows) then (tgk_tiles s g rows-bid+grid-1)/grid else 0.
Definition tgk_finished s g rows grid state :=
  forall bid,bid<grid -> tg_progress state bid=tgk_block_count s g rows grid bid.
