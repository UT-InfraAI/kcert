(** * Guard-free native machine of the single-pass TF32 GEMM (tf32-input-precondition).
    The persistent launch of [Tf32MmaGemm]: the same tiles, group-M order, block assignment,
    staged words (raw words for [k < kact], +0 beyond, each instruction reading [tf32_rna_word]
    of its staged word), the same [ceil(kact/8)] chained
    [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] from [+0] and the same publication.
    There is no operand guard and no source fallback: every tile publishes its native chains (at the outputs a
    mask keeps; +0 at the others and at every output of a zero tile, as in [Tf32MmaGemm]).

    This machine models the guard-free kernel the printer selects when the caller contract's
    value premises cover both operands. It asserts nothing about callers outside those premises;
    the theorems that relate it to the source take the premises as hypotheses. [native] is the
    instruction relation of one scalar output; the machine asserts nothing about it. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
Import ListNotations.
Open Scope nat_scope.

(** K positions of one chain of the guard-free kernel: [2^16]. *)
Definition tm_free_kact_limit := 65536.

(** The values a block may publish for a tile: the native chain of every owned output the mask keeps, [+0] at
    every other one (#1334, [tm_keepb]). *)
Definition tm_tile_values_native native s t (A B:nat->Z) rows kact tile (value:nat->nat->Z) : Prop :=
  forall rho gam,rho<gt_bm t -> gam<gt_bn t -> sg_owned s t rows tile rho gam=true ->
    if tm_keepb s t tile rho gam then
      tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
        (seq 0 (tm_steps kact)) 0%Z (value rho gam)
    else value rho gam=0%Z.

(** Physical action: block [bid] completes the tile of its next slot (states as in SplitTf32Gemm.v). *)
Inductive tm_step_native native s t (A B:nat->Z) rows kact grid : nat -> sg_state -> sg_state -> Prop :=
| TmNativeStep : forall bid state value,
    bid<grid ->
    let slot:=tc_block_tile grid bid (sg_progress state bid) in
    let tile:=tm_order_tile s t rows slot in
    slot<sg_tiles s t rows ->
    tm_tile_values_native native s t A B rows kact tile value ->
    tm_step_native native s t A B rows kact grid bid state
      {|sg_progress:=sg_set_progress (sg_progress state) bid (S (sg_progress state bid));
        sg_log:=rev (sg_tile_outputs s t rows tile value)++sg_log state|}.
Inductive tm_run_native native s t (A B:nat->Z) rows kact grid : list nat -> sg_state -> sg_state -> Prop :=
| TmNativeRunDone : forall state,tm_run_native native s t A B rows kact grid [] state state
| TmNativeRunStep : forall action actions state middle final,
    tm_step_native native s t A B rows kact grid action state middle ->
    tm_run_native native s t A B rows kact grid actions middle final ->
    tm_run_native native s t A B rows kact grid (action::actions) state final.
