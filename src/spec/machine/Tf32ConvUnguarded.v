(** * Guard-free native machine of the generalized TF32 convolution (#462).
    The same persistent launch as [Tf32ConvContraction]: the same tiles, block
    assignment, native instruction chains of [steps] chained
    [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] from [+0], the same bias
    epilogue and publication. There is no operand guard and no source fallback:
    every tile publishes the epilogue of its native chains.

    This machine models the guard-free kernel the printer selects when the caller
    contract carries value premises that discharge the guard. It asserts nothing
    about callers outside those premises; the theorems that relate it to the source
    take the premises as hypotheses. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** The values a block may publish for a tile: the epilogue of the native chain. *)
Definition tg_tile_values_native native s g rows w x e t (value:nat->nat->Z) : Prop :=
  let b:=tg_tile_batch s g t in
  forall m n,m<tg_mblock g -> n<tg_slots g -> tg_slot_activeb s g t n=true ->
    tg_tile_channel s g t m<tg_out_channels s -> b*tg_out_channels s+tg_tile_channel s g t m<rows ->
    let oc:=tg_tile_channel s g t m in
    exists chain,tg_native_chain native s g w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tg_steps s)) 0%Z chain /\
      value m n=tg_epilogue s e oc chain.

(** Physical action: block [bid] completes its next tile. *)
Inductive tg_step_native native s g rows grid w x e : nat -> tg_state -> tg_state -> Prop :=
| TgNativeStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tg_tiles s g rows ->
    tg_tile_values_native native s g rows w x e t value ->
    tg_step_native native s g rows grid w x e bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tg_tile_outputs s g rows t value)++tg_log state|}.
Inductive tg_run_native native s g rows grid w x e : list nat -> tg_state -> tg_state -> Prop :=
| TgNativeRunDone : forall state,tg_run_native native s g rows grid w x e [] state state
| TgNativeRunStep : forall action actions state middle final,
    tg_step_native native s g rows grid w x e action state middle ->
    tg_run_native native s g rows grid w x e actions middle final ->
    tg_run_native native s g rows grid w x e (action::actions) state final.
