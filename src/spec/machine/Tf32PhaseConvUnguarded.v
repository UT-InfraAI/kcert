(** * Guard-free native machine of the phase-decomposed TF32 convolution (tf32-input-precondition).
    The persistent launch of [Tf32PhaseConvContraction]: the same phase tiles, block assignment,
    term lists, native instruction chains of [tq_slot_steps] chained
    [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] from [+0] and the same publication.
    There is no operand guard and no source fallback: every tile publishes its native chains.

    This machine models the guard-free kernel the printer selects when the caller contract's
    value premises cover the input and the weight. It asserts nothing about callers outside those
    premises; the theorems that relate it to the source take the premises as hypotheses. [native]
    is the instruction relation of one scalar output; the machine asserts nothing about it. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** The values a block may publish for a tile: the native chain of every active output. *)
Definition tq_tile_values_native native s g rows w x t (value:nat->nat->Z) : Prop :=
  let b:=tq_tile_batch s g t in
  forall m n,m<tg_mblock g -> n<tg_slots g -> tq_slot_activeb s g t n=true ->
    b*tq_out_channels s+tq_tile_channel s g t m<rows ->
    let oc:=tq_tile_channel s g t m in
    tq_native_chain native s g w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tq_slot_steps s g t n)) 0%Z
      (value m n).

(** Physical action: block [bid] completes its next tile. *)
Inductive tq_step_native native s g rows grid w x : nat -> tg_state -> tg_state -> Prop :=
| TqNativeStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tq_tiles s g rows ->
    tq_tile_values_native native s g rows w x t value ->
    tq_step_native native s g rows grid w x bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tq_tile_outputs s g rows t value)++tg_log state|}.
Inductive tq_run_native native s g rows grid w x : list nat -> tg_state -> tg_state -> Prop :=
| TqNativeRunDone : forall state,tq_run_native native s g rows grid w x [] state state
| TqNativeRunStep : forall action actions state middle final,
    tq_step_native native s g rows grid w x action state middle ->
    tq_run_native native s g rows grid w x actions middle final ->
    tq_run_native native s g rows grid w x (action::actions) state final.
