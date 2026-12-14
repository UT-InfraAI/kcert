(** The shared publication protocol of persistent convolution tiles. The
    arithmetic relation of a tile is a parameter; progress counters, output
    ownership, duplicate prevention and memory publication are unchanged. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
Import ListNotations.
Open Scope nat_scope.

Inductive cp_step (s:tg_shape) (g:tg_geometry) rows grid
  (values:nat->(nat->nat->Z)->Prop) : nat->tg_state->tg_state->Prop :=
| CpStep : forall bid state value,
    bid<grid ->
    let tile:=tc_block_tile grid bid (tg_progress state bid) in
    tile<tg_tiles s g rows -> values tile value ->
    cp_step s g rows grid values bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tg_tile_outputs s g rows tile value)++tg_log state|}.
Inductive cp_run s g rows grid values : list nat->tg_state->tg_state->Prop :=
| CpRunDone : forall state,cp_run s g rows grid values [] state state
| CpRunStep : forall action actions state middle final,
    cp_step s g rows grid values action state middle -> cp_run s g rows grid values actions middle final ->
    cp_run s g rows grid values (action::actions) state final.
