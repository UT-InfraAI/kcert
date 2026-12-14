(** * Flag-gated native machine of the pre-rounded TF32 convolution (design G2).
    The kernel printed by emit/Tf32ConvPrinter.v for a stage that requests [kcert.window_prerounded]
    ([tp_native_plan_of]) reads two flag words before its first tile: the weight word at index [nw] and
    the input word at index [nx] (the last element of each view). Every tile of the launch then takes one
    of two paths, uniformly for the whole launch:

    - both flag words are [1.0] ([tf_flag_word], [0x3f800000]): the fast path. The kernel stages the
      words as they are and runs the [steps] chained
      [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] instructions of every output on them, with no
      rounding, no guard fold, no vote and no fallback: the operand words are the caller's words
      themselves ([tf_a_word], [tf_b_word]: no [tf32_rna_word]);
    - otherwise: every tile is a tile of the guarded machine of spec/machine/Tf32ConvContraction.v
      ([tg_tile_values]): the rounding pass, the per-tile guard and the exact fallback of the earlier
      kernel, on the same words.

    The tiles, the block assignment, the PTX fragment layout, the bias epilogue and the publication are
    those of [Tf32ConvContraction]. The machine asserts nothing about the words: on the fast path a word
    that is not a TF32 fixed point is read as it is. The theorems that relate the fast path to the source
    take the flag premise (spec/problem/ValuePremise.v, [flag_premise_valid]: flag set => every word a
    tf32-rna/v1 fixed point below the guard limit) as a hypothesis; under it every run of this machine is
    a run of the guarded machine (analyses/tf32conv/Tf32ConvFlaggedRuns.v). The flag reads, the two
    printed tile loops and the launch-uniform branch are printer details inside the external
    correspondence boundary. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** The flag word: [1.0]. *)
Definition tf_flag_word : Z := 1065353216%Z.
(** Both flags are set. *)
Definition tf_flaggedb (w x:nat->Z) (nw nx:nat) := Z.eqb (w nw) tf_flag_word && Z.eqb (x nx) tf_flag_word.

(** The fast-path operand words: the caller's words for [k < K], zero beyond; an outside input term and
    an inactive A row are zero, as in [tg_a_word] and [tg_b_word], without the rounding. *)
Definition tf_a_word s (w:nat->Z) oc k : Z :=
  if Nat.ltb k (tg_terms s) && Nat.ltb oc (tg_out_channels s) then w (tg_weight_index s oc k) else 0%Z.
Definition tf_b_word s (x:nat->Z) b p k : Z :=
  if Nat.ltb k (tg_terms s) && tg_insideb s p k then x (tg_input_index s b p k) else 0%Z.
Definition tf_a_register s (w:nat->Z) m0 st l i :=
  let g:=l/4 in let t:=l mod 4 in tf_a_word s w (m0+g+8*(i mod 2)) (8*st+t+4*(i/2)).
Definition tf_b_register s gm (x:nat->Z) tile n0 st l i :=
  let g:=l/4 in let t:=l mod 4 in
  if tg_slot_activeb s gm tile (n0+g) then
    tf_b_word s x (tg_tile_batch s gm tile) (tg_slot_position s gm tile (n0+g)) (8*st+t+4*i)
  else 0%Z.
Definition tf_step_input s gm w x tile m0 n0 st seed row col :=
  ptx_mma_input (tf_a_register s w m0 st) (tf_b_register s gm x tile n0 st) seed row col.
Inductive tf_native_chain (native:mma_tf32_dot->Z->Prop) s gm w x tile m0 n0 row col : list nat -> Z -> Z -> Prop :=
| TfChainDone : forall seed,tf_native_chain native s gm w x tile m0 n0 row col [] seed seed
| TfChainStep : forall st rest seed middle final,
    native (tf_step_input s gm w x tile m0 n0 st seed row col) middle ->
    tf_native_chain native s gm w x tile m0 n0 row col rest middle final ->
    tf_native_chain native s gm w x tile m0 n0 row col (st::rest) seed final.

(** The values a block may publish for a tile: with both flags set, the epilogue of the fast-path chain;
    otherwise the values of the guarded machine. *)
Definition tf_tile_values native s g rows w x e nw nx t (value:nat->nat->Z) : Prop :=
  if tf_flaggedb w x nw nx then
    let b:=tg_tile_batch s g t in
    forall m n,m<tg_mblock g -> n<tg_slots g -> tg_slot_activeb s g t n=true ->
      tg_tile_channel s g t m<tg_out_channels s -> b*tg_out_channels s+tg_tile_channel s g t m<rows ->
      let oc:=tg_tile_channel s g t m in
      exists chain,tf_native_chain native s g w x t (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tg_steps s)) 0%Z chain /\
        value m n=tg_epilogue s e oc chain
  else tg_tile_values native s g rows w x e t value.

(** Physical action: block [bid] completes its next tile. *)
Inductive tf_step native s g rows grid w x e nw nx : nat -> tg_state -> tg_state -> Prop :=
| TfStep : forall bid state value,
    bid<grid ->
    let t:=tc_block_tile grid bid (tg_progress state bid) in
    t<tg_tiles s g rows ->
    tf_tile_values native s g rows w x e nw nx t value ->
    tf_step native s g rows grid w x e nw nx bid state
      {|tg_progress:=tg_set_progress (tg_progress state) bid (S (tg_progress state bid));
        tg_log:=rev (tg_tile_outputs s g rows t value)++tg_log state|}.
Inductive tf_run native s g rows grid w x e nw nx : list nat -> tg_state -> tg_state -> Prop :=
| TfRunDone : forall state,tf_run native s g rows grid w x e nw nx [] state state
| TfRunStep : forall action actions state middle final,
    tf_step native s g rows grid w x e nw nx action state middle ->
    tf_run native s g rows grid w x e nw nx actions middle final ->
    tf_run native s g rows grid w x e nw nx (action::actions) state final.
