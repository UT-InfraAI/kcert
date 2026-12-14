(** * Native machine for the exact NCHW -> NHWC transpose (#470).

    The reference scalar IR is unchanged. This optional native machine models the persistent kernel printed
    by emit/TransposeTilesPrinter.v for the checked transpose source (analyses/transpose/TransposeSource.v):

      for r < rows { for c < C { y[r*C + c] = f(x[(r/P*C + c)*P + r mod P]) } }

    with [f] the identity, or [tf32-rna/v1] ([tf32_rna_word]) for a rounded shape ([tt_rounded], the fused
    rounded NHWC layout of the TF32 convolutions: one exact stage that reads and writes each word once).

    - a tile is [TP] consecutive output rows (pixels of one image) and all [C] channels, that is the [TP*C]
      consecutive output words from [t*TP*C]; worker [w] of [grid] runs tiles [w, w+grid, ...];
    - every word a tile publishes is [X] at the transposed index, where [X] is the word the kernel stages for
      each input word: the input word itself, or for a rounded shape its [tf32-rna/v1] rounding ([tt_staged]).
      The kernel computes nothing else on the words.

    No device or numerical premise is involved. The correspondence between the printed kernel and this
    machine is part of the external printer and backend boundary (docs/SOURCE_REFINEMENT_MODEL.md). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** The shape: [C] channels and [P] pixels per image, and whether every word is rounded with [tf32-rna/v1]. *)
Record tt_shape := {tt_channels:nat; tt_pixels:nat; tt_rounded:bool}.
(** The word written for input word [v]. *)
Definition tt_value s (v:Z) : Z := if tt_rounded s then tf32_rna_word v else v.
(** The words the kernel stages from the input words [X]. *)
Definition tt_staged s (X:nat->Z) (index:nat) : Z := tt_value s (X index).
Definition tt_shape_validb s := Nat.ltb 0 (tt_channels s) && Nat.ltb 0 (tt_pixels s).
(** The input word of NHWC output element [idx = r*C + c]: [(r/P*C + c)*P + r mod P]. *)
Definition tt_input_index s (idx:nat) : nat :=
  let r:=idx/tt_channels s in let c:=idx mod tt_channels s in
  (r/tt_pixels s*tt_channels s+c)*tt_pixels s+r mod tt_pixels s.

(** ** Tiles of [tp] rows *)
Definition tt_tile_words s tp := tp*tt_channels s.
Definition tt_tiles tp rows := (rows+tp-1)/tp.
(** The outputs of tile [t]: every word [t*TP*C + k] ([k < TP*C]) below [rows*C], with its input word. *)
Definition tt_tile_outputs s tp rows (X:nat->Z) t : list (nat*Z) :=
  flat_map (fun k=>let idx:=t*tt_tile_words s tp+k in
    if Nat.ltb idx (rows*tt_channels s) then [(idx,X (tt_input_index s idx))] else [])
    (seq 0 (tt_tile_words s tp)).

(** Physical action: worker [w] completes its next tile (the state is that of the conv machine). *)
Inductive tt_machine_step s tp rows grid X : nat -> tg_state -> tg_state -> Prop :=
| TtStep : forall w state,
    w<grid ->
    let t:=tc_block_tile grid w (tg_progress state w) in
    t<tt_tiles tp rows ->
    tt_machine_step s tp rows grid X w state
      {|tg_progress:=tg_set_progress (tg_progress state) w (S (tg_progress state w));
        tg_log:=rev (tt_tile_outputs s tp rows X t)++tg_log state|}.
Inductive tt_run s tp rows grid X : list nat -> tg_state -> tg_state -> Prop :=
| TtRunDone : forall state,tt_run s tp rows grid X [] state state
| TtRunStep : forall action actions state middle final,
    tt_machine_step s tp rows grid X action state middle ->
    tt_run s tp rows grid X actions middle final ->
    tt_run s tp rows grid X (action::actions) state final.
Definition tt_worker_count tp rows grid w :=
  if Nat.ltb w (tt_tiles tp rows) then (tt_tiles tp rows-w+grid-1)/grid else 0.
Definition tt_finished tp rows grid state :=
  forall w,w<grid -> tg_progress state w=tt_worker_count tp rows grid w.
(** What a finished run publishes: every output index below [rows*C] exactly once, with [word]. *)
Definition tt_outputs_source s rows (word:nat->Z) (state:tg_state) :=
  NoDup (map fst (tg_log state)) /\ Permutation (map fst (tg_log state)) (seq 0 (rows*tt_channels s)) /\
  forall idx v,In (idx,v) (tg_log state) -> v=word idx.
