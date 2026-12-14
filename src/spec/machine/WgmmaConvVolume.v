(** * Guard-free direct TF32 [wgmma] convolution machine of volumetric outputs (the volumetric im2col form, L2 #77; approved 2026-11-18).
    The linear-geometry instance of the guard-free machine below takes each slot's output position in the
    template's full output order (spec/machine/Tf32ConvContraction.v): slot [n] of block tile [t] is the position
    [P = 128*t + n] of the flattened (batch, depth, row, column) order, batch [P / OP] and output position [P mod OP]
    ([OP = OD*OH*OW], [tg_out_plane]). Its A word at term [k] is the template's input word of that position and term
    ([tg_insideb], [tg_input_index]): [+0] for a term outside the input or past [K], and for a slot whose batch is not
    active ([tg_active_batches]). The B words, units, unit instances, plans, descriptors, block assignment, state and
    the native chain are shared with the 2D instance; there is no operand guard and no source
    fallback. On a shape of one output depth plane the A words and the publications are those of the 2D machine's
    linear geometry.

    [native] is the instruction relation of one scalar output; the machine asserts nothing about it. Theorems that
    relate this machine to the source take the device premise [wgmma_tf32_numerical_conformance params native] and
    the caller's input-range precondition as hypotheses.

    Outside the model, as for [WgmmaConvContraction]: the producer warp, the rank-5 TMA im2col loads (the out-of-bounds
    zero fill gives the padding), the mbarriers and their phases, the number of [wgmma] groups in flight and the
    output stores. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
Import ListNotations.
Open Scope nat_scope.

(** The batch and output position of flattened position [P], and the linear tiles of the active batches. *)
Definition wcv_batch s P := P/tg_out_plane s.
Definition wcv_position s P := P mod tg_out_plane s.
Definition wcv_tiles s rows := (tg_active_batches s rows*tg_out_plane s+127)/128.
(** The input word of position [p] of batch [b] at term [k], [+0] outside the input or past [K]. *)
Definition wcv_raw s (x:nat->Z) b p k : Z :=
  if Nat.ltb k (tg_terms s) && tg_insideb s p k then x (tg_input_index s b p k) else 0%Z.
(** A words of half [half] of block tile [t] at [wg_index m k = m*D + k]. *)
Definition wcv_unit_a s rows (x:nat->Z) t half (index:nat) : Z :=
  let m:=index/wc_depth s in let k:=index mod wc_depth s in let P:=wc_slot_pixel t (64*half+m) in
  if Nat.ltb (wcv_batch s P) (tg_active_batches s rows) then wcv_raw s x (wcv_batch s P) (wcv_position s P) k
  else 0%Z.
(** Instruction [st] of half [half] of block tile [t] reads the raw unit words at its descriptors' addresses. *)
Definition wcv_staged_with s (a:nat->Z) plan w t half (image_a image_b:nat->Z->Z) : Prop :=
  let unit:=wc_unit_plan plan (wc_unit_tile t half) in
  forall st,st<tg_steps s ->
    (forall m k,m<64 -> k<8 ->
      image_a st (wg_k_address (wg_plan_a unit 0 st) m k)=a (wg_index (wc_unit_shape s) m (8*st+k))) /\
    (forall n k,n<tg_out_channels s -> k<8 ->
      image_b st (wg_k_address (wg_plan_b unit 0 st) n k)=wc_unit_b s w (wg_index (wc_unit_shape s) n (8*st+k))).
Definition wcv_staged s rows plan w x t half :=
  wcv_staged_with s (wcv_unit_a s rows x t half) plan w t half.

(** The outputs of a unit: row [m] and column [oc] publish output row [batch*OC + oc] at the slot's position when
    that row is below [rows]. *)
Definition wcv_unit_outputs s rows t half (value:nat->nat->Z) : list (nat*Z) :=
  flat_map (fun m=>flat_map (fun oc=>
    let P:=wc_slot_pixel t (64*half+m) in let r:=wcv_batch s P*tg_out_channels s+oc in
    if Nat.ltb r rows then [(tg_output_index s r (wcv_position s P),value m oc)] else [])
    (seq 0 (tg_out_channels s))) (seq 0 64).
(** The values a unit publishes: the native chain of its row [m] and column [oc]. *)
Definition wcv_native_value native s plan t half image_a image_b (value:nat->nat->Z) m oc : Prop :=
  wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc (seq 0 (tg_steps s)) 0%Z
    (value m oc).
Definition wcv_unit_values native s rows plan t half image_a image_b (value:nat->nat->Z) : Prop :=
  forall m oc,m<64 -> oc<tg_out_channels s ->
    wcv_batch s (wc_slot_pixel t (64*half+m))*tg_out_channels s+oc<rows ->
    wcv_native_value native s plan t half image_a image_b value m oc.
(** Both geometries use the same persistent schedule and state transition. *)
Inductive wcv_step_with (tiles grid:nat)
    (staged:nat->nat->(nat->Z->Z)->(nat->Z->Z)->Prop)
    (values:nat->nat->(nat->Z->Z)->(nat->Z->Z)->(nat->nat->Z)->Prop)
    (outputs:nat->nat->(nat->nat->Z)->list (nat*Z)) : nat -> wc_state -> wc_state -> Prop :=
| WcvStep : forall unit state image_a image_b value,
    unit<2*grid ->
    let t:=unit/2+wc_progress state unit*grid in
    let half:=unit mod 2 in
    t<tiles ->
    staged t half image_a image_b ->
    values t half image_a image_b value ->
    wcv_step_with tiles grid staged values outputs unit state
      {|wc_progress:=wc_set_progress (wc_progress state) unit (S (wc_progress state unit));
        wc_log:=rev (outputs t half value)++wc_log state|}.
Inductive wcv_run_with (step:nat->wc_state->wc_state->Prop) : list nat -> wc_state -> wc_state -> Prop :=
| WcvRunDone : forall state,wcv_run_with step [] state state
| WcvRunStep : forall action actions state middle final,
    step action state middle ->
    wcv_run_with step actions middle final ->
    wcv_run_with step (action::actions) state final.

Definition wcv_step native s rows plan grid w x :=
  wcv_step_with (wcv_tiles s rows) grid (wcv_staged s rows plan w x)
    (wcv_unit_values native s rows plan) (wcv_unit_outputs s rows).
Definition wcv_run native s rows plan grid w x :=
  wcv_run_with (wcv_step native s rows plan grid w x).
