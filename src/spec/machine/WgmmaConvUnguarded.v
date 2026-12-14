(** * Guard-free direct TF32 [wgmma] convolution machine (tf32-input-precondition, the H100 [wgmma] conv).
    The persistent launch of spec/machine/WgmmaConvContraction.v: the same block tiles, slots, units, unit
    instances ([wc_unit_a], [wc_unit_b]), plans and descriptors, block assignment, state and publication
    ([wc_state], [wc_unit_outputs]). There is no operand guard, no fixed-point check and no source fallback:
    every unit publishes the native chain of [ceil(K/8)] chained
    [wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32] instructions from [+0] at each of its active outputs.

    The kernel stages the workspace words as the earlier stages wrote them (TMA copies, no rounding), so each
    instruction reads the raw words of the unit instance at the addresses of its descriptors ([wcf_staged]); an
    inactive or dead slot is staged as in [WgmmaConvContraction] ([wc_unit_a]). What the instruction computes for
    any word is the relation [native]; the machine asserts nothing about it. Theorems that relate this machine to
    the source take the device premise [wgmma_tf32_numerical_conformance params native] and the caller's
    input-range precondition (every operand word a TF32 word, zero or normal, of magnitude below [2^56]) as
    hypotheses; they say nothing about inputs outside that range.

    Outside the model, as for [WgmmaConvContraction]: the producer warp, the TMA copies (the out-of-bounds zero
    fill gives the padding and the edges), the mbarriers and their phases, the number of [wgmma] groups in flight
    and the output stores. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction WgmmaConvVolume.
Import ListNotations.
Open Scope nat_scope.

(** Instruction [st] of half [half] of block tile [t] reads the raw unit words at its descriptors' addresses. *)
Definition wcf_staged s g rows plan w x t half :=
  wcv_staged_with s (wc_unit_a s g rows x t half) plan w t half.
(** The values a unit publishes: the native chain of its row [m] and column [oc]. *)
Definition wcf_unit_values native s g rows plan t half image_a image_b (value:nat->nat->Z) : Prop :=
  forall m oc,m<64 -> oc<tg_out_channels s -> wc_slot_activeb s g t (64*half+m)=true ->
    wc_slot_batch s g t (64*half+m)*tg_out_channels s+oc<rows ->
    wcv_native_value native s plan t half image_a image_b value m oc.
(** The 2D geometry supplies its tiles, operands and publications to the volumetric machine's scheduler. *)
Definition wcf_step native s g rows plan grid w x :=
  wcv_step_with (wc_tiles s g rows) grid (wcf_staged s g rows plan w x)
    (wcf_unit_values native s g rows plan) (wc_unit_outputs s g rows).
Definition wcf_run native s g rows plan grid w x :=
  wcv_run_with (wcf_step native s g rows plan grid w x).
