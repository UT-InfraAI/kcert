# Checked 32-bit index TF32 direct convolution

`contraction.tf32_window_narrow [grid]` is an explicit alternative to `contraction.tf32_mma [grid]` for the
padded unit-stride direct convolution class of `emit/Tf32ConvPrinter.v` (`tg_splitb`, #443). It keeps the
caller ABI, views, TF32-RNA word graph, tiles, staging, MMA grouping, operand guard, exact fallback and output
relation of the `contraction.tf32_mma` plan. Only the integer width of the kernel's arithmetic changes.

The selected kernel prints every arithmetic index as a 32-bit integer: index constants, address arithmetic,
compares, selects and loop induction variables. Memref indices, the ABI and global pointer values stay 64-bit.
Each memref access casts its 32-bit index back to `index`, and each `getelementptr` offset is the zero extension
of a selected, non-negative offset. Alignment tests and shared-memory addresses use the low 32 bits of their
pointers. In the #43 geometry the input and weight copies are already 16-byte `cp.async` copies
(`tg_xstatic`, `tg_wstatic`), so the variant changes only the index width.

The request requires one positive grid of at most 65,535, no sites or strings, a source of the generalized
template in the class, and an outer loop with no prior annotation. Native selection also requires multi-row
tiles, no bias, the guarded (v1) plan and conservative headroom:
- every printed index constant and the weight extent below 2^30;
- the tile count, the padded input address intermediates and the output address intermediates, at the caller's
  row bound, below 2^30.

The request is admitted when the narrow kernel is selected or when the stage is a direct-weight
stage of the class outside the 32-bit class (one-row tiles, such as the 224 x 224 and 112 x 112 layers of the A100
L3 CNNs, or no headroom): `tg_free_window_requestedb` in `emit/Tf32PremisedPrinter.v`. Under value premises that
discharge the operand guard such a stage prints the guard-free kernel of the same plan with 64-bit indices (the
plan of `tg_free_plan`, whose refinement is `Tf32ConvPremisedRefinement`); without them it prints what the
unmarked stage prints, byte for byte. Unsupported sources, shapes, bounds and requests are
refused, and the old mapping remains available.

The admission check builds its origin as native emission does (`source_api_native_origin`): the target's static
workgroup bytes and its opt-in workgroup bytes, as `contraction.tf32_window_prerounded` does. The
geometry is selected under the static limit first (`tg_native_workgroup_limit`). So every stage admitted before
selects the same geometry and prints the same text, and the pipelined class (K >= 1024, a dynamic shared-memory
arena of 58–86 KB on the A100 L3 VGG, RegNet and AlexNet layers), which the static limit alone refused, is now
admitted.

With a v2 caller contract whose input and weight value premises discharge the
operand guard (every word finite with magnitude below 2^56), the same explicit
request can print the guard-free narrow kernel. The source, tile geometry,
TF32 rounding, MMA grouping and output budget are unchanged. The mixed pipeline
checker accepts this direct-window case after the existing row-run case. Its
`tn_mixed_stage_sound` and progress theorems use the existing guard-discharge
equivalence; outside the premises the stage promises only its memory frame.
The host must check the value premises before launching. The guarded v1
contract continues to select its earlier emission byte for byte.

Level 2 #43 exposes this contract as `spec(premised=True)` and
`experiment.py --premised`. Its runner checks both input views before the
first launch. The standard contract and guarded fallback remain available.

## Proof boundary

The pass adds a typed advisory loop annotation, `kcert.window_narrow = 1 : i32` (its own key; an IR spec
change). The annotation has no execution semantics. The existing source-step checker re-admits the complete
serial source and supplies complete-memory refinement; that step composes with the existing proved
`contraction.tf32_mma` mapping. The marker cannot enable the narrow kernel without the checked recipe, immutable
source identity, caller bounds, separated output and supported geometry: `tg_narrow_selection_is_explicit`
states that the selected plan is the plan of `tg_native_plan_of`, so the machine
(`spec/machine/Tf32ConvContraction.v`) and its refinement are unchanged.

`analyses/tf32conv/Tf32ConvNarrow.v` proves the integer facts the headroom relies on: exact 32-bit sums and
products below 2^30, wrapping that commutes with the operations, the unsigned border test of a padded coordinate
(32-bit and 64-bit tests agree), the zero extension of a selected offset, low-pointer alignment and exact shared
addresses. Correspondence between the emitted MLIR/PTX and the machine remains the repository's external
printer/backend boundary; these lemmas are not a proof of the complete printed program. No axioms or device
hypotheses are added.

Unmarked requests keep the earlier native selection by theorem
(`tg_unmarked_function_keeps_original_emission`; `tg_print_function_with ... false` is `tg_print_function`).
A comparison against an independently built compiler at the PR base checks their historical emission bytes
(study).
