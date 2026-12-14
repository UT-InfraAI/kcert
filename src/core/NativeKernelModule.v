(** The [gpu.module] wrapper of a native kernel text with its known launch
    sizes. Moved out of the retired core/WgmmaRnaGroupNormEmission.v (#1701)
    unchanged, names included: every native emitter of core/ that prints a
    one-kernel module shares it. It prints no operation of its own. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

Definition wgn_fp32_argument name words := name++": memref<"++wg_n words++"xf32>".
Definition wgn_native_module_grid_z name arguments grid grid_z block extra body :=
  "module {"++normalized_newline++"  gpu.module @device {"++normalized_newline++
  "    gpu.func @"++name++"("++normalized_join ", " arguments++") kernel attributes {"++
  "known_block_size = array<i32: "++wg_n block++", 1, 1>, known_grid_size = array<i32: "++wg_n grid++", 1, "++wg_n grid_z++">"++extra++
  "} {"++normalized_newline++body++"    }"++normalized_newline++"  }"++normalized_newline++"}"++normalized_newline.

Definition wgn_native_module name arguments grid := wgn_native_module_grid_z name arguments grid 1.
