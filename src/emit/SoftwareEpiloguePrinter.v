(** Declared software unary functions inside a scalar accumulator epilogue. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive FloatingSoftware
  NormalizedSoftware NormalizedSoftwareApprox NormalizedSoftwareLog NormalizedSoftwareErf.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** Declared software words
    A declared software unary word of the epilogue prints the expansion of its profile that every other stage using
    the word prints (emit/NormalizedPrinter.v over the expansion lists of spec/ir/NormalizedSoftware*.v), with this
    store's names for its operand and its result: an [scf.if] on [%__kcert_software_true] (the function's software
    prefix, printed because the source contains the word) whose region holds the expansion under the reserved
    [%__kcert_<profile>_k] names, local to that region. [tre_software_text_normalized] states that, under the
    normalized names, the text is the normalized printer's. *)
Definition tre_software_local prefix (input:string) (id:nat) :=
  if Nat.eqb id 0 then input else prefix ++ normalized_natural id.
Definition tre_software_part prefix input (part:list normalized_primitive) :=
  normalized_options (map (normalized_print_plain_operation_with_names (tre_software_local prefix input)) part).
Definition tre_software_if (result input body yield:string) :=
  "      "++result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
  body++
  "        scf.yield "++yield++" : f32"++normalized_newline++
  "      } else {"++normalized_newline++
  "        scf.yield "++input++" : f32"++normalized_newline++
  "      }"++normalized_newline.
Definition tre_software_flat prefix expansion result input :=
  match tre_software_part prefix input expansion with
  | Some commands=>Some (tre_software_if result input (normalized_join "" commands) (tre_software_local prefix input 1%nat))
  | None=>None end.
(** The error function: its prefix, then an [scf.if] on the prefix flag (local 6) with the small body yielding local
    21 and the large body local 67, into local 1. *)
Definition tre_software_erf result input :=
  let n:=tre_software_local "%__kcert_erfa_" input in
  match tre_software_part "%__kcert_erfa_" input software_erf_prefix,
    tre_software_part "%__kcert_erfa_" input software_erf_small_body,
    tre_software_part "%__kcert_erfa_" input software_erf_large_body with
  | Some prefix,Some small,Some large=>Some (
    "      "++result++" = scf.if "++normalized_software_true_name++" -> (f32) {"++normalized_newline++
    normalized_join "" prefix++
    "      "++n 1%nat++" = scf.if "++n 6%nat++" -> (f32) {"++normalized_newline++
    normalized_join "" small++
    "        scf.yield "++n 21%nat++" : f32"++normalized_newline++
    "      } else {"++normalized_newline++
    normalized_join "" large++
    "        scf.yield "++n 67%nat++" : f32"++normalized_newline++
    "      }"++normalized_newline++
    "        scf.yield "++n 1%nat++" : f32"++normalized_newline++
    "      } else {"++normalized_newline++
    "        scf.yield "++input++" : f32"++normalized_newline++
    "      }"++normalized_newline)
  | _,_,_=>None end.
Definition tre_software_text algorithm result input := match algorithm with
  | SoftwareFP32ExpV2=>tre_software_flat "%__kcert_exp_" software_exp_canonical_expansion result input
  | SoftwareFP32ExpApproxV1=>tre_software_flat "%__kcert_expa_" software_exp_approx_expansion result input
  | SoftwareFP32LogApproxV1=>tre_software_flat "%__kcert_loga_" software_log_approx_expansion result input
  | SoftwareFP32Log1pApproxV1=>tre_software_flat "%__kcert_log1pa_" software_log1p_approx_expansion result input
  | SoftwareFP32ErfApproxV1=>tre_software_erf result input end.
Theorem tre_software_text_normalized : forall input result,
  tre_software_text SoftwareFP32ExpV2 (normalized_ssa result) (normalized_ssa input)=
    normalized_print_fp32_software_exp input result /\
  tre_software_text SoftwareFP32ExpApproxV1 (normalized_ssa result) (normalized_ssa input)=
    normalized_print_fp32_software_expa input result /\
  tre_software_text SoftwareFP32LogApproxV1 (normalized_ssa result) (normalized_ssa input)=
    normalized_print_fp32_software_loga input result /\
  tre_software_text SoftwareFP32Log1pApproxV1 (normalized_ssa result) (normalized_ssa input)=
    normalized_print_fp32_software_log1pa input result /\
  tre_software_text SoftwareFP32ErfApproxV1 (normalized_ssa result) (normalized_ssa input)=
    normalized_print_fp32_software_erfa input result.
Proof. intros input result;repeat split;reflexivity. Qed.
