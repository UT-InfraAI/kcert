(** Zero-synchronization shared helpers and origin matcher for BF16/FP8 dot tiles (#1701 Wave 5).
    Verified BF16 dot emission lives in [core/BFloatDotVerifiedEmission.v]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StaticTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.


Definition bfloat_dot_origin_matchesb origin function :=
  match wf_parse_mapped function with
  | Some mapped =>
    wf_mapped_headersb mapped &&
    match wf_reference_function function mapped with
    | Some reference =>
      match decode_normalized_function Index64 reference with
      | Some decoded =>
        list_equalb subgroup_origin_parameter_eqb
          (subgroup_origin_parameters origin) (decoded_function_parameters decoded) &&
        structured_region_equalb (subgroup_origin_body origin)
          (decoded_body (decoded_function_region decoded))
      | None => false end
    | None => false end
  | None => false end.
