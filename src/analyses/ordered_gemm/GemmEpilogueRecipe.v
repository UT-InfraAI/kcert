(** Soundness of the checked GEMM epilogue recipe: what [ge_check_recipe]
    and [ge_source_recipe] establish when they succeed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate.
Import ListNotations.
Open Scope nat_scope.

Theorem ge_source_recipe_sound : forall parameters body syntax ids arith d positions epilogue views,
  ge_source_recipe parameters body=Some (syntax,ids,arith,d,positions,epilogue,views) ->
  wf_describe body=Some syntax /\ ids=gm_propose syntax /\ arith=gm_arith_of syntax /\
  gm_source_dims (gm_form_of syntax) syntax ids=Some d /\ ge_epilogue syntax ids=Some epilogue /\
  ge_source_checkb (gm_form_of syntax) arith syntax ids d epilogue=true /\
  wf_parameter_position parameters (gid_a ids)=Some (gpos_a positions) /\
  wf_parameter_position parameters (gid_b ids)=Some (gpos_b positions) /\
  wf_parameter_position parameters (wf_view syntax)=Some (gpos_c positions) /\
  wf_parameter_position parameters (wf_rows syntax)=Some (gpos_rows positions) /\
  wf_parameter_position parameters (wf_count syntax)=Some (gpos_count positions) /\
  ge_view_positions parameters (ge_tail_views epilogue)=Some views /\
  gm_views_checkb parameters syntax ids (gpos_c positions)=true /\
  ge_views_checkb parameters (gpos_c positions) (ge_tail_views epilogue)=true /\
  nth_error parameters (gpos_rows positions)=Some (wf_rows syntax,ScalarType Index) /\
  nth_error parameters (gpos_count positions)=Some (wf_count syntax,ScalarType Index).
Proof.
  intros parameters body syntax ids arith d positions epilogue views Checked;unfold ge_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (gm_source_dims (gm_form_of found) found (gm_propose found)) as [dims|] eqn:Dims;[|discriminate].
  destruct (ge_epilogue found (gm_propose found)) as [tail|] eqn:Tail;[|discriminate].
  destruct (ge_source_checkb _ _ found (gm_propose found) dims tail) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (gid_a _)) as [a|] eqn:A;[|discriminate].
  destruct (wf_parameter_position _ (gid_b _)) as [b|] eqn:B;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (wf_parameter_position _ (wf_count _)) as [k|] eqn:K;[|discriminate].
  destruct (ge_view_positions _ _) as [found_views|] eqn:V;[|discriminate].
  destruct (nth_error _ a) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ b) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate;
  destruct (nth_error _ k) as [[? [[]| | |]]|] eqn:Count;try discriminate.
  destruct (gm_views_checkb _ _ _ _ && ge_views_checkb _ _ _) eqn:Views;[|discriminate].
  apply Bool.andb_true_iff in Views as [Gm Ge].
  injection Checked as <- <- <- <- <- <- <-;cbn [gpos_a gpos_b gpos_c gpos_rows gpos_count].
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  destruct (wf_position_from_sound _ _ _ _ K) as [_ [count_type CountAt]];rewrite Nat.sub_0_r in CountAt.
  repeat split;try assumption.
  - rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
  - rewrite CountAt in Count;injection Count as _ E;rewrite CountAt,E;reflexivity.
Qed.

Theorem ge_check_recipe_sound : forall function recipe,ge_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (gmr_reference (ger_gemm recipe))=Some (gmr_decoded (ger_gemm recipe)) /\
  ge_source_recipe (decoded_function_parameters (gmr_decoded (ger_gemm recipe)))
    (decoded_body (decoded_function_region (gmr_decoded (ger_gemm recipe))))=
    Some (gmr_syntax (ger_gemm recipe),gmr_ids (ger_gemm recipe),gmr_arith (ger_gemm recipe),gmr_dims (ger_gemm recipe),
      gmr_positions (ger_gemm recipe),ger_epilogue recipe,ger_views recipe).
Proof.
  intros function recipe Checked;unfold ge_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (ge_source_recipe _ _) as [[[[[[[syntax ids] arith] d] positions] epilogue] views]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.
