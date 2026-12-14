(** The checked source and native recipe of the single-pass TF32 GEMM with a
    general scalar epilogue ([contraction.tf32_mma_gemm_epilogue]).

    The source is the ordered GEMM of GemmEpilogueTemplate.v whose K step is
    the single-TF32 body ([ar = rna(a)], [br = rna(b)], [acc = fma(ar, br, acc)]
    from [+0], the body of [contraction.tf32_mma_gemm]), with a row-major A
    (possibly batched) and a straight-line strict-FP32 epilogue between the
    fold and the single store:

      dot = for k < kact iter_args(acc = +0.0) { ... };
      E;                               (the epilogue)
      cidx = cbase + c; C[cidx] = value

    The epilogue language and its check are those of the ordered FP32 GEMM
    epilogue ([ge_tail_scope], [ge_tail_value]); only the body differs: the
    exact FP32 bodies of [ge_source_checkb] are replaced by the single-TF32
    body. The check of the projection (the source with the epilogue removed,
    storing [dot]) is the ordered GEMM template check, so every fact of
    GemmEpilogueEvent.v ([ge_source_facts]) holds. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceFacts GemmRecipe GemmEpilogueTemplate
 GemmEpilogueSource GemmEpilogueEvent.
Import ListNotations.
Open Scope nat_scope.

(** Only the single-TF32 body, with a row-major A. *)
Definition te_single_formb f arith := match arith with GtTf32=>negb (gf_at f) | _=>false end.

(** The source check: [ge_source_checkb] with the single-TF32 body in place of the exact bodies. *)
Definition te_source_checkb f arith syntax ids d (epilogue:list structured_instruction) :=
  let root:=wf_root syntax in
  let dot:=nth 0 (wf_results syntax) 0 in
  te_single_formb f arith &&
  gm_source_checkb f arith (ge_projection syntax ids) ids d &&
  (match epilogue with []=>false | _=>true end) &&
  (match ge_tail_scope root syntax ids {|ges_floats:=[dot];ges_conditions:=[];ges_indices:=[]|} epilogue with
   | Some _=>true | None=>false end) &&
  (match ge_tail_value epilogue with Some value=>Nat.eqb value (wf_value syntax) | None=>false end) &&
  forallb (fun id=>negb (ge_literalb root id)) [wf_row syntax;wf_column syntax;dot] &&
  tc_distinctb (gm_checked_ids f arith (ge_projection syntax ids) ids++ge_tail_results epilogue).

Theorem te_source_checkb_sound : forall f arith syntax ids d epilogue,
  ge_epilogue syntax ids=Some epilogue -> te_source_checkb f arith syntax ids d epilogue=true ->
  te_single_formb f arith=true /\ ge_source_facts f arith syntax ids d epilogue.
Proof.
  intros f arith syntax ids d epilogue Epilogue Checked;unfold te_source_checkb in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[Single Gemm] Nonempty] Scope] Value] Literals] Distinct].
  split;[exact Single|constructor].
  - exact (gm_source_checkb_sound _ _ _ _ _ Gemm).
  - exact (ge_epilogue_decomposition _ _ _ Epilogue).
  - unfold ge_initial_scope,ge_dot.
    destruct (ge_tail_scope _ _ _ _ _) as [scope'|];[exists scope';reflexivity|discriminate].
  - destruct (ge_tail_value epilogue) as [value|];[apply Nat.eqb_eq in Value;rewrite Value;reflexivity|discriminate].
  - intros id Literal;cbn [forallb] in Literals;repeat rewrite Bool.andb_true_iff in Literals.
    destruct Literals as [Row [Column [Dot _]]].
    repeat split;intros ->;
      [rewrite Literal in Row|rewrite Literal in Column|unfold ge_dot in Literal;rewrite Literal in Dot];discriminate.
Qed.

(** Source-level check, shared by the pass and the native recipe ([ge_source_recipe] with [te_source_checkb]). *)
Definition te_source_recipe (parameters:list (nat*runtime_type)) (body:structured_region)
  : option (warp_fold_syntax*gm_ids*gt_arithmetic*gm_dims*gm_positions*list structured_instruction*list (nat*nat)) :=
  match wf_describe body with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in
    match gm_source_dims (gm_form_of syntax) syntax ids,ge_epilogue syntax ids with
    | Some d,Some epilogue=>if te_source_checkb (gm_form_of syntax) arith syntax ids d epilogue then
      let views:=ge_tail_views epilogue in
      match wf_parameter_position parameters (gid_a ids),wf_parameter_position parameters (gid_b ids),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        wf_parameter_position parameters (wf_count syntax),ge_view_positions parameters views with
      | Some a,Some b,Some c,Some rows,Some count,Some positions=>
        match nth_error parameters a,nth_error parameters b,nth_error parameters c,nth_error parameters rows,
          nth_error parameters count with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index),Some (_,ScalarType Index)=>
          if gm_views_checkb parameters syntax ids c && ge_views_checkb parameters c views then
            Some (syntax,ids,arith,d,{|gpos_a:=a;gpos_b:=b;gpos_c:=c;gpos_rows:=rows;gpos_count:=count|},epilogue,positions)
          else None
        | _,_,_,_,_=>None end
      | _,_,_,_,_,_=>None end
      else None
    | _,_=>None end
  | None=>None end.

(** The native recipe of a mapped stage, as [ge_check_recipe]. *)
Definition te_check_recipe (function:normalized_function) : option ge_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match te_source_recipe (decoded_function_parameters decoded)
          (decoded_body (decoded_function_region decoded)) with
        | Some (syntax,ids,arith,d,positions,epilogue,views)=>
          Some {|ger_gemm:={|gmr_mapped:=mapped;gmr_reference:=reference;gmr_decoded:=decoded;gmr_syntax:=syntax;
              gmr_ids:=ids;gmr_arith:=arith;gmr_dims:=d;gmr_positions:=positions|};
            ger_epilogue:=epilogue;ger_views:=views|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Theorem te_source_recipe_sound : forall parameters body syntax ids arith d positions epilogue views,
  te_source_recipe parameters body=Some (syntax,ids,arith,d,positions,epilogue,views) ->
  wf_describe body=Some syntax /\ ids=gm_propose syntax /\ arith=gm_arith_of syntax /\
  gm_source_dims (gm_form_of syntax) syntax ids=Some d /\ ge_epilogue syntax ids=Some epilogue /\
  te_source_checkb (gm_form_of syntax) arith syntax ids d epilogue=true /\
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
  intros parameters body syntax ids arith d positions epilogue views Checked;unfold te_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (gm_source_dims (gm_form_of found) found (gm_propose found)) as [dims|] eqn:Dims;[|discriminate].
  destruct (ge_epilogue found (gm_propose found)) as [tail|] eqn:Tail;[|discriminate].
  destruct (te_source_checkb _ _ found (gm_propose found) dims tail) eqn:Check;[|discriminate].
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

Theorem te_check_recipe_sound : forall function recipe,te_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (gmr_reference (ger_gemm recipe))=Some (gmr_decoded (ger_gemm recipe)) /\
  te_source_recipe (decoded_function_parameters (gmr_decoded (ger_gemm recipe)))
    (decoded_body (decoded_function_region (gmr_decoded (ger_gemm recipe))))=
    Some (gmr_syntax (ger_gemm recipe),gmr_ids (ger_gemm recipe),gmr_arith (ger_gemm recipe),gmr_dims (ger_gemm recipe),
      gmr_positions (ger_gemm recipe),ger_epilogue recipe,ger_views recipe).
Proof.
  intros function recipe Checked;unfold te_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (te_source_recipe _ _) as [[[[[[[syntax ids] arith] d] positions] epilogue] views]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.

(** The pass checks the serial source itself. *)
Definition te_check_source {S:Type} (parameters:list (nat*runtime_type)) (_schema:S) (body:structured_region) :=
  te_source_recipe parameters body.
