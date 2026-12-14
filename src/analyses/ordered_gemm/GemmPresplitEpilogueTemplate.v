(** The pre-split split-TF32 GEMM source with a general scalar epilogue (#1013).

    The source is the pre-split GEMM of GemmPresplitTemplate.v with a straight-line epilogue
    (analyses/epilogue/ScalarEpilogue.v) between the fold and the single store:

      dot = for k < kact iter_args(acc = +0.0) { ... };
      E;                                   (the epilogue)
      cidx = cbase + c; C[cidx] = value

    The epilogue loads caller views at the column [c], the row [r], or an output index [cbase + c]. The check
    includes the pre-split template check of the projection: the same source with the epilogue removed, storing the
    fold result. A Linear bias is an epilogue load at the column and an addition. This follows the convolution
    epilogue (analyses/tf32conv/Tf32ConvEpilogueTemplate.v). The pre-split identities [gps_propose] read the output
    index from the last tail instruction, so the source's identities are the projection's. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvEpilogueTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmPresplitTemplate GemmPresplitRecipe.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Open Scope nat_scope.

Definition gpe_dot syntax := nth 0 (wf_results syntax) 0.
Definition gpe_base ids := gid_cbase (gpi_core ids).
Definition gpe_out_index ids := gid_cidx (gpi_core ids).
(** The fixed indices an epilogue load may use: the column and the row. *)
Definition gpe_fixed syntax := [wf_column syntax;wf_row syntax].
Definition gpe_initial_scope syntax := {|eps_floats:=[gpe_dot syntax];eps_conditions:=[];eps_indices:=[]|}.

(** The projection: the same source with the epilogue removed, storing the fold result. *)
Definition gpe_projection syntax ids : warp_fold_syntax :=
  {|wf_root:=wf_root syntax;wf_zero:=wf_zero syntax;wf_one:=wf_one syntax;wf_rows:=wf_rows syntax;wf_row:=wf_row syntax;
    wf_row_prefix:=wf_row_prefix syntax;wf_columns:=wf_columns syntax;wf_column:=wf_column syntax;
    wf_column_prefix:=wf_column_prefix syntax;wf_count:=wf_count syntax;wf_induction:=wf_induction syntax;
    wf_arguments:=wf_arguments syntax;wf_initial:=wf_initial syntax;wf_results:=wf_results syntax;
    wf_types:=wf_types syntax;wf_body:=wf_body syntax;wf_yields:=wf_yields syntax;
    wf_tail:=[ep_output_index (gpe_base ids) (wf_column syntax) (gpe_out_index ids)];
    wf_view:=wf_view syntax;wf_value:=gpe_dot syntax;wf_index:=wf_index syntax|}.

Definition gpe_epilogue syntax ids :=
  ep_split_tail (gpe_base ids) (wf_column syntax) (gpe_out_index ids) (wf_tail syntax).

Definition gpe_source_checkb syntax ids d (epilogue:list structured_instruction) :=
  let root:=wf_root syntax in
  gps_source_checkb (gpe_projection syntax ids) ids d &&
  (match epilogue with []=>false | _=>true end) &&
  (match ep_tail_scope root (gpe_base ids) (wf_column syntax) (gpe_fixed syntax) (gpe_initial_scope syntax) epilogue with
   | Some _=>true | None=>false end) &&
  (match ep_tail_value epilogue with Some value=>Nat.eqb value (wf_value syntax) | None=>false end) &&
  forallb (fun id=>negb (ep_literalb root id)) (gpe_dot syntax::gpe_fixed syntax) &&
  tc_distinctb (gps_checked_ids (gpe_projection syntax ids) ids++ep_tail_results epilogue).

(** The checked recipe: the pre-split recipe of the projection's stage, its epilogue and the parameter positions of the
    views the epilogue loads. *)
Record gpe_recipe := {gper_gemm:gps_recipe;gper_epilogue:list structured_instruction;gper_views:list (nat*nat)}.

Definition gpe_source_recipe (decoded:decoded_function)
  : option (warp_fold_syntax*gps_ids*gps_dims*gm_positions*list structured_instruction*list (nat*nat)) :=
  match wf_describe (decoded_body (decoded_function_region decoded)) with
  | Some syntax=>let ids:=gps_propose syntax in
    match gps_source_dims syntax ids,gpe_epilogue syntax ids with
    | Some d,Some epilogue=>if gpe_source_checkb syntax ids d epilogue then
      let parameters:=decoded_function_parameters decoded in let c:=gpi_core ids in
      let views:=ep_tail_views epilogue in
      match wf_parameter_position parameters (gid_a c),wf_parameter_position parameters (gid_b c),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        wf_parameter_position parameters (wf_count syntax),tge_view_positions parameters views with
      | Some a,Some b,Some o,Some rows,Some count,Some positions=>
        match nth_error parameters a,nth_error parameters b,nth_error parameters o,nth_error parameters rows,
          nth_error parameters count with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index),Some (_,ScalarType Index)=>
          if gm_views_checkb parameters syntax c o && tge_views_checkb parameters o views then
            Some (syntax,ids,d,{|gpos_a:=a;gpos_b:=b;gpos_c:=o;gpos_rows:=rows;gpos_count:=count|},epilogue,positions)
          else None
        | _,_,_,_,_=>None end
      | _,_,_,_,_,_=>None end
      else None
    | _,_=>None end
  | None=>None end.

Definition gpe_check_recipe (function:normalized_function) : option gpe_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match gpe_source_recipe decoded with
        | Some (syntax,ids,d,positions,epilogue,views)=>
          Some {|gper_gemm:={|gpr_mapped:=mapped;gpr_reference:=reference;gpr_decoded:=decoded;gpr_syntax:=syntax;
              gpr_ids:=ids;gpr_dims:=d;gpr_positions:=positions|};
            gper_epilogue:=epilogue;gper_views:=views|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

Theorem gpe_source_recipe_sound : forall decoded syntax ids d positions epilogue views,
  gpe_source_recipe decoded=Some (syntax,ids,d,positions,epilogue,views) ->
  let parameters:=decoded_function_parameters decoded in
  wf_describe (decoded_body (decoded_function_region decoded))=Some syntax /\ ids=gps_propose syntax /\
  gps_source_dims syntax ids=Some d /\ gpe_epilogue syntax ids=Some epilogue /\
  gpe_source_checkb syntax ids d epilogue=true /\
  wf_parameter_position parameters (gid_a (gpi_core ids))=Some (gpos_a positions) /\
  wf_parameter_position parameters (gid_b (gpi_core ids))=Some (gpos_b positions) /\
  wf_parameter_position parameters (wf_view syntax)=Some (gpos_c positions) /\
  wf_parameter_position parameters (wf_rows syntax)=Some (gpos_rows positions) /\
  wf_parameter_position parameters (wf_count syntax)=Some (gpos_count positions) /\
  tge_view_positions parameters (ep_tail_views epilogue)=Some views /\
  gm_views_checkb parameters syntax (gpi_core ids) (gpos_c positions)=true /\
  tge_views_checkb parameters (gpos_c positions) (ep_tail_views epilogue)=true /\
  nth_error parameters (gpos_rows positions)=Some (wf_rows syntax,ScalarType Index) /\
  nth_error parameters (gpos_count positions)=Some (wf_count syntax,ScalarType Index).
Proof.
  intros decoded syntax ids d positions epilogue views Checked;cbv zeta;unfold gpe_source_recipe in Checked.
  destruct (wf_describe _) as [found|] eqn:Described;[|discriminate].
  destruct (gps_source_dims found (gps_propose found)) as [dims|] eqn:Dims;[|discriminate].
  destruct (gpe_epilogue found (gps_propose found)) as [tail|] eqn:Tail;[|discriminate].
  destruct (gpe_source_checkb found (gps_propose found) dims tail) eqn:Check;[|discriminate].
  destruct (wf_parameter_position _ (gid_a _)) as [a|] eqn:A;[|discriminate].
  destruct (wf_parameter_position _ (gid_b _)) as [b|] eqn:B;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (wf_parameter_position _ (wf_count _)) as [k|] eqn:K;[|discriminate].
  destruct (tge_view_positions _ _) as [found_views|] eqn:V;[|discriminate].
  destruct (nth_error _ a) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ b) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate;
  destruct (nth_error _ k) as [[? [[]| | |]]|] eqn:Count;try discriminate.
  destruct (gm_views_checkb _ _ _ _ && tge_views_checkb _ _ _) eqn:Views;[|discriminate].
  apply Bool.andb_true_iff in Views as [Gm Ge].
  injection Checked as <- <- <- <- <- <-;cbn [gpos_a gpos_b gpos_c gpos_rows gpos_count].
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  destruct (wf_position_from_sound _ _ _ _ K) as [_ [count_type CountAt]];rewrite Nat.sub_0_r in CountAt.
  repeat split;try assumption.
  - rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
  - rewrite CountAt in Count;injection Count as _ E;rewrite CountAt,E;reflexivity.
Qed.

Theorem gpe_check_recipe_sound : forall function recipe,gpe_check_recipe function=Some recipe ->
  decode_normalized_function Index64 (gpr_reference (gper_gemm recipe))=Some (gpr_decoded (gper_gemm recipe)) /\
  gpe_source_recipe (gpr_decoded (gper_gemm recipe))=
    Some (gpr_syntax (gper_gemm recipe),gpr_ids (gper_gemm recipe),gpr_dims (gper_gemm recipe),
      gpr_positions (gper_gemm recipe),gper_epilogue recipe,gper_views recipe).
Proof.
  intros function recipe Checked;unfold gpe_check_recipe in Checked.
  destruct (wf_parse_mapped function) as [mapped|];[|discriminate].
  destruct (wf_mapped_headersb mapped);[|discriminate].
  destruct (wf_reference_function function mapped) as [reference|];[|discriminate].
  destruct (decode_normalized_function Index64 reference) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (gpe_source_recipe decoded) as [[[[[[syntax ids] d] positions] epilogue] views]|] eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|exact Source].
Qed.

(** The pre-split template's tail is the one output index, so no checked pre-split source (with no epilogue) has an
    epilogue recipe: [ep_split_tail] of a one-instruction tail is the empty epilogue, which the check rejects. *)
Lemma gpe_epilogue_nonempty : forall syntax ids d epilogue,
  gpe_source_checkb syntax ids d epilogue=true -> epilogue<>[].
Proof.
  intros syntax ids d epilogue Checked;unfold gpe_source_checkb in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[_ Nonempty] _] _] _] _].
  destruct epilogue;[discriminate|intros E;discriminate E].
Qed.
