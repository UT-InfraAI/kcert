(** Source-bound direct RNE producer with the original GEMM output.
    Ordinary downstream stages can consume that same view unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmRecipe.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Core Require Import WgmmaTmaRnePointwise WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource WgmmaOrderedRowPlan.
From Kcert.Emit Require Import WgmmaRnaDirectPrinter.
From Kcert.Emit Require Import WgmmaWideGemmPrinter.
Import ListNotations.

Record drg_plan := {
  drg_wide:ww_print_plan;
  drg_a:nat;
  drg_b:nat;
  drg_c:nat;
  drg_rows:source_pipeline_argument;
  drg_depth:source_pipeline_argument
}.

Definition drg_link (bindings:list source_pipeline_argument) wide :=
  match wgn_pointer_arg bindings (wwp_a_position wide),wgn_pointer_arg bindings (wwp_b_position wide),
        wgn_pointer_arg bindings (wwp_c_position wide),nth_error bindings (wwp_rows_position wide),
        nth_error bindings (wwp_count_position wide) with
  | Some a,Some b,Some c,Some rows,Some depth=>
    Some {|drg_wide:=wide;drg_a:=a;drg_b:=b;drg_c:=c;drg_rows:=rows;drg_depth:=depth|}
  | _,_,_,_,_=>None end.

Definition drg_bind_planned target (component:source_pipeline_component target) powers normals
    (planned:option (ww_print_plan*gm_recipe)) :=
  match planned with
  | Some (wide,_) =>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then drg_link (pipeline_arguments _ component) wide else None
  | None=>None end.

Definition drg_bind target component powers normals grid :=
  drg_bind_planned target component powers normals (gfr_pipeline_plan target component grid).

Definition drg_bind_half target component powers normals grid :=
  drg_bind_planned target component powers normals (gfr_pipeline_plan_for target component grid true).

Definition drg_activity shape rows depth :=
  (0<=?rows)%Z && (rows<=?tc_fast_z (gt_rows_cap shape))%Z &&
  (Z.eqb depth (tc_fast_z (gt_pitch shape)) ||
   (Z.eqb rows 0 && (0<=?depth)%Z && (depth<=?tc_fast_z (gt_pitch shape))%Z)).

Definition drg_caller_check plan values entries :=
  let wide:=drg_wide plan in
  match wgn_bound_index values (drg_rows plan),wgn_bound_index values (drg_depth plan),
        wgn_view_bytes entries values (drg_a plan) (Z.to_nat (wwp_a_extent wide)),
        wgn_view_bytes entries values (drg_b plan) (Z.to_nat (wwp_b_extent wide)),
        wgn_view_bytes entries values (drg_c plan) (Z.to_nat (wwp_c_extent wide)) with
  | Some rows,Some depth,Some a,Some b,Some c=>
    drg_activity (wwp_shape wide) rows depth &&
    wgn_ranges_separate c a && wgn_ranges_separate c b
  | _,_,_,_,_=>false end.

Definition drg_arguments plan :=
  [PipelineArgument (drg_a plan);PipelineArgument (drg_b plan);PipelineArgument (drg_c plan);
   drg_rows plan;drg_depth plan].
Definition drg_maps plan := orp_wide_maps (drg_wide plan).
Definition drg_maps_with_store plan := orp_wide_maps_with_store (drg_wide plan).
Definition drg_maps_six_stage plan := orp_wide_maps_six_stage (drg_wide plan).

Lemma drg_link_sound : forall bindings wide plan,
  drg_link bindings wide=Some plan ->
  drg_wide plan=wide /\ wgn_pointer_arg bindings (wwp_c_position wide)=Some (drg_c plan).
Proof.
  intros bindings wide plan Link;unfold drg_link in Link.
  repeat match type of Link with
    | context[wgn_pointer_arg ?args ?position]=>destruct (wgn_pointer_arg args position) eqn:?;[|discriminate]
    | context[nth_error ?args ?position]=>destruct (nth_error args position);[|discriminate]
    end.
  now injection Link as <-.
Qed.

Theorem drg_bound_gemm_source : forall target component powers normals grid plan,
  drg_bind target component powers normals grid=Some plan ->
  (exists recipe,gfr_pipeline_plan target component grid=Some (drg_wide plan,recipe)) /\
  gfr_has_domain powers normals (wwp_a_position (drg_wide plan))=true /\
  gfr_has_domain powers normals (wwp_b_position (drg_wide plan))=true /\
  wgn_pointer_arg (pipeline_arguments _ component) (wwp_c_position (drg_wide plan))=Some (drg_c plan).
Proof.
  intros target component powers normals grid plan Bind;unfold drg_bind,drg_bind_planned in Bind.
  destruct (gfr_pipeline_plan target component grid) as [[wide recipe]|] eqn:Gemm;[|discriminate].
  destruct (_ && _) eqn:Powers;[|discriminate]. apply andb_true_iff in Powers as [A B].
  destruct (drg_link_sound _ _ _ Bind) as [Wide C].
  rewrite Wide. split;[exists recipe;reflexivity|]. auto.
Qed.

(** Direct publication of a source GEMM with an in-loop epilogue. The same
    [ge_check_recipe] used by ordered FP32 tiles supplies the exact FP32
    instructions and their operand coordinates. Only the dot is replaced by
    the TF32 RNE contraction. Read-only views follow the five GEMM arguments. *)
From Stdlib Require Import Strings.String Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes StructuredIR.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate.
From Kcert.Framework Require Import SourceApi SourcePass.
From Kcert.Core Require Import MixedSourcePipeline NativeKernelModule.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import ContractBoundsPrinter NormalizedPrinter Tf32ConvPlan WgmmaTf32GemmPrinter OrderedGemmEpilogueText.
Open Scope string_scope.
Local Open Scope nat_scope.

Record drg_epilogue_plan := {
  dre_gemm:drg_plan; dre_recipe:ge_recipe; dre_reads:list gfw_view
}.

Fixpoint dre_link_views bindings (positions:list (nat*nat)) (extents:list (nat*Z)) : option (list gfw_view) :=
  match positions,extents with
  | [],[]=>Some []
  | (id,pos)::ps,(view,extent)::vs=>
    match wgn_pointer_arg bindings pos,dre_link_views bindings ps vs with
    | Some bound,Some rest=>if Nat.eqb id view then
      Some ({|gfw_view_id:=id;gfw_view_argument:=bound;gfw_view_words:=Z.to_nat extent|}::rest)
      else None
    | _,_=>None end
  | _,_=>None end.

Definition dre_source_plan_for target (component:source_pipeline_component target) grid half depthb :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let params:=subgroup_origin_parameters original in let schema:=session_schema _ session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  if wp_pipeline_targetb target then
    match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
    | Some sites,Some function=>match ge_check_recipe function with
      | Some recipe=>
        match gfr_make_plan_checked original (tc_pipeline_bits target) (native_noalias_mask (map snd params) schema)
          sites function grid half depthb (Some (ger_gemm recipe)) with
        | Some (wide,_)=>let shape:=wwp_shape wide in
          match ge_view_extents function (gmr_syntax (ger_gemm recipe)) (tc_fast_z (gt_rows_cap shape))
              (tc_fast_z (gt_columns shape)) (ger_views recipe) (ger_epilogue recipe) with
          | Some views=>Some (wide,recipe,views) | None=>None end
        | None=>None end
      | None=>None end
    | _,_=>None end
  else None.

Definition dre_source_plan target component grid depthb :=
  dre_source_plan_for target component grid false depthb.

Definition dre_bind_at_depth_for target component powers normals grid half depthb :=
  match dre_source_plan_for target component grid half depthb with
  | Some (wide,recipe,extents)=>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then let args:=pipeline_arguments _ component in
      match drg_link args wide,dre_link_views args (ger_views recipe) extents with
      | Some base,Some reads=>Some {|dre_gemm:=base;dre_recipe:=recipe;dre_reads:=reads|}
      | _,_=>None end
    else None
  | None=>None end.

Definition dre_bind_at_depth target component powers normals grid depthb :=
  dre_bind_at_depth_for target component powers normals grid false depthb.

Definition dre_bind target component powers normals grid := dre_bind_at_depth target component powers normals grid gfr_depthb.
Definition dre_bind_half target component powers normals grid := dre_bind_at_depth_for target component powers normals grid true gfr_depthb.

Theorem dre_bound_source : forall target component powers normals grid depthb plan,
  dre_bind_at_depth target component powers normals grid depthb=Some plan ->
  exists extents, dre_source_plan target component grid depthb=Some (drg_wide (dre_gemm plan),dre_recipe plan,extents) /\
    dre_link_views (pipeline_arguments _ component) (ger_views (dre_recipe plan)) extents=Some (dre_reads plan) /\
    gfr_has_domain powers normals (wwp_a_position (drg_wide (dre_gemm plan)))=true /\
    gfr_has_domain powers normals (wwp_b_position (drg_wide (dre_gemm plan)))=true.
Proof.
  intros * Bind;unfold dre_bind_at_depth, dre_bind_at_depth_for in Bind;unfold dre_source_plan.
  destruct (dre_source_plan_for target component grid false depthb) as [[[wide recipe] extents]|] eqn:Source;[|discriminate].
  destruct (_ && _) eqn:Domains;[|discriminate]. apply andb_true_iff in Domains as [A B].
  destruct (drg_link _ wide) as [base|] eqn:Base;[|discriminate].
  destruct (dre_link_views _ _ _) as [reads|] eqn:Views;[|discriminate].
  injection Bind as <-;simpl. destruct (drg_link_sound _ _ _ Base) as [Eq _].
  rewrite Eq. exists extents. auto.
Qed.

Definition dre_caller_check plan values entries :=
  let base:=dre_gemm plan in
  drg_caller_check base values entries &&
  match wgn_view_bytes entries values (drg_c base) (Z.to_nat (wwp_c_extent (drg_wide base))),
        wgn_pointer_ranges entries values (map gfw_view_argument (dre_reads plan)) (map gfw_view_words (dre_reads plan)) with
  | Some out,Some reads=>forallb (wgn_ranges_separate out) reads
  | _,_=>false end.

Definition dre_arguments plan := (drg_arguments (dre_gemm plan)++
  map (fun view=>PipelineArgument (gfw_view_argument view)) (dre_reads plan))%list.

Definition dre_publication first_view plan tag acc row column index :=
  let recipe:=dre_recipe plan in let syntax:=gmr_syntax (ger_gemm recipe) in
  let ops:=ger_epilogue recipe in let outputs:=ge_output_indices ops in
  let name:=fun id=>
    if Nat.eqb id (nth 0 (wf_results syntax) 0) then acc
    else if Nat.eqb id (wf_column syntax) then column
    else if Nat.eqb id (wf_row syntax) then row
    else if tc_wf_inb id outputs then index
    else if ge_literalb (wf_root syntax) id then ge_literal_name id
    else ww_name ("ep_"++tag++"_v"++wg_n id) in
  let views:=combine (dre_reads plan) (seq first_view (List.length (dre_reads plan))) in
  let lookup:=fun id=>find (fun item=>Nat.eqb id (gfw_view_id (fst item))) views in
  let view_name:=fun id=>match lookup id with Some (_,p)=>normalized_ssa p | None=>"" end in
  let ty:=fun id=>option_map (fun item=>gfw_view_type (fst item)) (lookup id) in
  match normalized_options (map (ge_print_instruction_with name view_name ty) ops),ge_tail_value ops with
  | Some lines,Some word=>Some (tc_join (List.concat lines),name word)
  | _,_=>None end.

Definition dre_software_prefix recipe :=
  if existsb (fun instr=>match instr with FloatingInstruction _ (FloatSoftwareUnary _) _=>true | _=>false end)
    (ger_epilogue recipe) then normalized_software_true_prefix else "".

Lemma dre_source_recipe : forall target component grid depthb wide recipe extents,
  dre_source_plan target component grid depthb=Some (wide,recipe,extents) ->
  exists function,
    normalized_single_function (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some function /\
    ge_check_recipe function=Some recipe /\
    ge_view_extents function (gmr_syntax (ger_gemm recipe)) (tc_fast_z (gt_rows_cap (wwp_shape wide)))
      (tc_fast_z (gt_columns (wwp_shape wide))) (ger_views recipe) (ger_epilogue recipe)=Some extents.
Proof.
  intros * Source;unfold dre_source_plan, dre_source_plan_for in Source.
  destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _);[|discriminate].
  destruct (normalized_single_function _) as [f|] eqn:Fn;[|discriminate].
  destruct (ge_check_recipe f) eqn:Recipe;[|discriminate].
  destruct (gfr_make_plan_checked _ _ _ _ _ _ _ _ _) as [[plan gm]|];[|discriminate].
  destruct (ge_view_extents _ _ _ _ _ _) eqn:Views;[|discriminate].
  injection Source as <- <- <-. exists f;auto.
Qed.
