(** Bind the training-state pipeline to a materialized dense GEMM output,
    the same channel parameters, and separate source-visible publications. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StaticTypes.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import ColumnBatchNormSource.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Core Require Import WgmmaStridedReductionFusion.
From Kcert.Core Require Import OrderedInstanceNormBinding WgmmaDirectRneGemm WgmmaRnaGroupNormSource.
From Kcert.Emit Require Import NormalizedPrinter WgmmaWideGemmPrinter.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Record cbn_arguments := {
  cbn_geometry : cbn_shape;
  cbn_matrix : nat;
  cbn_bias : nat;
  cbn_scale : option nat;
  cbn_mean_partial : nat;
  cbn_var_partial : nat;
  cbn_mean : nat;
  cbn_denominator_view : nat;
  cbn_gain : nat;
  cbn_offset : nat;
  cbn_state_mean : nat;
  cbn_state_variance : nat;
  cbn_updated_mean : nat;
  cbn_updated_variance : nat;
  cbn_output : nat;
  cbn_post : cbn_activation;
  cbn_part_a : source_pipeline_argument;
  cbn_final_a : source_pipeline_argument;
  cbn_part_b : source_pipeline_argument;
  cbn_final_b : source_pipeline_argument;
  cbn_activity : source_pipeline_argument
}.

Definition cbn_optional {A:Type} (values:option A) : list A :=
  match values with Some value=>[value] | None=>[] end.

Definition cbn_resolve_prefix shape target component prefix :=
  match rin_view target component (cbn_input_view prefix) (cbn_matrix_words shape),
    rin_view target component (cbn_bias_view prefix) (cbn_columns shape),
    normalized_options (map (fun view=>rin_view target component view (cbn_columns shape))
      (cbn_optional (cbn_scale_view prefix))) with
  | Some matrix,Some bias,Some scale=>Some ([matrix;bias]++scale,hd_error scale)%list
  | _,_,_=>None end.

Definition cbn_source_views sources lengths target component :=
  normalized_options (map (fun '(source,words)=>rin_view target component source words) (combine sources lengths)).

Definition cbn_link shape target leaf1 final1 leaf2 final2 output first finish second update out :=
  let '(mean_syntax,mean_input):=finish in
  let '(var_syntax,var_input,updates):=update in
  let mean_leaf:=cbn_leaf_source first in
  let variance_leaf:=cbn_leaf_source second in
  let output_loop:=cbn_affine_loop out in
  match cbn_resolve_prefix shape target leaf1 (cbn_leaf_prefix first),
    cbn_resolve_prefix shape target leaf2 (cbn_leaf_prefix second),
    cbn_resolve_prefix shape target output (cbn_affine_prefix out),
    rin_view target leaf1 (wf_view mean_leaf) (cbn_partial_words shape),
    rin_view target leaf2 (wf_view variance_leaf) (cbn_partial_words shape),
    normalized_options (map (fun view=>rin_view target leaf2 view (cbn_columns shape)) (cbn_optional (cbn_leaf_mean second))),
    cbn_source_views [mean_input;wf_view mean_syntax] [(cbn_partial_words shape);(cbn_columns shape)] target final1,
    cbn_source_views [var_input;cbn_finish_mean updates;wf_view var_syntax;cbn_old_mean updates;
      cbn_old_variance updates;cbn_new_mean updates;cbn_new_variance updates]
      [(cbn_partial_words shape);(cbn_columns shape);(cbn_columns shape);(cbn_columns shape);(cbn_columns shape);(cbn_columns shape);(cbn_columns shape)] target final2,
    cbn_source_views [cbn_affine_mean out;cbn_affine_radius out;cbn_affine_gain out;cbn_affine_offset out;sl_view output_loop]
      [(cbn_columns shape);(cbn_columns shape);(cbn_columns shape);(cbn_columns shape);(cbn_matrix_words shape)] target output,
    rin_bound target leaf1 (wf_rows mean_leaf),rin_bound target final1 (wf_rows mean_syntax),
    rin_bound target leaf2 (wf_rows variance_leaf),rin_bound target final2 (wf_rows var_syntax),
    rin_bound target output (sl_upper output_loop) with
  | Some (matrix::bias::scale,scale_view),Some (variance_prefix,_),Some (output_prefix,_),
    Some generated_mean,Some var_partial,Some [center],Some [mean_partial;mean],Some [var_source;var_center;radius;old_mu;old_v;new_mu;new_v],
    Some [affine_center;affine_denom;gain;offset;result],Some first_rows,Some second_rows,
    Some third_rows,Some fourth_rows,Some output_count=>
      if list_equalb Nat.eqb (matrix::bias::scale) variance_prefix &&
         list_equalb Nat.eqb (matrix::bias::scale) output_prefix &&
         Nat.eqb generated_mean mean_partial && Nat.eqb var_source var_partial &&
         Nat.eqb center mean && Nat.eqb var_center mean && Nat.eqb affine_center mean &&
         Nat.eqb affine_denom radius &&
         normalized_distinct_naturalsb ([matrix;bias]++scale++[generated_mean;var_partial;mean;radius;gain;offset;
           old_mu;old_v;new_mu;new_v;result])
      then Some {|cbn_geometry:=shape;cbn_matrix:=matrix;cbn_bias:=bias;cbn_scale:=scale_view;cbn_mean_partial:=generated_mean;
        cbn_var_partial:=var_partial;cbn_mean:=mean;cbn_denominator_view:=radius;
        cbn_gain:=gain;cbn_offset:=offset;cbn_state_mean:=old_mu;cbn_state_variance:=old_v;
        cbn_updated_mean:=new_mu;cbn_updated_variance:=new_v;cbn_output:=result;cbn_post:=cbn_affine_activation out;
        cbn_part_a:=first_rows;cbn_final_a:=second_rows;cbn_part_b:=third_rows;cbn_final_b:=fourth_rows;
        cbn_activity:=output_count|}
      else None
  | _,_,_,_,_,_,_,_,_,_,_,_,_,_=>None end.

Definition cbn_bind_shape target rows columns (components:list (source_pipeline_component target)) :=
  match cbn_shape_of rows columns,components with
  | Some shape,[leaf1;mean;leaf2;variance;output]=>
    match cbn_leaves_source columns (cbn_leaf_rows shape) false (rin_body target leaf1),
          cbn_mean_finish_source (cbn_finish_columns shape) (cbn_chunks shape) columns (cbn_count_word shape) (rin_body target mean),
          cbn_leaves_source columns (cbn_leaf_rows shape) true (rin_body target leaf2),
          cbn_update_source (cbn_finish_columns shape) (cbn_chunks shape) columns (cbn_count_word shape) (cbn_degrees_word shape)
            cbn_epsilon_word cbn_keep_word cbn_take_word (rin_body target variance),
          cbn_affine_source columns (rin_body target output) with
    | Some leaf,Some first,Some centered,Some second,Some apply=>
      cbn_link shape target leaf1 mean leaf2 variance output leaf first centered second apply
    | _,_,_,_,_=>None end
  | _,_=>None end.

Definition cbn_bind target components := cbn_bind_shape target 16384 4096 components.

Definition cbn_product_compatible (product:drg_plan) (norm:cbn_arguments) :=
  let shape:=wwp_shape (drg_wide product) in
  Nat.eqb (gt_rows_cap shape) 16384 && Nat.eqb (gt_columns shape) 4096 &&
  Nat.eqb (drg_c product) (cbn_matrix norm).
Definition cbn_direct_bind target (producer:source_pipeline_component target) suffix powers normals grid :=
  match drg_bind target producer powers normals grid,cbn_bind target suffix with
  | Some product,Some norm=>if cbn_product_compatible product norm then Some (product,norm) else None
  | _,_=>None end.

Definition cbn_buffer_views norm :=
  let shape:=cbn_geometry norm in
  [(cbn_matrix norm,cbn_matrix_words shape);(cbn_bias norm,cbn_columns shape)]++
  map (fun view=>(view,cbn_columns shape)) (cbn_optional (cbn_scale norm))++
  [(cbn_mean_partial norm,cbn_partial_words shape);(cbn_var_partial norm,cbn_partial_words shape);
   (cbn_mean norm,cbn_columns shape);(cbn_denominator_view norm,cbn_columns shape);
   (cbn_gain norm,cbn_columns shape);(cbn_offset norm,cbn_columns shape);
   (cbn_state_mean norm,cbn_columns shape);(cbn_state_variance norm,cbn_columns shape);
   (cbn_updated_mean norm,cbn_columns shape);(cbn_updated_variance norm,cbn_columns shape);
   (cbn_output norm,cbn_matrix_words shape)].

Definition cbn_tail_expectations norm :=
  let shape:=cbn_geometry norm in
  [(cbn_part_a norm,cbn_chunks shape);(cbn_final_a norm,cbn_final_chunks shape);
   (cbn_part_b norm,cbn_chunks shape);(cbn_final_b norm,cbn_final_chunks shape);(cbn_activity norm,cbn_matrix_words shape)].
Definition cbn_active_expectations product norm :=
  (drg_rows product,cbn_rows (cbn_geometry norm))::cbn_tail_expectations norm.

Definition cbn_activity_check product norm values :=
  forallb (fun '(binding,expected)=>match wgn_bound_index values binding with
    | Some actual=>Z.eqb actual (tc_fast_z expected)
    | None=>false end) (cbn_active_expectations product norm).

Definition cbn_direct_caller_check product norm values entries :=
  drg_caller_check product values entries && cbn_activity_check product norm values &&
  match wgn_pointer_ranges entries values (map fst (cbn_buffer_views norm)) (map snd (cbn_buffer_views norm)),
        wgn_view_bytes entries values (drg_a product) (Z.to_nat (wwp_a_extent (drg_wide product))),
        wgn_view_bytes entries values (drg_b product) (Z.to_nat (wwp_b_extent (drg_wide product))) with
  | Some ranges,Some a,Some b=>
    wgn_ranges_disjoint ranges &&
    forallb (fun range=>wgn_ranges_separate range a && wgn_ranges_separate range b) ranges
  | _,_,_=>false end.

Theorem cbn_caller_fixed_activity : forall product norm values entries binding extent,
  cbn_direct_caller_check product norm values entries=true ->
  In (binding,extent) (cbn_active_expectations product norm) ->
  wgn_bound_index values binding=Some (tc_fast_z extent).
Proof.
  intros product norm values entries binding extent Checked InBounds.
  unfold cbn_direct_caller_check in Checked.
  repeat rewrite andb_true_iff in Checked. destruct Checked as [[_ Activity] _].
  unfold cbn_activity_check in Activity.
  apply forallb_forall with (x:=(binding,extent)) in Activity;[|exact InBounds].
  destruct (wgn_bound_index values binding) as [word|];[|discriminate].
  now apply Z.eqb_eq in Activity;subst word.
Qed.

Theorem cbn_bound_product_and_suffix : forall target producer suffix powers normals grid product norm,
  cbn_direct_bind target producer suffix powers normals grid=Some (product,norm) ->
  drg_bind target producer powers normals grid=Some product /\
  cbn_bind target suffix=Some norm /\
  gt_rows_cap (wwp_shape (drg_wide product))=16384 /\
  gt_columns (wwp_shape (drg_wide product))=4096 /\
  drg_c product=cbn_matrix norm.
Proof.
  intros target producer suffix powers normals grid product norm Bound.
  unfold cbn_direct_bind in Bound.
  destruct (drg_bind _ _ _ _ _) as [p|] eqn:Product;[|discriminate].
  destruct (cbn_bind _ _) as [n|] eqn:Norm;[|discriminate].
  destruct (cbn_product_compatible p n) eqn:Compatible;[|discriminate].
  injection Bound as <- <-.
  unfold cbn_product_compatible in Compatible. repeat rewrite andb_true_iff in Compatible.
  destruct Compatible as [[Rows Cols] View]. repeat split;try reflexivity;now apply Nat.eqb_eq.
Qed.

Theorem cbn_caller_disjoint_ranges : forall product norm values entries,
  cbn_direct_caller_check product norm values entries=true ->
  exists ranges a b,
    wgn_pointer_ranges entries values (map fst (cbn_buffer_views norm)) (map snd (cbn_buffer_views norm))=Some ranges /\
    wgn_view_bytes entries values (drg_a product) (Z.to_nat (wwp_a_extent (drg_wide product)))=Some a /\
    wgn_view_bytes entries values (drg_b product) (Z.to_nat (wwp_b_extent (drg_wide product)))=Some b /\
    wgn_ranges_disjoint ranges=true /\
    forall range,In range ranges -> wgn_ranges_separate range a=true /\ wgn_ranges_separate range b=true.
Proof.
  intros product norm values entries Check. unfold cbn_direct_caller_check in Check.
  destruct (wgn_pointer_ranges _ _ _ _) as [ranges|];[|rewrite andb_false_r in Check;discriminate].
  destruct (wgn_view_bytes _ _ (drg_a product) _) as [a|];[|rewrite andb_false_r in Check;discriminate].
  destruct (wgn_view_bytes _ _ (drg_b product) _) as [b|];[|rewrite andb_false_r in Check;discriminate].
  repeat rewrite andb_true_iff in Check. destruct Check as [_ [Disjoint Separate]].
  exists ranges,a,b. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[exact Disjoint|].
  intros item Member. apply forallb_forall with (x:=item) in Separate;[|exact Member].
  now apply andb_true_iff in Separate.
Qed.

Definition cbn_scratch norm := [cbn_mean_partial norm;cbn_var_partial norm].
Definition cbn_io norm := [cbn_matrix norm;cbn_bias norm]++cbn_optional (cbn_scale norm)++
  [cbn_gain norm;cbn_offset norm;cbn_state_mean norm;cbn_state_variance norm;cbn_mean norm;
   cbn_denominator_view norm;cbn_updated_mean norm;cbn_updated_variance norm;cbn_output norm].
Definition cbn_tail_caller_check target norm (retained:list (source_pipeline_component target)) values entries :=
  forallb (fun '(binding,expected)=>match wgn_bound_index values binding with
    | Some actual=>Z.eqb actual (tc_fast_z expected)
    | None=>false end) (cbn_tail_expectations norm) &&
  match wgn_pointer_ranges entries values (map fst (cbn_buffer_views norm)) (map snd (cbn_buffer_views norm)) with
  | Some ranges=>wgn_ranges_disjoint ranges &&
    forallb (fun stage=>forallb (fun argument=>
      forallb (fun scratch=>gr_dead_binding values entries scratch argument) (cbn_scratch norm))
      (pipeline_arguments _ stage)) retained
  | None=>false end.

Definition cbn_launch_arguments norm := map PipelineArgument (cbn_io norm).

Theorem cbn_tail_caller_preserves_state_and_scratch : forall target norm retained values entries,
  cbn_tail_caller_check target norm retained values entries=true ->
  (forall binding extent,In (binding,extent) (cbn_tail_expectations norm) ->
   wgn_bound_index values binding=Some (tc_fast_z extent)) /\
  (exists ranges,
    wgn_pointer_ranges entries values (map fst (cbn_buffer_views norm)) (map snd (cbn_buffer_views norm))=Some ranges /\
    wgn_ranges_disjoint ranges=true) /\
  (forall stage argument scratch,In stage retained -> In argument (pipeline_arguments _ stage) ->
    In scratch (cbn_scratch norm) -> gr_dead_binding values entries scratch argument=true).
Proof.
  intros target norm retained values entries Checked. unfold cbn_tail_caller_check in Checked.
  apply andb_true_iff in Checked as [Activity Views].
  destruct (wgn_pointer_ranges _ _ _ _) as [ranges|] eqn:Ranges;[|discriminate].
  apply andb_true_iff in Views as [Disjoint Scratch].
  split.
  - intros binding extent Member. apply forallb_forall with (x:=(binding,extent)) in Activity;[|exact Member].
    destruct (wgn_bound_index values binding) as [actual|];[|discriminate]. now apply Z.eqb_eq in Activity;subst actual.
  - split;[exists ranges;auto|]. intros stage argument scratch Member Argument Part.
    rewrite forallb_forall in Scratch. specialize (Scratch stage Member).
    rewrite forallb_forall in Scratch. specialize (Scratch argument Argument).
    now apply forallb_forall with (x:=scratch) in Scratch.
Qed.

Theorem cbn_output_word_has_one_channel : forall columns row channel other_row other_channel,
  channel<columns -> other_channel<columns ->
  row*columns+channel=other_row*columns+other_channel -> row=other_row /\ channel=other_channel.
Proof.
  intros columns row channel other_row other_channel C D Address.
  assert (Positive:columns<>0) by lia.
  assert (Channels:channel=other_channel).
  { rewrite (Nat.add_comm (row*columns) channel),(Nat.add_comm (other_row*columns) other_channel) in Address.
    pose proof (f_equal (fun offset=>offset mod columns) Address) as Remainders.
    cbn beta in Remainders. rewrite !Nat.Div0.mod_add in Remainders.
    now rewrite (Nat.mod_small channel columns C),(Nat.mod_small other_channel columns D) in Remainders. }
  subst other_channel. split;[nia|reflexivity].
Qed.
