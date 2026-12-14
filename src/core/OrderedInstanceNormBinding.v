(** Bind the retained row's input and result to the checked normalization
    stages. The four intermediate views are private to those stages. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import RowNormSource StridedReductionLeaf.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Framework Require Import SourcePipeline SourceApi.
From Kcert.Core Require Import WgmmaRnaGroupNormSource NativeKernelModule
  WgmmaOrderedRowPlan WgmmaStridedReductionFusion WgmmaDirectRneGemm WgmmaWidePointwiseFusion.
From Kcert.Emit Require Import NormalizedPrinter RowNormCompositePrinter WgmmaWideGemmPrinter.
Import ListNotations.
Local Open Scope nat_scope.

Definition rin_tiles := 32.

Record rin_geometry := {
  rin_capacity:nat;
  rin_steps:nat
}.
Definition rin_columns geometry := rnp_width (rin_steps geometry).
Definition rin_matrix_words geometry := rin_capacity geometry*rin_columns geometry.
Definition rin_partial_words geometry := rin_capacity geometry*rnp_workers.
Definition rin_epsilon_word := 925353388%Z.

Record rin_binding := {
  rin_bound_geometry:rin_geometry;
  rin_matrix:nat;
  rin_bias:nat;
  rin_side:nat;
  rin_result:nat;
  rin_scratch:list nat;
  rin_row_count:source_pipeline_argument;
  rin_variance_count:source_pipeline_argument;
  rin_mean_tiles:source_pipeline_argument;
  rin_variance_tiles:source_pipeline_argument;
  rin_word_count:source_pipeline_argument
}.

Definition rin_origin target (component:source_pipeline_component target) :=
  source_api_native_origin target (pipeline_session _ component).
Definition rin_body target component := subgroup_origin_body (rin_origin target component).
Definition rin_view target component name words :=
  orp_stage_view (subgroup_origin_parameters (rin_origin target component)) (pipeline_arguments _ component) name words.
Definition rin_bound target component name :=
  orp_stage_rows (subgroup_origin_parameters (rin_origin target component)) (pipeline_arguments _ component) name.

Definition rin_geometry_of rows columns :=
  let steps:=columns/rnp_workers in
  if (0<?rows) && (2<=?steps) && (steps<=?rnp_max_steps) && Nat.eqb columns (rnp_width steps) &&
     (Z.of_nat rows*Z.of_nat columns<?2147483648)%Z
  then Some {|rin_capacity:=rows;rin_steps:=steps|} else None.

Lemma rin_geometry_of_sound : forall rows columns geometry,
  rin_geometry_of rows columns=Some geometry ->
  rin_capacity geometry=rows /\ rin_columns geometry=columns /\
  2<=rin_steps geometry<=rnp_max_steps /\
  0<rows /\ (Z.of_nat rows * Z.of_nat columns < 2147483648)%Z.
Proof.
  intros rows columns geometry Selected. unfold rin_geometry_of in Selected.
  destruct (_ && _)%bool eqn:Checked;[|discriminate].
  injection Selected as <-.
  rewrite !andb_true_iff in Checked.
  destruct Checked as [[[[Rows Min] Max] Width] Limit].
  apply Nat.ltb_lt in Rows. apply Nat.leb_le in Min,Max.
  apply Nat.eqb_eq in Width. apply Z.ltb_lt in Limit.
  cbn [rin_capacity rin_columns rin_steps]. intuition.
Qed.

Definition rin_extent target component name :=
  let parameters:=subgroup_origin_parameters (rin_origin target component) in
  match wf_parameter_position parameters name with
  | Some position=>gfw_parameter_extent parameters position
  | None=>None end.

(** The first packet's input and partial-result extents propose a geometry.
    All five decoded source stages and their byte extents validate it below. *)
Definition rin_geometry_hint target mean_partial :=
  match wf_describe (rin_body target mean_partial) with
  | Some syntax=>match wf_body syntax with
    | _::_::LoadInstruction _ input [_]::_=>
      match rin_extent target mean_partial (wf_view syntax),rin_extent target mean_partial input with
      | Some partial,Some matrix=>
        let rows:=partial/rnp_workers in rin_geometry_of rows (matrix/rows)
      | _,_=>None end
    | _=>None end
  | None=>None end.

Definition rin_partial_views geometry target component syntax matrix bias extra extra_words :=
  normalized_options (map (fun '(name,words)=>rin_view target component name words)
    ([(matrix,rin_matrix_words geometry);(bias,rin_columns geometry);(wf_view syntax,rin_partial_words geometry)]++
     combine extra extra_words)).
Definition rin_final_views geometry target component (stage:rn_final_stage) :=
  normalized_options [rin_view target component (rn_final_input stage) (rin_partial_words geometry);
    rin_view target component (wf_view (rn_final_syntax stage)) (rin_capacity geometry)].
Definition rin_output_views geometry target component (stage:rn_output_stage) :=
  let matrix_words:=rin_matrix_words geometry in let rows:=rin_capacity geometry in
  normalized_options [rin_view target component (rn_output_matrix stage) matrix_words;
    rin_view target component (rn_output_bias stage) (rin_columns geometry);
    rin_view target component (rn_output_mean stage) rows;
    rin_view target component (rn_output_denom stage) rows;
    rin_view target component (rn_output_residual stage) matrix_words;
    rin_view target component (sl_view (rn_output_loop stage)) matrix_words].

Definition rin_link geometry target mean_p mean variance_p variance output leaf bias var mean_final var_final out :=
  let partial:=sr_syntax leaf in let var_partial:=rn_variance_syntax var in
  match rin_partial_views geometry target mean_p partial (sr_input leaf) bias [] [],
    rin_partial_views geometry target variance_p var_partial (rn_variance_input var) (rn_variance_bias var)
      [rn_variance_mean var] [rin_capacity geometry],
    rin_final_views geometry target mean mean_final,rin_final_views geometry target variance var_final,
    rin_output_views geometry target output out,
    rin_bound target mean_p (wf_rows partial),rin_bound target variance_p (wf_rows var_partial),
    rin_bound target mean (wf_rows (rn_final_syntax mean_final)),
    rin_bound target variance (wf_rows (rn_final_syntax var_final)),rin_bound target output (sl_upper (rn_output_loop out)) with
  | Some [matrix;linear_bias;expanded_mean],Some [var_matrix;var_bias;expanded_var;center],Some [mean_input;mean_result],
    Some [var_input;denominator],Some [out_matrix;out_bias;out_mean;out_denom;residual;result],
    Some rows,Some var_rows,Some mean_tiles,Some var_tiles,Some words=>
    if Nat.eqb matrix var_matrix && Nat.eqb matrix out_matrix && Nat.eqb linear_bias var_bias && Nat.eqb linear_bias out_bias &&
       Nat.eqb expanded_mean mean_input && Nat.eqb center mean_result && Nat.eqb center out_mean &&
       Nat.eqb expanded_var var_input && Nat.eqb denominator out_denom &&
       normalized_distinct_naturalsb [matrix;linear_bias;residual;result;expanded_mean;center;expanded_var;denominator]
    then Some {|rin_bound_geometry:=geometry;rin_matrix:=matrix;rin_bias:=linear_bias;rin_side:=residual;rin_result:=result;
      rin_scratch:=[expanded_mean;center;expanded_var;denominator];rin_row_count:=rows;rin_variance_count:=var_rows;
      rin_mean_tiles:=mean_tiles;rin_variance_tiles:=var_tiles;rin_word_count:=words|}
    else None
  | _,_,_,_,_,_,_,_,_,_=>None end.

Definition rin_bind target (components:list (source_pipeline_component target)) :=
  match components with
  | [mean_p;mean;variance_p;variance;output]=>
    match rin_geometry_hint target mean_p with
    | Some geometry=>
      let steps:=rin_steps geometry in let columns:=rin_columns geometry in
      let count:=rnp_count_word steps in
      match rn_mean_source columns rnp_workers steps (rin_body target mean_p),
        rn_variance_source rnp_workers steps (rin_body target variance_p),
        rn_final_source RNMean rnp_workers rin_tiles count rin_epsilon_word (rin_body target mean),
        rn_final_source RNDenominator rnp_workers rin_tiles count rin_epsilon_word (rin_body target variance),
        rn_output_source columns (rin_body target output) with
      | Some (leaf,bias),Some var,Some mean_final,Some var_final,Some out=>
        rin_link geometry target mean_p mean variance_p variance output leaf bias var mean_final var_final out
      | _,_,_,_,_=>None end
    | None=>None end
  | _=>None end.

Lemma rin_bound_source_stages : forall target mean_p mean var_p variance output binding,
  rin_bind target [mean_p;mean;var_p;variance;output]=Some binding ->
  exists geometry leaf bias var mean_final var_final out,
  rin_geometry_hint target mean_p=Some geometry /\
  rn_mean_source (rin_columns geometry) rnp_workers (rin_steps geometry) (rin_body target mean_p)=Some (leaf,bias) /\
  rn_variance_source rnp_workers (rin_steps geometry) (rin_body target var_p)=Some var /\
  rn_final_source RNMean rnp_workers rin_tiles (rnp_count_word (rin_steps geometry)) rin_epsilon_word
    (rin_body target mean)=Some mean_final /\
  rn_final_source RNDenominator rnp_workers rin_tiles (rnp_count_word (rin_steps geometry)) rin_epsilon_word
    (rin_body target variance)=Some var_final /\
  rn_output_source (rin_columns geometry) (rin_body target output)=Some out /\
  rin_link geometry target mean_p mean var_p variance output leaf bias var mean_final var_final out=Some binding.
Proof.
  intros target mean_p mean var_p variance output binding Bound. unfold rin_bind in Bound.
  destruct (rin_geometry_hint _ _) as [geometry|] eqn:Geometry;[|discriminate].
  destruct (rn_mean_source _ _ _ _) as [[leaf bias]|] eqn:MeanPackets;[|discriminate].
  destruct (rn_variance_source _ _ _) as [var|] eqn:VariancePackets;[|discriminate].
  destruct (rn_final_source RNMean _ _ _ _ _) as [mean_final|] eqn:Mean;[|discriminate].
  destruct (rn_final_source RNDenominator _ _ _ _ _) as [var_final|] eqn:Variance;[|discriminate].
  destruct (rn_output_source _ _) as [out|] eqn:Result;[|discriminate].
  exists geometry,leaf,bias,var,mean_final,var_final,out. repeat split;try reflexivity;assumption.
Qed.

Definition rin_activeb geometry rows variance_rows mean_tiles variance_tiles words :=
  let tile_rows:=(Z.of_nat rin_tiles*mean_tiles)%Z in
  (0<=?rows)%Z && (rows<=?Z.of_nat (rin_capacity geometry))%Z && Z.eqb rows variance_rows &&
  Z.eqb mean_tiles variance_tiles && (rows<=?tile_rows)%Z && (tile_rows<?rows+Z.of_nat rin_tiles)%Z &&
  Z.eqb words (rows*Z.of_nat (rin_columns geometry))%Z.

Definition rin_io binding := [rin_matrix binding;rin_bias binding;rin_side binding;rin_result binding].
Definition rin_views binding := (rin_io binding++rin_scratch binding)%list.
Definition rin_view_lengths binding :=
  let geometry:=rin_bound_geometry binding in
  let matrix:=rin_matrix_words geometry in let partial:=rin_partial_words geometry in
  let rows:=rin_capacity geometry in
  [matrix;rin_columns geometry;matrix;matrix;partial;rows;partial;rows].
Definition rin_caller_check target binding (retained:list (source_pipeline_component target)) values entries :=
  match wgn_bound_index values (rin_row_count binding),wgn_bound_index values (rin_variance_count binding),
    wgn_bound_index values (rin_mean_tiles binding),wgn_bound_index values (rin_variance_tiles binding),
    wgn_bound_index values (rin_word_count binding),
    wgn_pointer_ranges entries values (rin_views binding) (rin_view_lengths binding) with
  | Some rows,Some var_rows,Some mean_tiles,Some var_tiles,Some words,Some ranges=>
    rin_activeb (rin_bound_geometry binding) rows var_rows mean_tiles var_tiles words && wgn_ranges_disjoint ranges &&
    forallb (fun stage=>forallb (fun argument=>
      forallb (fun scratch=>gr_dead_binding values entries scratch argument) (rin_scratch binding))
      (pipeline_arguments _ stage)) retained
  | _,_,_,_,_,_=>false end.

Definition rin_arguments binding := (map PipelineArgument (rin_io binding)++[rin_row_count binding])%list.
Definition rin_rows binding := rin_capacity (rin_bound_geometry binding).
Definition rin_native binding :=
  let rows:=rin_rows binding in let steps:=rin_steps (rin_bound_geometry binding) in
  wgn_native_module rnp_entry (rnp_arguments rows steps) rows rnp_workers "" (snd (rnc_labelled_body rows steps)).

Definition rin_product_geometry product norm :=
  let geometry:=wwp_shape (drg_wide product) in
  Nat.eqb (drg_c product) (rin_matrix norm) &&
  Nat.eqb (gt_rows_cap geometry) (rin_rows norm) &&
  Nat.eqb (gt_columns geometry) (rin_columns (rin_bound_geometry norm)).

Definition rin_direct_bind target (producer:source_pipeline_component target) suffix powers normals grid :=
  match drg_bind target producer powers normals grid,rin_bind target suffix with
  | Some product,Some norm=>if rin_product_geometry product norm then Some (product,norm) else None
  | _,_=>None end.

Definition rin_direct_caller_check target (producer:source_pipeline_component target) product norm values entries :=
  drg_caller_check product values entries && rin_caller_check target norm [producer] values entries &&
  match wgn_bound_index values (drg_rows product),wgn_bound_index values (rin_row_count norm),
        wgn_view_bytes entries values (drg_a product) (Z.to_nat (wwp_a_extent (drg_wide product))),
        wgn_view_bytes entries values (drg_b product) (Z.to_nat (wwp_b_extent (drg_wide product))),
        wgn_view_bytes entries values (rin_result norm) (rin_matrix_words (rin_bound_geometry norm)) with
  | Some generated,Some consumed,Some a,Some b,Some out=>
    Z.eqb generated consumed && wgn_ranges_separate out a && wgn_ranges_separate out b
  | _,_,_,_,_=>false end.

Theorem rin_direct_source_compatibility : forall target producer suffix powers normals grid product norm,
  rin_direct_bind target producer suffix powers normals grid=Some (product,norm) ->
  drg_bind target producer powers normals grid=Some product /\ rin_bind target suffix=Some norm /\
  drg_c product=rin_matrix norm /\ gt_rows_cap (wwp_shape (drg_wide product))=rin_rows norm /\
  gt_columns (wwp_shape (drg_wide product))=rin_columns (rin_bound_geometry norm).
Proof.
  intros target producer suffix powers normals grid product norm Bound. unfold rin_direct_bind in Bound.
  destruct (drg_bind _ _ _ _ _) as [selected|];[|discriminate].
  destruct (rin_bind _ _) as [normalization|];[|discriminate].
  destruct (rin_product_geometry selected normalization) eqn:Geometry;[|discriminate].
  injection Bound as <- <-. unfold rin_product_geometry in Geometry.
  repeat rewrite andb_true_iff in Geometry. destruct Geometry as [[Intermediate Rows] Columns].
  apply Nat.eqb_eq in Intermediate,Rows,Columns. intuition.
Qed.

Theorem rin_direct_caller_compatibility : forall target producer product norm values entries,
  rin_direct_caller_check target producer product norm values entries=true ->
  drg_caller_check product values entries=true /\ rin_caller_check target norm [producer] values entries=true /\
  (exists rows,wgn_bound_index values (drg_rows product)=Some rows /\
    wgn_bound_index values (rin_row_count norm)=Some rows) /\
  exists a b out,
    wgn_view_bytes entries values (drg_a product) (Z.to_nat (wwp_a_extent (drg_wide product)))=Some a /\
    wgn_view_bytes entries values (drg_b product) (Z.to_nat (wwp_b_extent (drg_wide product)))=Some b /\
    wgn_view_bytes entries values (rin_result norm) (rin_matrix_words (rin_bound_geometry norm))=Some out /\
    wgn_ranges_separate out a=true /\ wgn_ranges_separate out b=true.
Proof.
  intros target producer product norm values entries Checked. unfold rin_direct_caller_check in Checked.
  rewrite !andb_true_iff in Checked. destruct Checked as [[Gemm Tail] Compose].
  destruct (wgn_bound_index values (drg_rows product)) as [provided|];[|discriminate].
  destruct (wgn_bound_index values (rin_row_count norm)) as [needed|];[|discriminate].
  destruct (wgn_view_bytes entries values (drg_a product) _) as [a|];[|discriminate].
  destruct (wgn_view_bytes entries values (drg_b product) _) as [b|];[|discriminate].
  destruct (wgn_view_bytes entries values (rin_result norm) _) as [out|];[|discriminate].
  rewrite !andb_true_iff in Compose. destruct Compose as [[Rows A] B].
  apply Z.eqb_eq in Rows. subst needed.
  split;[exact Gemm|]. split;[exact Tail|]. split;[exists provided;auto|].
  exists a,b,out. auto 6.
Qed.

Lemma rin_caller_activity : forall target binding retained values entries,
  rin_caller_check target binding retained values entries=true ->
  exists rows tiles,
  wgn_bound_index values (rin_row_count binding)=Some rows /\
  wgn_bound_index values (rin_variance_count binding)=Some rows /\
  wgn_bound_index values (rin_mean_tiles binding)=Some tiles /\
  wgn_bound_index values (rin_variance_tiles binding)=Some tiles /\
  wgn_bound_index values (rin_word_count binding)=Some (rows*Z.of_nat (rin_columns (rin_bound_geometry binding)))%Z /\
  (0<=rows<=Z.of_nat (rin_rows binding) /\ rows<=Z.of_nat rin_tiles*tiles<rows+Z.of_nat rin_tiles)%Z.
Proof.
  intros target binding retained values entries Checked. unfold rin_caller_check in Checked.
  destruct (wgn_bound_index values (rin_row_count binding)) as [rows|] eqn:Rows;[|discriminate].
  destruct (wgn_bound_index values (rin_variance_count binding)) as [variance_rows|] eqn:VarRows;[|discriminate].
  destruct (wgn_bound_index values (rin_mean_tiles binding)) as [tiles|] eqn:Tiles;[|discriminate].
  destruct (wgn_bound_index values (rin_variance_tiles binding)) as [var_tiles|] eqn:VarTiles;[|discriminate].
  destruct (wgn_bound_index values (rin_word_count binding)) as [words|] eqn:Words;[|discriminate].
  destruct (wgn_pointer_ranges _ _ _ _);[|discriminate].
  repeat rewrite andb_true_iff in Checked. destruct Checked as [[Activity _] _].
  unfold rin_activeb in Activity. repeat rewrite andb_true_iff in Activity.
  destruct Activity as [[[[[[Lower Upper] RowsEqual] TilesEqual] Coverage] Bounds] WordCount].
  apply Z.eqb_eq in RowsEqual,TilesEqual,WordCount.
  apply Z.leb_le in Lower,Upper,Coverage. apply Z.ltb_lt in Bounds.
  subst variance_rows var_tiles words. exists rows,tiles. intuition.
Qed.

Lemma rin_caller_disjoint_and_private : forall target binding retained values entries,
  rin_caller_check target binding retained values entries=true ->
  (exists ranges,wgn_pointer_ranges entries values (rin_views binding) (rin_view_lengths binding)=Some ranges /\
    wgn_ranges_disjoint ranges=true) /\
  forall stage argument scratch,In stage retained -> In argument (pipeline_arguments _ stage) ->
    In scratch (rin_scratch binding) -> gr_dead_binding values entries scratch argument=true.
Proof.
  intros target binding retained values entries Checked. unfold rin_caller_check in Checked.
  repeat match type of Checked with context[wgn_bound_index ?values ?name] =>
    destruct (wgn_bound_index values name);[|discriminate] end.
  destruct (wgn_pointer_ranges _ _ _ _) as [ranges|] eqn:Ranges;[|discriminate].
  repeat rewrite andb_true_iff in Checked. destruct Checked as [[_ Disjoint] Private].
  split;[exists ranges;auto|]. intros stage argument scratch Stages Arguments Scratch.
  rewrite forallb_forall in Private. specialize (Private stage Stages).
  rewrite forallb_forall in Private. specialize (Private argument Arguments).
  apply forallb_forall with (x:=scratch) in Private;[exact Private|exact Scratch].
Qed.

From Kcert.Analyses.ordered_gemm Require Import RowNormRetention.
From Kcert.Spec.numerics Require Import PolicyOperations.

Lemma rin_active_row_has_final_statistic : forall rows tiles row,
  (rows<=Z.of_nat rin_tiles*tiles)%Z -> (Z.of_nat row<rows)%Z ->
  (Z.of_nat (row/rin_tiles)<tiles)%Z /\ row mod rin_tiles<rin_tiles /\
  row=(row/rin_tiles)*rin_tiles+row mod rin_tiles.
Proof.
  intros rows tiles row Covered Live.
  assert (Packed:(Z.of_nat row<tiles*Z.of_nat rin_tiles)%Z) by nia.
  assert (Nonnegative:(0<=tiles)%Z) by nia.
  rewrite <- (Z2Nat.id tiles Nonnegative) in Packed at 1.
  rewrite <- Nat2Z.inj_mul in Packed. apply Nat2Z.inj_lt in Packed.
  assert (Complete:row/rin_tiles<Z.to_nat tiles) by (apply Nat.Div0.div_lt_upper_bound;nia).
  split.
  - rewrite <- (Z2Nat.id tiles Nonnegative). now apply Nat2Z.inj_lt.
  - split;[apply Nat.mod_upper_bound;unfold rin_tiles;lia|].
    rewrite Nat.mul_comm. apply Nat.div_mod_eq.
Qed.

Definition rin_source_word steps (matrix bias side:nat->Z) row column :=
  let columns:=rnp_width steps in
  let input:=fun elem=>policy_add (matrix (row*columns+elem)) (bias elem) in
  let output:=rn_staged_words (rnp_count_word steps) rin_epsilon_word rnp_workers steps input column in
  let y:=side (row*columns+column) in
  policy_multiply (policy_add output y) y.
Definition rin_retained_word steps (matrix bias side:nat->Z) row column :=
  let columns:=rnp_width steps in
  let input:=fun elem=>policy_add (matrix (row*columns+elem)) (bias elem) in
  let local:=rn_cache rnp_workers steps input in
  let output:=rn_retained_words (rnp_count_word steps) rin_epsilon_word rnp_workers local column in
  let y:=side (row*columns+column) in
  policy_multiply (policy_add output y) y.

Theorem rin_retained_word_matches_source : forall steps matrix bias side row column,
  column<rnp_width steps ->
  rin_retained_word steps matrix bias side row column=rin_source_word steps matrix bias side row column.
Proof.
  intros steps matrix bias side row column Column. unfold rin_retained_word,rin_source_word.
  rewrite rn_retained_words_match_staged;[reflexivity|unfold rnp_workers;lia|].
  unfold rnp_width in Column. now rewrite Nat.mul_comm.
Qed.

Definition rin_store_index steps row worker step := row*rnp_width steps+rn_column rnp_workers worker step.
Definition rin_active_writer rows steps index (owner:nat*nat*nat) :=
  let '(row,worker,step):=owner in
  row<rows /\ worker<rnp_workers /\ step<steps /\ index=rin_store_index steps row worker step.

Lemma rin_writer_coordinates : forall steps row worker step,
  worker<rnp_workers -> step<steps ->
  let index:=rin_store_index steps row worker step in
  index/rnp_width steps=row /\ index mod rnp_width steps=rn_column rnp_workers worker step.
Proof.
  intros steps row worker step Worker Step index.
  pose proof (rn_column_bounds _ _ _ _ Worker Step) as Column.
  change (rn_column rnp_workers worker step < steps*rnp_workers) in Column.
  rewrite (Nat.mul_comm steps rnp_workers) in Column.
  destruct (rn_column_decode (rnp_width steps) (rn_column rnp_workers worker step) row Column) as [A B].
  unfold index,rin_store_index. exact (conj B A).
Qed.

Theorem rin_each_active_word_has_one_writer : forall rows steps index,
  index<rows*rnp_width steps -> exists! owner,rin_active_writer rows steps index owner.
Proof.
  intros rows steps index Active.
  assert (Row:index/rnp_width steps<rows) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (Column:index mod rnp_width steps<steps*rnp_workers).
  { rewrite (Nat.mul_comm steps rnp_workers).
    change (index mod rnp_width steps<rnp_width steps). apply Nat.mod_upper_bound. nia. }
  assert (Positive:0<rnp_workers) by (unfold rnp_workers;lia).
  destruct (rn_column_owned _ _ _ Positive Column) as [[worker step] [Owner Unique]].
  destruct Owner as [Worker [Step Cell]].
  exists (index/rnp_width steps,worker,step). split.
  - cbn [rin_active_writer]. repeat split;try assumption.
    unfold rin_store_index. rewrite <- Cell, Nat.mul_comm. apply Nat.div_mod_eq.
  - intros [[row lane] nth] [Live [Lane [Nth Destination]]].
    destruct (rin_writer_coordinates steps row lane nth Lane Nth) as [R C].
    rewrite <- Destination in R,C.
    assert (Same:(worker,step)=(lane,nth)) by (apply Unique;auto).
    injection Same as <- <-. now rewrite R.
Qed.

Lemma rin_inactive_words_have_no_writer : forall rows steps index owner,
  rows*rnp_width steps<=index -> ~rin_active_writer rows steps index owner.
Proof.
  intros rows steps index [[row worker] step] Inactive [Row [Worker [Step Address]]].
  pose proof (rn_column_bounds _ _ _ _ Worker Step) as Column.
  rewrite (Nat.mul_comm steps rnp_workers) in Column.
  change (rn_column rnp_workers worker step<rnp_width steps) in Column.
  unfold rin_store_index in Address. nia.
Qed.

Lemma rin_shared_slots : forall worker,
  worker<rnp_workers ->
  4*worker+4<=4*rnp_workers /\ 4*rnp_workers+4<=4*(rnp_workers+1) /\
  4*(rnp_workers+1)+4<=rnp_shared_bytes.
Proof. unfold rnp_shared_bytes. intros; lia. Qed.
