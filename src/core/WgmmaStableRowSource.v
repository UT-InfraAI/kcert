(** Source-bound stable row reduction over a materialized matrix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR FloatingSoftware.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource WgmmaTmaRnePointwise
  WgmmaStridedReductionFusion.
From Kcert.Emit Require Import WgmmaWideGemmPrinter.
Import ListNotations.
Local Open Scope nat_scope.

Record srb_fold := {
  srb_fold_output:nat;
  srb_fold_outer:source_pipeline_argument;
  srb_fold_term:stable_program;
  srb_fold_post:stable_program
}.

Definition srb_pointer params arguments id words :=
  match wf_parameter_position params id with
  | Some pos=>match gfw_parameter_extent params pos with
    | Some extent=>if Nat.eqb extent words then wgn_pointer_arg arguments pos else None
    | None=>None end
  | None=>None end.

Definition srb_index_arg params (arguments:list source_pipeline_argument) id :=
  match wf_parameter_position params id with
  | Some pos=>match nth_error params pos with
    | Some (_,ScalarType Index)=>nth_error arguments pos
    | _=>None end
  | None=>None end.

Definition srb_resolve params bindings element columns rows view coordinate :=
  srb_pointer params bindings view
    (match coordinate with StableElement=>element | StableColumn=>columns | StableRow=>rows | StableSingleton=>1 end).

Lemma srb_singleton_extent : forall params bindings element columns rows view argument,
  srb_resolve params bindings element columns rows view StableSingleton=Some argument ->
  exists position,wf_parameter_position params view=Some position /\
    gfw_parameter_extent params position=Some 1 /\ wgn_pointer_arg bindings position=Some argument.
Proof.
  intros params bindings element columns rows view argument Checked.
  unfold srb_resolve,srb_pointer in Checked.
  destruct (wf_parameter_position params view) as [position|] eqn:Position;[|discriminate].
  destruct (gfw_parameter_extent params position) as [extent|] eqn:Extent;[|discriminate].
  destruct (Nat.eqb extent 1) eqn:Size;[|discriminate].
  apply Nat.eqb_eq in Size. subst extent. cbn in Checked.
  exists position. repeat split;assumption || reflexivity.
Qed.

Definition srb_fold_decode target (stage:source_pipeline_component target) op
    p q s j k width element rows output :=
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  let params:=subgroup_origin_parameters origin in
  let arguments:=pipeline_arguments _ stage in
  match stable_fold_decode op p q s j k (subgroup_origin_body origin) with
  | Some fold=>
    let syntax:=stable_syntax fold in
    match stable_leaf_program width (srb_resolve params arguments element width rows) fold,
          stable_finish_program width (srb_resolve params arguments element width rows) fold,
          srb_pointer params arguments (wf_view syntax) output,
          srb_index_arg params arguments (wf_rows syntax) with
    | Some term,Some post,Some out,Some count=>
      Some {|srb_fold_output:=out;srb_fold_outer:=count;srb_fold_term:=term;srb_fold_post:=post|}
    | _,_,_,_=>None end
  | None=>None end.

Definition srb_plain := {|stable_body:=[];stable_result:=StableCarry|}.
Definition srb_single_leaf scratch :=
  {|stable_body:=[StableLoad scratch StableElement];stable_result:=StableLocal 0|}.

Definition srb_flat_decode target (stage:source_pipeline_component target) rows width :=
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  let params:=subgroup_origin_parameters origin in
  let arguments:=pipeline_arguments _ stage in
  match describe_store_loop (subgroup_origin_body origin) with
  | Some loop=>
    match stable_flat_program width (srb_resolve params arguments (rows*width) width rows) loop,
          srb_pointer params arguments (sl_view loop) (rows*width),
          srb_index_arg params arguments (sl_upper loop) with
    | Some program,Some out,Some count=>Some (program,out,count)
    | _,_,_=>None end
  | None=>None end.

Inductive srb_finish :=
  | SrbNormalize (count:source_pipeline_argument)
  | SrbLogSumExp (post:stable_program).

Record srb_row_plan := {
  srb_capacity:nat; srb_width:nat; srb_matrix:nat;
  srb_rows:source_pipeline_argument;
  srb_transform:stable_program;
  srb_exponential:floating_software_algorithm;
  srb_leaf_columns:nat;
  srb_trips:nat;
  srb_row_tile:nat;
  srb_max_partial:srb_fold; srb_max_final:srb_fold;
  srb_exp_partial:srb_fold; srb_exp_final:srb_fold;
  srb_finalization:srb_finish;
  srb_output:nat
}.

Record srb_plan := {
  srb_gemm:ww_print_plan;
  srb_a:nat; srb_b:nat;
  srb_depth:source_pipeline_argument;
  srb_row:srb_row_plan
}.

Definition srb_dimensions plan := wwp_shape (srb_gemm plan).
Definition srb_discarded plan :=
  [srb_fold_output (srb_max_partial plan);srb_fold_output (srb_max_final plan);
   srb_fold_output (srb_exp_partial plan)] ++
   match srb_finalization plan with
   | SrbNormalize _=>[srb_fold_output (srb_exp_final plan)]
   | SrbLogSumExp _=>[] end.
Definition srb_discarded_sizes plan :=
  let m:=srb_capacity plan in
  [m*srb_leaf_columns plan;m;m*srb_leaf_columns plan] ++
  match srb_finalization plan with SrbNormalize _=>[m] | SrbLogSumExp _=>[] end.
Definition srb_columns_in plan :=
  nodup Nat.eq_dec (map fst (filter (fun pair=>match snd pair with StableColumn=>true | _=>false end)
    (stable_program_loads (srb_transform plan)))).
Definition srb_singletons_in plan :=
  nodup Nat.eq_dec (map fst (filter (fun pair=>match snd pair with StableSingleton=>true | _=>false end)
    (stable_program_loads (srb_transform plan)))).
Definition srb_readonly_layout plan :=
  (map (fun argument=>(argument,srb_width plan)) (srb_columns_in plan) ++
   map (fun argument=>(argument,1)) (srb_singletons_in plan))%list.
Definition srb_output_words plan := srb_capacity plan *
  match srb_finalization plan with SrbNormalize _=>srb_width plan | SrbLogSumExp _=>1 end.

Definition srb_scheduleb rows width leaves tile :=
  (32<=?leaves) && (leaves<=?1024) && Nat.eqb (leaves mod 32) 0 &&
  (width<=?32*1024) && (leaves<=?width) && Nat.eqb (width mod leaves) 0 &&
  (1<=?tile) && (tile<=?32) && Nat.eqb (rows mod tile) 0.

Definition srb_finish_bind target (finish:option (source_pipeline_component target)) m n
    max_view exp_program final :=
  match finish with
  | Some normalization=>
    match srb_flat_decode target normalization m n with
    | Some (program,out,count)=>
      if stable_program_eqb (srb_fold_post final) srb_plain &&
         stable_program_eqb program (stable_normalize_program (srb_fold_output final) exp_program)
      then Some (SrbNormalize count,out) else None
    | None=>None end
  | None=>
    let post:=srb_fold_post final in
    if stable_prefixb (stable_lse_prefix SoftwareFP32LogApproxV1 max_view) post &&
       forallb (fun instruction=>match instruction with StableApply _ _=>true | _=>false end)
         (skipn 3 (stable_body post))
    then Some (SrbLogSumExp post,srb_fold_output final)
    else None
  end.

Definition srb_bind_row target (max_partial max_final exp_partial exp_final:source_pipeline_component target)
    (normalize:option (source_pipeline_component target)) m n matrix
    (rows:option source_pipeline_argument) leaves tile profile :=
  let trips:=n/leaves in
  if srb_scheduleb m n leaves tile then
    match srb_fold_decode target max_partial StableMax n 1 leaves leaves trips n (m*n) m (m*leaves),
          srb_fold_decode target max_final StableMax (tile*leaves) leaves 1 tile leaves n (m*leaves) m m,
          srb_fold_decode target exp_partial StableSum n 1 leaves leaves trips n (m*n) m (m*leaves),
          srb_fold_decode target exp_final StableSum (tile*leaves) leaves 1 tile leaves n (m*leaves) m m with
    | Some ml,Some mf,Some el,Some ef=>
      let transform:=srb_fold_term ml in let max_view:=srb_fold_output mf in
      let exp_program:=stable_exp_program profile max_view transform in
      if stable_matrix_chainb matrix transform && stable_program_eqb (srb_fold_post ml) srb_plain &&
         stable_program_eqb (srb_fold_term mf) (srb_single_leaf (srb_fold_output ml)) &&
         stable_program_eqb (srb_fold_post mf) srb_plain &&
         stable_program_eqb (srb_fold_term el) exp_program && stable_program_eqb (srb_fold_post el) srb_plain &&
         stable_program_eqb (srb_fold_term ef) (srb_single_leaf (srb_fold_output el))
      then match srb_finish_bind target normalize m n max_view exp_program ef with
        | Some (finish,out)=>Some {|srb_capacity:=m;srb_width:=n;srb_matrix:=matrix;
            srb_rows:=match rows with Some bound=>bound | None=>srb_fold_outer ml end;
            srb_transform:=transform;srb_exponential:=profile;
            srb_leaf_columns:=leaves;srb_trips:=trips;srb_row_tile:=tile;
            srb_max_partial:=ml;srb_max_final:=mf;srb_exp_partial:=el;srb_exp_final:=ef;
            srb_finalization:=finish;srb_output:=out|}
        | None=>None end
      else None
    | _,_,_,_=>None end
  else None.

Definition srb_bind target (gemm max_partial max_final exp_partial exp_final:source_pipeline_component target)
    (normalize:option (source_pipeline_component target)) powers normals grid leaves tile profile :=
  match gfr_pipeline_plan target gemm grid with
  | Some (wide,_)=>
    let shape:=wwp_shape wide in let bindings:=pipeline_arguments _ gemm in
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then
      match wgn_pointer_arg bindings (wwp_a_position wide),wgn_pointer_arg bindings (wwp_b_position wide),
            wgn_pointer_arg bindings (wwp_c_position wide),nth_error bindings (wwp_rows_position wide),
            nth_error bindings (wwp_count_position wide) with
      | Some a,Some b,Some matrix,Some rows,Some depth=>
        option_map (fun row=>{|srb_gemm:=wide;srb_a:=a;srb_b:=b;srb_depth:=depth;srb_row:=row|})
          (srb_bind_row target max_partial max_final exp_partial exp_final normalize
            (gt_rows_cap shape) (gt_columns shape) matrix (Some rows) leaves tile profile)
      | _,_,_,_,_=>None end
    else None
  | None=>None end.

Definition srb_row_activity plan values :=
  match wgn_bound_index values (srb_rows plan),
        wgn_bound_index values (srb_fold_outer (srb_max_partial plan)),
        wgn_bound_index values (srb_fold_outer (srb_max_final plan)),
        wgn_bound_index values (srb_fold_outer (srb_exp_partial plan)),
        wgn_bound_index values (srb_fold_outer (srb_exp_final plan)) with
  | Some rows,Some ml,Some mf,Some el,Some ef=>
    let tile:=Z.of_nat (srb_row_tile plan) in
    (0<=?rows)%Z && (rows<=?Z.of_nat (srb_capacity plan))%Z &&
    Z.eqb rows ml && Z.eqb rows el && Z.eqb (mf*tile) rows && Z.eqb mf ef &&
    match srb_finalization plan with
    | SrbNormalize count=>match wgn_bound_index values count with
      | Some words=>Z.eqb words (rows*Z.of_nat (srb_width plan))
      | None=>false end
    | SrbLogSumExp _=>true end
  | _,_,_,_,_=>false end.

Definition srb_gemm_activity plan values :=
  match wgn_bound_index values (srb_rows (srb_row plan)),wgn_bound_index values (srb_depth plan) with
  | Some rows,Some depth=>
    let pitch:=Z.of_nat (gt_pitch (srb_dimensions plan)) in
    ((Z.eqb rows 0 && ((0<=?depth) && (depth<=?pitch))%Z) || Z.eqb depth pitch)
  | _,_=>false end.

Definition srb_ranges_check target plan (retained:list (source_pipeline_component target)) values entries
    writes write_sizes reads read_sizes :=
  match wgn_pointer_ranges entries values writes write_sizes,wgn_pointer_ranges entries values reads read_sizes with
  | Some active,Some input=>
    wgn_ranges_disjoint active && forallb (fun view=>forallb (wgn_ranges_separate view) input) active &&
    forallb (fun scratch=>forallb (fun stage=>forallb (gr_dead_binding values entries scratch)
        (pipeline_arguments _ stage)) retained) (srb_discarded plan)
  | _,_=>false end.

Definition srb_caller_check target plan (retained:list (source_pipeline_component target)) values entries :=
  let row:=srb_row plan in let wide:=srb_gemm plan in let readonly:=srb_readonly_layout row in
  srb_row_activity row values && srb_gemm_activity plan values &&
  srb_ranges_check target row retained values entries
    ([srb_matrix row;srb_output row]++srb_discarded row)
    ([Z.to_nat (wwp_c_extent wide);srb_output_words row]++srb_discarded_sizes row)
    (srb_a plan::srb_b plan::map fst readonly)
    (Z.to_nat (wwp_a_extent wide)::Z.to_nat (wwp_b_extent wide)::map snd readonly).

Definition srb_tail_caller_check target row (retained:list (source_pipeline_component target)) values entries :=
  let readonly:=srb_readonly_layout row in
  srb_row_activity row values &&
  srb_ranges_check target row retained values entries
    (srb_output row::srb_discarded row) (srb_output_words row::srb_discarded_sizes row)
    (srb_matrix row::map fst readonly) (srb_capacity row*srb_width row::map snd readonly).

Theorem srb_activity_matches_row_tiles : forall plan values,
  srb_row_activity plan values=true ->
  exists rows tiles,
    wgn_bound_index values (srb_rows plan)=Some rows /\
    wgn_bound_index values (srb_fold_outer (srb_max_partial plan))=Some rows /\
    wgn_bound_index values (srb_fold_outer (srb_exp_partial plan))=Some rows /\
    wgn_bound_index values (srb_fold_outer (srb_max_final plan))=Some tiles /\
    wgn_bound_index values (srb_fold_outer (srb_exp_final plan))=Some tiles /\
    rows=(tiles*Z.of_nat (srb_row_tile plan))%Z.
Proof.
  intros plan values Checked. unfold srb_row_activity in Checked.
  destruct (wgn_bound_index values (srb_rows plan)) as [rows|] eqn:Rows;[|discriminate].
  destruct (wgn_bound_index values (srb_fold_outer (srb_max_partial plan))) as [ml|] eqn:ML;[|discriminate].
  destruct (wgn_bound_index values (srb_fold_outer (srb_max_final plan))) as [tiles|] eqn:MF;[|discriminate].
  destruct (wgn_bound_index values (srb_fold_outer (srb_exp_partial plan))) as [el|] eqn:EL;[|discriminate].
  destruct (wgn_bound_index values (srb_fold_outer (srb_exp_final plan))) as [ef|] eqn:EF;[|discriminate].
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[[_ _] Max] Exp] Extent] Final] _].
  apply Z.eqb_eq in Max,Exp,Extent,Final. subst ml el ef.
  exists rows,tiles. repeat split;now auto.
Qed.

Theorem srb_ranges_scratch_dead : forall target plan retained values entries writes write_sizes reads read_sizes
    scratch stage binding,
  srb_ranges_check target plan retained values entries writes write_sizes reads read_sizes=true ->
  In scratch (srb_discarded plan) -> In stage retained -> In binding (pipeline_arguments _ stage) ->
  gr_dead_binding values entries scratch binding=true.
Proof.
  intros target plan retained values entries writes write_sizes reads read_sizes scratch stage binding
    Checked Private Retained Bound.
  unfold srb_ranges_check in Checked.
  repeat match type of Checked with context[wgn_pointer_ranges ?e ?v ?a ?s] =>
    destruct (wgn_pointer_ranges e v a s) eqn:?;[|discriminate] end.
  repeat rewrite andb_true_iff in Checked. destruct Checked as [[_ _] Lifetime].
  apply forallb_forall with (x:=scratch) in Lifetime;[|exact Private].
  apply forallb_forall with (x:=stage) in Lifetime;[|exact Retained].
  now apply forallb_forall with (x:=binding) in Lifetime.
Qed.

Theorem srb_scratch_dead : forall target plan retained values entries scratch stage binding,
  srb_caller_check target plan retained values entries=true ->
  In scratch (srb_discarded (srb_row plan)) -> In stage retained -> In binding (pipeline_arguments _ stage) ->
  gr_dead_binding values entries scratch binding=true.
Proof. intros * Checked;apply andb_true_iff in Checked as [_ Checked]. eapply srb_ranges_scratch_dead;eauto. Qed.

Theorem srb_tail_scratch_dead : forall target plan retained values entries scratch stage binding,
  srb_tail_caller_check target plan retained values entries=true ->
  In scratch (srb_discarded plan) -> In stage retained -> In binding (pipeline_arguments _ stage) ->
  gr_dead_binding values entries scratch binding=true.
Proof. intros * Checked;apply andb_true_iff in Checked as [_ Checked]. eapply srb_ranges_scratch_dead;eauto. Qed.

Theorem srb_tail_input_separate : forall target plan retained values entries,
  srb_tail_caller_check target plan retained values entries=true ->
  exists input output,
    wgn_view_bytes entries values (srb_matrix plan) (srb_capacity plan*srb_width plan)=Some input /\
    wgn_view_bytes entries values (srb_output plan) (srb_output_words plan)=Some output /\
    wgn_ranges_separate output input=true.
Proof.
  intros * Checked. unfold srb_tail_caller_check,srb_ranges_check in Checked.
  apply andb_true_iff in Checked as [_ Checked]. cbn [wgn_pointer_ranges] in Checked.
  destruct (wgn_view_bytes entries values (srb_output plan) (srb_output_words plan)) as [output|];[|discriminate].
  destruct (wgn_pointer_ranges entries values (srb_discarded plan) (srb_discarded_sizes plan));[|discriminate].
  destruct (wgn_view_bytes entries values (srb_matrix plan) (srb_capacity plan*srb_width plan)) as [input|];[|discriminate].
  destruct (wgn_pointer_ranges entries values (map fst (srb_readonly_layout plan))
    (map snd (srb_readonly_layout plan)));[|discriminate].
  apply andb_true_iff in Checked as [Checked _]. apply andb_true_iff in Checked as [_ Checked].
  cbn [forallb] in Checked. apply andb_true_iff in Checked as [Checked _].
  apply andb_true_iff in Checked as [Separate _]. exists input,output. auto.
Qed.

Theorem srb_schedule_covers_columns : forall rows width leaves tile,
  srb_scheduleb rows width leaves tile=true ->
  0<leaves /\ width=leaves*(width/leaves) /\
  Nat.modulo rows tile=0.
Proof.
  intros rows width leaves tile Checked.
  unfold srb_scheduleb in Checked.
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[[[[Min _] _] _] _] Mod] _] _] Tiles].
  apply Nat.leb_le in Min. apply Nat.eqb_eq in Mod,Tiles.
  assert (Positive:0<leaves) by lia.
  pose proof (Nat.div_mod width leaves ltac:(lia)) as Split.
  rewrite Mod in Split. repeat split;lia.
Qed.

Lemma srb_schedule_shared_fits : forall rows width leaves tile,
  srb_scheduleb rows width leaves tile=true ->
  (Z.of_nat (4*(width+leaves+1))<=227328)%Z.
Proof.
  intros rows width leaves tile Checked.
  unfold srb_scheduleb in Checked;repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[[[[_ Leaves] _] Width] _] _] _] _] _].
  apply Nat.leb_le in Leaves,Width;lia.
Qed.

(** The retained transform is precisely the one used by the source maximum
    and its shifted exponential, over the same bound matrix and columns. *)
Theorem srb_same_transform_and_folds : forall target max_partial max_final exp_partial exp_final
    normalize m n matrix rows leaves tile profile plan,
  srb_bind_row target max_partial max_final exp_partial exp_final normalize m n matrix rows
    leaves tile profile=Some plan ->
  srb_transform plan=srb_fold_term (srb_max_partial plan) /\
  srb_fold_term (srb_max_final plan)=srb_single_leaf (srb_fold_output (srb_max_partial plan)) /\
  srb_fold_term (srb_exp_partial plan)=
    stable_exp_program (srb_exponential plan) (srb_fold_output (srb_max_final plan)) (srb_transform plan) /\
  srb_fold_term (srb_exp_final plan)=srb_single_leaf (srb_fold_output (srb_exp_partial plan)) /\
  srb_leaf_columns plan=leaves /\ srb_trips plan=srb_width plan/leaves.
Proof.
  intros target max_partial max_final exp_partial exp_final normalize m n matrix rows leaves tile profile plan Bound.
  unfold srb_bind_row in Bound.
  cbn zeta in Bound.
  match type of Bound with (if ?allowed then _ else _)=_ => destruct allowed;[|discriminate] end.
  repeat match type of Bound with
    | context[srb_fold_decode ?t ?stage ?op ?p ?q ?stride ?j ?k ?w ?elem ?r ?out]=>
      destruct (srb_fold_decode t stage op p q stride j k w elem r out) eqn:?;[|discriminate]
    end.
  cbn zeta in Bound.
  match type of Bound with (if ?allowed then _ else _)=_ => destruct allowed eqn:Linked;[|discriminate] end.
  match type of Bound with
  | context[srb_finish_bind ?t ?finish ?m ?n ?view ?program ?fold]=>
    destruct (srb_finish_bind t finish m n view program fold) as [[publication dest]|] eqn:Finish;[|discriminate]
  end.
  injection Bound as <-. cbn.
  repeat rewrite andb_true_iff in Linked.
  destruct Linked as [[[[[[_ _] Max] _] Exp] _] Sum].
  apply stable_program_eqb_spec in Max,Exp,Sum.
  repeat split;assumption.
Qed.
