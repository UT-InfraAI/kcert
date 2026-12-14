(** Materialize the wide RNE GEMM, then evaluate a source-bound serial
    row reduction and residual in one CTA. All FP32 adds retain their
    order. The residual reads the original, unprojected caller words. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR FloatingValue RuntimeBinding.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf OrderedSerialRowReduction GemmEpilogueTemplate.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaStridedReductionFusion WgmmaOrderedRowPlan WgmmaWidePointwiseFusion
  WgmmaRnaGroupNormSource NativeKernelModule.
From Kcert.Analyses.plans Require Import OrderedGemmEpiloguePlan Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter Tf32ConvPlan FloatingLiteral OrderedGemmEpilogueText Tf32RowConvText.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition orp_literal tag id := ww_name (tag++"_literal"++wg_n id).
Definition orp_literals tag root body :=
  option_map tc_join (normalized_options (map (fun id=>
    match ge_root_literal root id with
    | Some word=>option_map (fun literal=>ww_line (orp_literal tag id++" = arith.constant "++literal++" : f32"))
        (floating_literal_text Binary32 word)
    | None=>None end) (ge_epilogue_literals_in root body))).
Definition orp_scalar_text prefix tag root body input dot loaded result : option (string*string) :=
  let name id:=if Nat.eqb id input then dot else
    match loaded id with Some value=>value
    | None=>if ge_literalb root id then orp_literal prefix id else ww_name (tag++"_v"++wg_n id) end in
  let print instruction:=match instruction with
    | FloatingInstruction id op args=>scalar_epilogue_floating_text name id op args
    | LoadInstruction id _ _=>match loaded id with Some _=>Some "" | None=>None end
    | _=>None end in
  option_map (fun lines=>(tc_join lines,name result)) (normalized_options (map print body)).
Definition orp_vector tag view typ at_index :=
  ww_line (ww_name tag++" = vector.load "++view++"["++ww_name at_index++
    "] {alignment = 16} : "++typ++", vector<4xf32>").

Record osrp_plan := {
  osrp_base:gr_plan;
  osrp_final:osr_final;
  osrp_residual:osr_residual;
  osrp_threads:nat;
  osrp_tiles:source_pipeline_argument;
  osrp_count:source_pipeline_argument;
  osrp_activation_scratch:nat;
  osrp_output:nat
}.

Definition osrp_shape plan := wwp_shape (gr_gemm (osrp_base plan)).
Definition osrp_rows plan := gt_rows_cap (osrp_shape plan).
Definition osrp_width plan := gt_columns (osrp_shape plan).
Definition osrp_scheduleb leaves threads :=
  (0<?threads)%nat && (threads<=?256)%nat && Nat.eqb (threads mod 32) 0 &&
  (threads<=?leaves)%nat && (leaves<=?512)%nat && Nat.eqb (leaves mod threads) 0.

Definition osrp_link target (final residual:source_pipeline_component target) base order tail threads :=
  let s:=wwp_shape (gr_gemm base) in
  let fo:=source_api_native_origin target (pipeline_session _ final) in
  let ro:=source_api_native_origin target (pipeline_session _ residual) in
  let fp:=subgroup_origin_parameters fo in let rp:=subgroup_origin_parameters ro in
  let fb:=pipeline_arguments _ final in let rb:=pipeline_arguments _ residual in
  let final_syntax:=osr_syntax order in let residual_loop:=osr_residual_loop tail in
  let m:=gt_rows_cap s in let n:=gt_columns s in
  match orp_stage_view fp fb (osr_partials order) (gr_extent base),
        orp_stage_view fp fb (wf_view final_syntax) m,
        orp_stage_view rp rb (osr_row_result tail) m,
        orp_stage_view rp rb (osr_original_input tail) (m*n),
        orp_stage_view rp rb (sl_view residual_loop) (m*n),
        orp_stage_rows fp fb (wf_rows final_syntax),orp_stage_rows rp rb (sl_upper residual_loop) with
  | Some leaf,Some activation,Some consumed,Some x,Some out,Some tiles,Some count=>
    if Nat.eqb leaf (gr_output base) && Nat.eqb activation consumed &&
       Nat.eqb x (gr_input_a base) && Nat.eqb n (gt_pitch s) then
      Some {|osrp_base:=base;osrp_final:=order;osrp_residual:=tail;osrp_threads:=threads;
        osrp_tiles:=tiles;osrp_count:=count;osrp_activation_scratch:=activation;osrp_output:=out|}
    else None
  | _,_,_,_,_,_,_=>None end.

Definition osrp_bind target (gemm leaf final residual:source_pipeline_component target)
    powers normals grid leaves order threads :=
  if osrp_scheduleb leaves threads then
    match gr_bind target gemm leaf powers normals grid leaves order with
    | Some base=>
      let fo:=source_api_native_origin target (pipeline_session _ final) in
      let ro:=source_api_native_origin target (pipeline_session _ residual) in
      let width:=gt_columns (wwp_shape (gr_gemm base)) in
      match osr_decode_final leaves (subgroup_origin_body fo),osr_decode_residual width (subgroup_origin_body ro) with
      | Some serial,Some broadcast=>osrp_link target final residual base serial broadcast threads
      | _,_=>None end
    | None=>None end
  else None.

Definition osrp_activity plan rows tiles count :=
  Z.eqb rows (tiles*tc_fast_z (osr_tile_rows (osrp_final plan))) &&
  Z.eqb count (rows*tc_fast_z (osrp_width plan)).

Definition osrp_caller_check target plan (retained:list (source_pipeline_component target)) values entries :=
  let base:=osrp_base plan in let wide:=gr_gemm base in let m:=osrp_rows plan in
  let positions:=[gr_dropped base;gr_output base;osrp_activation_scratch plan;osrp_output plan] in
  let extents:=[Z.to_nat (wwp_c_extent wide);gr_extent base;m;m*osrp_width plan] in
  let reads:=gr_input_a base::gr_input_b base::map gfw_view_argument (gr_reads base) in
  let sizes:=Z.to_nat (wwp_a_extent wide)::Z.to_nat (wwp_b_extent wide)::map gfw_view_words (gr_reads base) in
  gr_caller_check base values entries &&
  match wgn_bound_index values (gr_rows base),wgn_bound_index values (osrp_tiles plan),
        wgn_bound_index values (osrp_count plan),
        wgn_pointer_ranges entries values positions extents,wgn_pointer_ranges entries values reads sizes with
  | Some rows,Some tiles,Some count,Some writes,Some read_views=>
    osrp_activity plan rows tiles count && wgn_ranges_disjoint writes &&
    forallb (fun write=>forallb (wgn_ranges_separate write) read_views) writes &&
    forallb (fun stage=>forallb (fun binding=>
      gr_dead_binding values entries (gr_output base) binding &&
      gr_dead_binding values entries (osrp_activation_scratch plan) binding)
      (pipeline_arguments _ stage)) retained
  | _,_,_,_,_=>false end.

Definition osrp_row_arguments plan :=
  let base:=osrp_base plan in
  ([PipelineArgument (gr_dropped base);PipelineArgument (gr_input_a base);
    PipelineArgument (osrp_output plan);gr_rows base] ++
   map (fun v=>PipelineArgument (gfw_view_argument v)) (gr_reads base))%list.

Definition osrp_entry := "ordered_serial_row_reduce".
Definition osrp_matrix_type plan := "memref<"++wg_n (osrp_rows plan*osrp_width plan)++"xf32>".
Definition osrp_shared_type plan := "memref<"++wg_n (S (gr_leaves (osrp_base plan)))++"xf32, 3>".
Definition osrp_column_reads plan :=
  combine (gr_reads (osrp_base plan)) (seq 4 (List.length (gr_reads (osrp_base plan)))).
Definition osrp_column_view plan id :=
  find (fun '(view,_)=>Nat.eqb (gfw_view_id view) id) (osrp_column_reads plan).

Definition osrp_leaf_word plan tag column dot :=
  let leaf:=gr_leaf (osrp_base plan) in let root:=wf_root (sr_syntax leaf) in
  let name id:=if Nat.eqb id (sr_dot leaf) then dot
    else if option_nat_eqb (sr_column leaf) (Some id) then column
    else if ge_literalb root id then orp_literal "serial_leaf" id
    else ww_name (tag++"_v"++wg_n id) in
  let view id:=match osrp_column_view plan id with Some (_,a)=>normalized_ssa a | None=>"" end in
  let typ id:=option_map (fun '(info,_)=>gfw_view_type info) (osrp_column_view plan id) in
  let print op:=match op with
    | FloatingInstruction id operation operands=>scalar_epilogue_floating_text name id operation operands
    | _=>option_map tc_join (ge_print_instruction_with name view typ op) end in
  option_map (fun text=>(tc_join text,name (sr_value leaf)))
    (normalized_options (map print (sr_instructions leaf))).

Definition osrp_unroll count := if Nat.eqb (count mod 4) 0 then 4 else 1.
Definition osrp_fold_start tag count carry :=
  wd_literal (tag++"_end") count "index" ++
  wd_literal (tag++"_unroll") (osrp_unroll count) "index" ++
  ww_line (ww_name (tag++"_sum")++" = scf.for "++ww_name (tag++"_base")++" = "++ww_name "s0"++
    " to "++ww_name (tag++"_end")++" step "++ww_name (tag++"_unroll")++
    " iter_args("++ww_name (tag++"_carry")++" = "++ww_name carry++") -> (f32) {").

Definition osrp_step_index tag step :=
  let name:=tag++"_idx"++wg_n step in
  wd_literal (name++"_shift") step "index" ++ wd_index name "addi" (tag++"_base") (name++"_shift").
Definition osrp_carry tag i :=
  if Nat.eqb i 0 then tag++"_carry" else tag++"_word"++wg_n (i-1).
Definition osrp_fold_end tag count :=
  ww_line ("scf.yield "++ww_name (osrp_carry tag (osrp_unroll count))++" : f32") ++ wd_last.

Lemma osrp_link_fields : forall target finish residual base order tail threads plan,
  osrp_link target finish residual base order tail threads=Some plan ->
  osrp_base plan=base /\ osrp_final plan=order /\ osrp_residual plan=tail /\ osrp_threads plan=threads.
Proof.
  intros target finish residual base order tail threads plan Bound;unfold osrp_link in Bound.
  repeat match type of Bound with
    | context[orp_stage_view ?params ?args ?id ?extent]=>
      destruct (orp_stage_view params args id extent);[|discriminate]
    | context[orp_stage_rows ?params ?args ?id]=>destruct (orp_stage_rows params args id);[|discriminate]
    | (if ?guard then _ else _)=_=>destruct guard;[|discriminate]
    end.
  now injection Bound as <-.
Qed.

Theorem osrp_bound_source : forall target gemm leaf finish residual powers normals grid leaves order threads plan,
  osrp_bind target gemm leaf finish residual powers normals grid leaves order threads=Some plan ->
  gr_bind target gemm leaf powers normals grid leaves order=Some (osrp_base plan) /\
  osr_decode_final leaves
    (subgroup_origin_body (source_api_native_origin target (pipeline_session _ finish)))=Some (osrp_final plan) /\
  osr_decode_residual (osrp_width plan)
    (subgroup_origin_body (source_api_native_origin target (pipeline_session _ residual)))=Some (osrp_residual plan) /\
  osrp_scheduleb leaves (osrp_threads plan)=true /\ osrp_threads plan=threads.
Proof.
  intros target gemm leaf finish residual powers normals grid leaves order threads plan Checked.
  unfold osrp_bind in Checked. destruct (osrp_scheduleb leaves threads) eqn:Thread;[|discriminate].
  destruct (gr_bind _ _ _ _ _ _ _ _) as [base|] eqn:Producer;[|discriminate].
  destruct (osr_decode_final _ _) as [fold|] eqn:Final;[|discriminate].
  destruct (osr_decode_residual _ _) as [tail|] eqn:Residual;[|discriminate].
  destruct (osrp_link_fields _ _ _ _ _ _ _ _ Checked) as [Base [Fold [Tail Threads]]].
  unfold osrp_width,osrp_shape. now rewrite Base,Fold,Tail,Threads.
Qed.

Theorem osrp_activity_sound : forall plan rows tiles count,
  osrp_activity plan rows tiles count=true ->
  rows=(tiles*Z.of_nat (osr_tile_rows (osrp_final plan)))%Z /\
  count=(rows*Z.of_nat (osrp_width plan))%Z.
Proof.
  intros plan rows tiles count Activity;unfold osrp_activity in Activity.
  apply andb_true_iff in Activity as [Rows Count].
  rewrite !tc_fast_z_spec in Rows,Count. now apply Z.eqb_eq in Rows,Count.
Qed.

Theorem osrp_caller_sound : forall target plan retained values entries,
  osrp_caller_check target plan retained values entries=true ->
  gr_caller_check (osrp_base plan) values entries=true /\
  (exists rows tiles count,
    wgn_bound_index values (gr_rows (osrp_base plan))=Some rows /\
    wgn_bound_index values (osrp_tiles plan)=Some tiles /\
    wgn_bound_index values (osrp_count plan)=Some count /\
    osrp_activity plan rows tiles count=true) /\
  forall stage argument,In stage retained -> In argument (pipeline_arguments _ stage) ->
    gr_dead_binding values entries (gr_output (osrp_base plan)) argument=true /\
    gr_dead_binding values entries (osrp_activation_scratch plan) argument=true.
Proof.
  intros target plan retained values entries Check.
  unfold osrp_caller_check in Check;apply andb_true_iff in Check as [Caller Check].
  split;[exact Caller|].
  destruct (wgn_bound_index _ (gr_rows _)) as [rows|];[|discriminate].
  destruct (wgn_bound_index _ (osrp_tiles _)) as [tiles|];[|discriminate].
  destruct (wgn_bound_index _ (osrp_count _)) as [count|];[|discriminate].
  repeat match type of Check with context[wgn_pointer_ranges ?e ?v ?i ?s]=>
    destruct (wgn_pointer_ranges e v i s);[|discriminate] end.
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[Activity _] _] Live].
  split;[exists rows,tiles,count;auto|].
  intros stage argument Member Bound.
  apply forallb_forall with (x:=stage) in Live;[|exact Member].
  apply forallb_forall with (x:=argument) in Live;[|exact Bound].
  now apply andb_true_iff in Live.
Qed.
