(** A caller-proposed producer/leaf join. The remaining pipeline stages
    keep their registered launch order. The join owns only the selected
    dead intermediate and writes the original leaf output. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR NormalizedTypes.
From Kcert.Spec.machine Require Import OrderedTileGemm WgmmaTf32Contraction ByteMemory FiniteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf GemmEpilogueTemplate.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaTmaRnePointwise WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource
  NativeKernelModule.
From Kcert.Analyses.plans Require Import OrderedGemmEpiloguePlan Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter OrderedGemmEpilogueText Tf32RowConvText.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Record gr_plan := {
  gr_gemm:ww_print_plan;
  gr_leaf:sr_leaf;
  gr_leaves:nat;
  gr_steps:nat;
  gr_input_a:nat;
  gr_input_b:nat;
  gr_dropped:nat;
  gr_output:nat;
  gr_extent:nat;
  gr_reads:list gfw_view;
  gr_rows:source_pipeline_argument;
  gr_depth:source_pipeline_argument;
  gr_outer:source_pipeline_argument
}.

Fixpoint gr_read_views params bindings columns ids : option (list gfw_view) :=
  match ids with
  | []=>Some []
  | id::rest=>match wf_parameter_position params id with
    | Some position=>match wgn_pointer_arg bindings position,gfw_parameter_extent params position,
        gr_read_views params bindings columns rest with
      | Some argument,Some words,Some views=>if (columns<=?words)%nat then
        Some ({|gfw_view_id:=id;gfw_view_argument:=argument;gfw_view_words:=words|}::views) else None
      | _,_,_=>None end
    | None=>None end
  end.

Definition gr_link target (producer consumer:source_pipeline_component target) wide leaf leaves steps :=
  let shape:=wwp_shape wide in let syntax:=sr_syntax leaf in
  let origin:=source_api_native_origin target (pipeline_session _ consumer) in
  let params:=subgroup_origin_parameters origin in
  let pb:=pipeline_arguments _ producer in let cb:=pipeline_arguments _ consumer in
  match wf_parameter_position params (sr_input leaf),wf_parameter_position params (wf_view syntax),
        wf_parameter_position params (wf_rows syntax) with
  | Some input,Some output,Some outer=>
    match wgn_pointer_arg pb (wwp_a_position wide),wgn_pointer_arg pb (wwp_b_position wide),
          wgn_pointer_arg pb (wwp_c_position wide),wgn_pointer_arg cb input,wgn_pointer_arg cb output,
          gfw_parameter_extent params input,gfw_parameter_extent params output,
          nth_error pb (wwp_rows_position wide),nth_error pb (wwp_count_position wide),nth_error cb outer,
          gr_read_views params cb (gt_columns shape) (nodup Nat.eq_dec (ep_tail_views (sr_instructions leaf))) with
    | Some a,Some b,Some discarded,Some consumed,Some out,Some iw,Some ow,Some rows,Some depth,Some count,Some reads=>
      if Nat.eqb consumed discarded && Z.eqb (tc_fast_z iw) (wwp_c_extent wide) &&
        Nat.eqb ow (gt_rows_cap shape*leaves)
      then Some {|gr_gemm:=wide;gr_leaf:=leaf;gr_leaves:=leaves;gr_steps:=steps;
        gr_input_a:=a;gr_input_b:=b;gr_dropped:=discarded;gr_output:=out;gr_extent:=ow;
        gr_reads:=reads;gr_rows:=rows;gr_depth:=depth;gr_outer:=count|} else None
    | _,_,_,_,_,_,_,_,_,_,_=>None end
  | _,_,_=>None end.

Definition gr_bind target (producer consumer:source_pipeline_component target) powers normals grid leaves order :=
  match gfr_pipeline_plan target producer grid with
  | Some (wide,_) =>
    let origin:=source_api_native_origin target (pipeline_session _ consumer) in
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide) then
      match sr_decode (gt_columns (wwp_shape wide)) leaves order (subgroup_origin_body origin) with
      | Some leaf=>gr_link target producer consumer wide leaf leaves (List.length order)
      | None=>None end
    else None
  | _=>None end.

Definition gr_geometry plan rows depth outer :=
  let shape:=wwp_shape (gr_gemm plan) in
  (0<=?rows)%Z && (rows<=?tc_fast_z (gt_rows_cap shape))%Z && Z.eqb outer rows &&
  ((Z.eqb rows 0 && (0<=?depth)%Z && (depth<=?tc_fast_z (gt_pitch shape))%Z) ||
     Z.eqb depth (tc_fast_z (gt_pitch shape))).

Definition gr_caller_check plan values entries :=
  let wide:=gr_gemm plan in
  match wgn_bound_index values (gr_rows plan),wgn_bound_index values (gr_depth plan),
    wgn_bound_index values (gr_outer plan),
    wgn_view_bytes entries values (gr_dropped plan) (Z.to_nat (wwp_c_extent wide)),
    wgn_view_bytes entries values (gr_output plan) (gr_extent plan),
    wgn_pointer_ranges entries values (gr_input_a plan::gr_input_b plan::map gfw_view_argument (gr_reads plan))
      (Z.to_nat (wwp_a_extent wide)::Z.to_nat (wwp_b_extent wide)::map gfw_view_words (gr_reads plan)) with
  | Some rows,Some depth,Some outer,Some dropped,Some out,Some reads =>
    gr_geometry plan rows depth outer && wgn_ranges_separate dropped out &&
    forallb (wgn_ranges_separate dropped) reads && forallb (wgn_ranges_separate out) reads
  | _,_,_,_,_,_=>false end.

(** The dropped intermediate is private to the two selected stages.
    This check excludes distinct caller indices that alias its entire
    allocation, even through a subview with a different logical name. *)
Definition gr_dead_binding values entries discarded (binding:source_pipeline_argument) :=
  match binding with
  | PipelineIndex _=>true
  | PipelineArgument arg=>
    match argument_view values discarded,nth_error values arg with
    | Some dropped,Some (ScalarBinding _)=>true
    | Some dropped,Some _=>
      match argument_view values arg,listed_memory entries (view_allocation dropped) with
      | Some view,Some discarded_alloc=>match listed_memory entries (view_allocation view) with
        | Some retained_alloc=>wgn_ranges_separate
            (view_allocation dropped,allocation_base discarded_alloc,(allocation_base discarded_alloc+allocation_size discarded_alloc)%Z)
            (view_allocation view,allocation_base retained_alloc,(allocation_base retained_alloc+allocation_size retained_alloc)%Z)
        | None=>false end
      | _,_=>false end
    | _,_=>false end
  end.

Definition gr_caller_live_check target plan (retained:list (source_pipeline_component target)) values entries :=
  gr_caller_check plan values entries &&
  forallb (fun stage=>forallb (gr_dead_binding values entries (gr_dropped plan))
    (pipeline_arguments _ stage)) retained.

Definition gr_arguments plan :=
  ([PipelineArgument (gr_input_a plan);PipelineArgument (gr_input_b plan);PipelineArgument (gr_output plan);
   gr_rows plan;gr_depth plan] ++ map (fun view=>PipelineArgument (gfw_view_argument view)) (gr_reads plan))%list.

Definition gr_narrow wide : ww_print_plan :=
  {|wwp_split:=false;wwp_mode:=3%Z;wwp_shape:=wwp_shape wide;wwp_grid:=wwp_grid wide;
    wwp_a:=0;wwp_b:=1;wwp_c:=2;wwp_rows:=3;wwp_count:=4;
    wwp_a_extent:=wwp_a_extent wide;wwp_b_extent:=wwp_b_extent wide;wwp_c_extent:=wwp_c_extent wide;
    wwp_a_position:=0;wwp_b_position:=1;wwp_c_position:=2;wwp_rows_position:=3;wwp_count_position:=4|}.

Definition gr_entry := "wide_strided_reduction".
Definition gr_tensor_maps plan := wd_tma_maps_with (gr_narrow (gr_gemm plan)) true false true.
Definition gr_view plan id :=
  find (fun entry=>Nat.eqb (gfw_view_id (fst entry)) id) (combine (gr_reads plan) (seq 5 (List.length (gr_reads plan)))).
Definition gr_view_name plan id := match gr_view plan id with Some (_,arg)=>normalized_ssa arg | None=>"" end.
Definition gr_view_type plan id := option_map (fun entry=>gfw_view_type (fst entry)) (gr_view plan id).

Definition gr_leaf_body plan tag dot column : option (string*string) :=
  let leaf:=gr_leaf plan in
  let name:=fun id=>if Nat.eqb id (sr_dot leaf) then dot
    else if option_nat_eqb (sr_column leaf) (Some id) then column
    else if ge_literalb (wf_root (sr_syntax leaf)) id then ge_literal_name id
    else ww_name (tag++"_word_"++wg_n id) in
  let print:=fun instruction=>match instruction with
    | FloatingInstruction id op operands=>option_map (fun text=>[text]) (scalar_epilogue_floating_text name id op operands)
    | _=>ge_print_instruction_with name (gr_view_name plan) (gr_view_type plan) instruction end in
  option_map (fun text=>(tc_join (List.concat text),name (sr_value leaf))) (normalized_options (map print (sr_instructions leaf))).

Definition gr_shared_type plan := wd_shared_type_for (gr_narrow (gr_gemm plan)).
Definition gr_output_type plan := "memref<"++wg_n (gr_extent plan)++"xf32>".

(** Each lane uses its own register-major shared slots. A register's
    adjacent lanes use adjacent shared words. No lane reads another
    lane's carry, and the carry starts outside the four TMA stages. *)
Definition gr_word_code plan source tag column reg (first last:bool) :=
  let dot:=ww_name (tag++"dot") in
  let ptr:=ww_name (tag++"slot") in
  let old:=ww_name (tag++"old") in
  let result:=ww_name (tag++"sum") in
  let bits:=ww_name (tag++"bits") in
  let shared:=gr_shared_type plan in
  match gr_leaf_body plan tag dot column with
  | Some (body,value) =>
    (ww_line (dot++" = llvm.extractvalue "++source++"["++wg_n reg++"] : "++ww_struct false true) ++ body ++
    ww_idx "addi" ptr (ww_name "carry_lane") (ww_name ("carry_reg"++wg_n reg)) ++
    (if first then "" else
      ww_line (bits++" = memref.load "++ww_sm++"["++ptr++"] : "++shared) ++
      ww_line (old++" = arith.bitcast "++bits++" : i32 to f32")) ++
    ww_op "addf" result (if first then ww_name "carry_seed" else old) value "f32" ++
    (if last then "" else
      ww_line (ww_name (tag++"next_bits")++" = arith.bitcast "++result++" : f32 to i32") ++
      ww_line ("memref.store "++ww_name (tag++"next_bits")++", "++ww_sm++"["++ptr++"] : "++shared)), result)
  | None=>("",dot) end.

Definition gr_step_code plan source tag (first last:bool) :=
  ww_each (fun h=>
    let row:=tag++"row"++wg_n h in
    let row_index:=ww_name (row++"r") in let row_base:=ww_name (row++"base") in
    (if last then
       ww_idx "addi" row_index (ww_name "carry_row0") (ww_c (8*h)) ++
       ww_cmp "ult" (ww_name (row++"ok")) row_index (normalized_ssa 3) "index" ++
       wd_if (row++"ok") ++
       ww_idx "muli" row_base row_index (ww_name "leaf_columns") else "") ++
    ww_each (fun j=>
      let pair:=row++"_"++wg_n j in
      let col0:=ww_name (pair++"col0") in let col1:=ww_name (pair++"col1") in
      let reg:=(4*j+2*h)%nat in
      ww_idx "addi" col0 (ww_name "carry_column") (ww_c (8*j)) ++ ww_idx "addi" col1 col0 (ww_c 1) ++
      let '(ac,a):=gr_word_code plan source (pair++"a") col0 reg first last in
      let '(bc,b):=gr_word_code plan source (pair++"b") col1 (S reg) first last in
      ac++bc++(if last then
        let output:=ww_name (pair++"out") in let local:=ww_name (pair++"local") in
        ww_idx "addi" local (ww_name "carry_leaf") (ww_c (8*j)) ++
        ww_idx "addi" output row_base local ++
        ww_line (ww_name (pair++"value")++" = vector.from_elements "++a++", "++b++" : vector<2xf32>") ++
        ww_line ("vector.store "++ww_name (pair++"value")++", "++normalized_ssa 2++"["++output++
          "] {alignment = 8} : "++gr_output_type plan++", vector<2xf32>")
        else "")) 16 ++ (if last then wd_last else "")) 2.

Definition gr_publish plan source :=
  ww_idx "muli" (ww_name "carry_group") (ww_name "j") (ww_c 128) ++
  ww_idx "addi" (ww_name "carry_thread") (ww_name "carry_group") (ww_name "lt") ++
  ww_idx "addi" (ww_name "carry_lane") (ww_name "carry_thread") (ww_name "carry_start") ++
  ww_idx "addi" (ww_name "carry_row0") (ww_name "row0") (ww_name "w16g") ++
  ww_idx "addi" (ww_name "carry_column") (ww_name "col0") (ww_name "q2") ++
  ww_idx "addi" (ww_name "carry_leaf") (ww_name "cleaf_column") (ww_name "q2") ++
  wd_compare "carry_first" "eq" "creduce_step" "c0" ++
  wd_compare "carry_last" "eq" "creduce_step" "last_step" ++
  wd_if "carry_first" ++ gr_step_code plan source "first_" true false ++
  ww_line "} else {" ++
  wd_if "carry_last" ++ gr_step_code plan source "last_" false true ++
  ww_line "} else {" ++ gr_step_code plan source "carry_" false false ++ wd_last ++ wd_last.

Lemma gr_shared_slots : forall reg owner next_reg next_owner,
  reg<64 -> owner<256 -> next_reg<64 -> next_owner<256 ->
  128*256+256*reg+owner<192*256 /\
  (128*256+256*reg+owner=128*256+256*next_reg+next_owner -> reg=next_reg /\ owner=next_owner).
Proof.
  intros. split;[lia|]. intros. split;lia.
Qed.

Lemma gr_geometry_sound : forall plan rows depth outer,
  gr_geometry plan rows depth outer=true ->
  let shape:=wwp_shape (gr_gemm plan) in
  (0<=rows<=Z.of_nat (gt_rows_cap shape))%Z /\ outer=rows /\
  (depth=Z.of_nat (gt_pitch shape) \/
   (rows=0%Z /\ (0<=depth<=Z.of_nat (gt_pitch shape))%Z)).
Proof.
  intros plan rows depth outer Checked shape.
  unfold gr_geometry in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[Positive Rows] Outer] Depth].
  apply Z.leb_le in Positive,Rows;apply Z.eqb_eq in Outer.
  fold shape in Rows,Depth.
  split;[lia|]. split;[exact Outer|].
  apply orb_true_iff in Depth as [Zero|Full].
  - repeat rewrite andb_true_iff in Zero.
    destruct Zero as [[Empty Lower] Upper].
    apply Z.eqb_eq in Empty;apply Z.leb_le in Lower,Upper.
    right;split;[exact Empty|lia].
  - left;now apply Z.eqb_eq in Full.
Qed.

Theorem gr_retained_bindings_live : forall target plan retained values entries,
  gr_caller_live_check target plan retained values entries=true ->
  gr_caller_check plan values entries=true /\
  forall stage binding,In stage retained -> In binding (pipeline_arguments _ stage) ->
    gr_dead_binding values entries (gr_dropped plan) binding=true.
Proof.
  intros target plan retained values entries Checked;unfold gr_caller_live_check in Checked.
  apply andb_true_iff in Checked as [Caller Retained];split;[exact Caller|].
  intros stage binding Member Bound.
  apply forallb_forall with (x:=stage) in Retained;[|exact Member].
  now apply forallb_forall with (x:=binding) in Retained.
Qed.

Lemma gr_link_same_workspace : forall target producer consumer wide leaf leaves steps plan,
  gr_link target producer consumer wide leaf leaves steps=Some plan ->
  gr_gemm plan=wide /\ gr_leaf plan=leaf /\ gr_leaves plan=leaves /\ gr_steps plan=steps /\
  wgn_pointer_arg (pipeline_arguments _ producer) (wwp_c_position wide)=Some (gr_dropped plan) /\
  exists position,wf_parameter_position
    (subgroup_origin_parameters (source_api_native_origin target (pipeline_session _ consumer)))
    (sr_input leaf)=Some position /\
    wgn_pointer_arg (pipeline_arguments _ consumer) position=Some (gr_dropped plan).
Proof.
  intros target producer consumer wide leaf leaves steps plan Bound;unfold gr_link in Bound.
  destruct (wf_parameter_position _ (sr_input leaf)) as [input|] eqn:Input;[|discriminate].
  destruct (wf_parameter_position _ (wf_view (sr_syntax leaf))) as [output|];[|discriminate].
  destruct (wf_parameter_position _ (wf_rows (sr_syntax leaf))) as [outer|];[|discriminate].
  destruct (wgn_pointer_arg (pipeline_arguments _ producer) (wwp_a_position wide));[|discriminate].
  destruct (wgn_pointer_arg (pipeline_arguments _ producer) (wwp_b_position wide));[|discriminate].
  destruct (wgn_pointer_arg (pipeline_arguments _ producer) (wwp_c_position wide)) as [tmp|] eqn:Produced;
    [|discriminate].
  destruct (wgn_pointer_arg (pipeline_arguments _ consumer) input) as [source|] eqn:Consumed;[|discriminate].
  destruct (wgn_pointer_arg (pipeline_arguments _ consumer) output);[|discriminate].
  destruct (gfw_parameter_extent _ input);[|discriminate].
  destruct (gfw_parameter_extent _ output);[|discriminate].
  destruct (nth_error (pipeline_arguments _ producer) (wwp_rows_position wide));[|discriminate].
  destruct (nth_error (pipeline_arguments _ producer) (wwp_count_position wide));[|discriminate].
  destruct (nth_error (pipeline_arguments _ consumer) outer);[|discriminate].
  destruct (gr_read_views _ _ _ _);[|discriminate].
  match type of Bound with (if ?b then _ else _) = _=>destruct b eqn:Checked;[|discriminate] end.
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[Same _] _].
  apply Nat.eqb_eq in Same;subst source.
  injection Bound as <-;cbn.
  repeat split;try reflexivity;try assumption.
  exists input;auto.
Qed.

Theorem gr_bound_reduction_source : forall target producer consumer powers normals grid leaves order plan,
  gr_bind target producer consumer powers normals grid leaves order=Some plan ->
  (exists recipe,gfr_pipeline_plan target producer grid=Some (gr_gemm plan,recipe)) /\
  sr_decode (gt_columns (wwp_shape (gr_gemm plan))) leaves order
    (subgroup_origin_body (source_api_native_origin target (pipeline_session _ consumer)))=Some (gr_leaf plan) /\
  gr_leaves plan=leaves /\ gr_steps plan=List.length order.
Proof.
  intros target producer consumer powers normals grid leaves order plan Bound;unfold gr_bind in Bound.
  destruct (gfr_pipeline_plan target producer grid) as [[wide recipe]|] eqn:Producer;[|discriminate].
  destruct (gfr_has_domain powers normals (wwp_a_position wide) &&
    gfr_has_domain powers normals (wwp_b_position wide));[|discriminate].
  match type of Bound with context[sr_decode ?width ?cols ?steps ?body]=>
     destruct (sr_decode width cols steps body) as [leaf|] eqn:Leaf;[|discriminate] end.
  destruct (gr_link_same_workspace _ _ _ _ _ _ _ _ Bound) as [<- [<- [Columns [Steps _]]]].
  split;[exists recipe;reflexivity|]. auto.
Qed.
