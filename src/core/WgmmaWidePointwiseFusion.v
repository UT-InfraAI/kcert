(** Join a checked wide single-TF32 producer to the next same-index reader.
    This route emits to the consumer's final view and drops the producer's
    intermediate. The public binding accepts an entire two-stage pipeline. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes FloatingBits FloatingOps StructuredIR.
From Kcert.Spec.machine Require Import OrderedTileGemm Memref.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.ordered_gemm Require Import GemmFlatTail GemmEpilogueTemplate.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import MixedSourcePipeline WgmmaRnaGroupNormSource.
From Kcert.Emit Require Import WgmmaWideGemmPrinter.
Import ListNotations.
Open Scope nat_scope.

Record gfw_view := { gfw_view_id:nat; gfw_view_argument:nat; gfw_view_words:nat }.
Record gfw_plan := {
  gfw_gemm:ww_print_plan;
  gfw_tail:gf_tail;
  gfw_a:nat;
  gfw_b:nat;
  gfw_intermediate:nat;
  gfw_output:nat;
  gfw_reads:list gfw_view;
  gfw_rows:source_pipeline_argument;
  gfw_depth:source_pipeline_argument;
  gfw_count:source_pipeline_argument
}.

Definition gfw_parameter_extent (parameters:list (nat*runtime_type)) position : option nat :=
  match nth_error parameters position with
  | Some (_,FloatingMemrefType Binary32 ty)=>
    match constraint_extents ty with
    | [Some extent]=>if (0<?extent)%Z then Some (Z.to_nat extent) else None
    | _=>None end
  | _=>None end.

Definition gfw_read_extent (tail:gf_tail) rows view :=
  fold_right Nat.max 0 (map (fun instruction=>match instruction with
    | LoadInstruction _ candidate [index]=>if Nat.eqb candidate view then
        if Nat.eqb index (sl_induction (gf_loop tail)) then rows*gf_columns tail
        else if Nat.eqb index (sl_lower (gf_loop tail)) && negb (option_nat_eqb (Some index) (gf_column tail))
        then 1 else gf_columns tail
      else 0
    | _=>0 end) (gf_instructions tail)).

Fixpoint gfw_tail_views params bindings tail rows ids : option (list gfw_view) :=
  match ids with
  | []=>Some []
  | id::rest=>match wf_parameter_position params id with
    | Some position=>match wgn_pointer_arg bindings position,gfw_parameter_extent params position,
        gfw_tail_views params bindings tail rows rest with
      | Some argument,Some words,Some views=>if gfw_read_extent tail rows id<=?words then
          Some ({|gfw_view_id:=id;gfw_view_argument:=argument;gfw_view_words:=words|}::views)
        else None
      | _,_,_=>None end
    | _=>None end end.

Definition gfw_tail_links (tail:gf_tail) params bindings rows output_words :=
  let loop:=gf_loop tail in
  match wf_parameter_position params (gf_input tail),wf_parameter_position params (sl_view loop),
    wf_parameter_position params (sl_upper loop) with
  | Some input,Some output,Some count=>
    match wgn_pointer_arg bindings input,wgn_pointer_arg bindings output,nth_error bindings count,
      gfw_parameter_extent params input,gfw_parameter_extent params output,
      gfw_tail_views params bindings tail rows (nodup Nat.eq_dec (ge_tail_views (gf_instructions tail))) with
    | Some t,Some u,Some c,Some tw,Some uw,Some reads=>
      if Nat.eqb tw output_words && Nat.eqb uw output_words then Some (t,u,c,reads) else None
    | _,_,_,_,_,_=>None end
  | _,_,_=>None end.

Definition gfw_bind_plan target (gemm consumer:source_pipeline_component target) wide : option gfw_plan :=
  if wwp_bulk_store wide || wwp_multicast wide then None else
    let shape:=wwp_shape wide in
    let origin:=source_api_native_origin target (pipeline_session _ consumer) in
    let gb:=pipeline_arguments _ gemm in
    let cb:=pipeline_arguments _ consumer in
    match gf_decode_tail (gt_columns shape) (subgroup_origin_body origin) with
    | Some tail=>match gfw_tail_links tail (subgroup_origin_parameters origin) cb
          (gt_rows_cap shape) (Z.to_nat (wwp_c_extent wide)),
        wgn_pointer_arg gb (wwp_a_position wide),wgn_pointer_arg gb (wwp_b_position wide),
        wgn_pointer_arg gb (wwp_c_position wide),nth_error gb (wwp_rows_position wide),
        nth_error gb (wwp_count_position wide) with
      | Some (t,u,count,reads),Some a,Some b,Some t',Some rows,Some depth=>
        if Nat.eqb t t' then Some {|gfw_gemm:=wide;gfw_tail:=tail;gfw_a:=a;gfw_b:=b;
          gfw_intermediate:=t;gfw_output:=u;gfw_reads:=reads;
          gfw_rows:=rows;gfw_depth:=depth;gfw_count:=count|} else None
      | _,_,_,_,_,_=>None end
    | _=>None end.

Definition gfw_bind target (gemm consumer:source_pipeline_component target) : option gfw_plan :=
  match ww_pipeline_plan target gemm with
  | Some (wide,_)=>gfw_bind_plan target gemm consumer wide
  | _=>None end.

Theorem gfw_bind_plan_decodes : forall target gemm consumer wide plan,
  gfw_bind_plan target gemm consumer wide=Some plan ->
  let producer:=gfw_gemm plan in
  let original:=source_api_native_origin target (pipeline_session _ consumer) in
  producer=wide /\
  wwp_bulk_store producer=false /\ wwp_multicast producer=false /\
  gf_decode_tail (gt_columns (wwp_shape producer)) (subgroup_origin_body original)=Some (gfw_tail plan) /\
  nth_error (pipeline_arguments _ gemm) (wwp_c_position producer)=
    Some (PipelineArgument (gfw_intermediate plan)).
Proof.
  intros target gemm consumer wide plan Bound;unfold gfw_bind_plan in Bound.
  destruct (wwp_bulk_store wide || wwp_multicast wide) eqn:Mode;[discriminate|].
  match type of Bound with context[gf_decode_tail ?w ?body]=>
    destruct (gf_decode_tail w body) as [tail|] eqn:Tail;[|discriminate] end.
  match type of Bound with context[gfw_tail_links tail ?p ?b ?r ?size]=>
    destruct (gfw_tail_links tail p b r size) as [[[[temp out] count] reads]|];[|discriminate] end.
  remember (pipeline_arguments target gemm) as bindings.
  destruct (wgn_pointer_arg bindings (wwp_a_position wide));
    destruct (wgn_pointer_arg bindings (wwp_b_position wide));
    destruct (wgn_pointer_arg bindings (wwp_c_position wide)) as [index|] eqn:Stored;
    destruct (nth_error bindings (wwp_rows_position wide));
    destruct (nth_error bindings (wwp_count_position wide));try discriminate.
  destruct (Nat.eqb temp index) eqn:Same;[|discriminate].
  apply Nat.eqb_eq in Same;subst temp.
  injection Bound as <-;apply orb_false_iff in Mode as [Stores Peers].
  cbn;repeat split;try eassumption.
  unfold wgn_pointer_arg in Stored.
  destruct (nth_error bindings (wwp_c_position wide)) as [[position|literal]|];try discriminate.
  injection Stored as ->;reflexivity.
Qed.

Theorem gfw_bind_decodes : forall target gemm consumer plan,
  gfw_bind target gemm consumer=Some plan ->
  let producer:=gfw_gemm plan in
  let original:=source_api_native_origin target (pipeline_session _ consumer) in
  (exists recipe,ww_pipeline_plan target gemm=Some (producer,recipe)) /\
  wwp_bulk_store producer=false /\ wwp_multicast producer=false /\
  gf_decode_tail (gt_columns (wwp_shape producer)) (subgroup_origin_body original)=Some (gfw_tail plan) /\
  nth_error (pipeline_arguments _ gemm) (wwp_c_position producer)=
    Some (PipelineArgument (gfw_intermediate plan)).
Proof.
  intros target gemm consumer plan Bound;unfold gfw_bind in Bound.
  destruct (ww_pipeline_plan target gemm) as [[wide recipe]|] eqn:Producer;[|discriminate].
  destruct (gfw_bind_plan_decodes _ _ _ _ _ Bound) as [<- Details].
  split;[exists recipe;reflexivity|exact Details].
Qed.

Definition gfw_geometry plan (rows depth count:Z) :=
  let shape:=wwp_shape (gfw_gemm plan) in
  (0<=?rows)%Z && (rows<=?Z.of_nat (gt_rows_cap shape))%Z &&
  (0<=?depth)%Z && (depth<=?Z.of_nat (gt_pitch shape))%Z &&
  (Z.eqb rows 0 || (0<?depth)%Z) &&
  Z.eqb count (rows*Z.of_nat (gt_columns shape)).

Definition gfw_write_range plan values entries position :=
  wgn_view_bytes entries values position (Z.to_nat (wwp_c_extent (gfw_gemm plan))).

Definition gfw_read_ranges plan values entries :=
  let wide:=gfw_gemm plan in
  wgn_pointer_ranges entries values (gfw_a plan::gfw_b plan::map gfw_view_argument (gfw_reads plan))
    (Z.to_nat (wwp_a_extent wide)::Z.to_nat (wwp_b_extent wide)::map gfw_view_words (gfw_reads plan)).

Definition gfw_caller_check plan values entries :=
  match wgn_bound_index values (gfw_rows plan),wgn_bound_index values (gfw_depth plan),
    wgn_bound_index values (gfw_count plan),gfw_write_range plan values entries (gfw_intermediate plan),
    gfw_write_range plan values entries (gfw_output plan),gfw_read_ranges plan values entries with
  | Some rows,Some depth,Some count,Some tmp,Some out,Some reads=>
    gfw_geometry plan rows depth count && wgn_ranges_separate tmp out &&
    forallb (wgn_ranges_separate tmp) reads && forallb (wgn_ranges_separate out) reads
  | _,_,_,_,_,_=>false end.

Lemma gfw_caller_check_sound : forall plan values entries,
  gfw_caller_check plan values entries=true ->
  exists rows depth count tmp out reads,
  wgn_bound_index values (gfw_rows plan)=Some rows /\
  wgn_bound_index values (gfw_depth plan)=Some depth /\
  wgn_bound_index values (gfw_count plan)=Some count /\
  gfw_write_range plan values entries (gfw_intermediate plan)=Some tmp /\
  gfw_write_range plan values entries (gfw_output plan)=Some out /\
  gfw_read_ranges plan values entries=Some reads /\
  gfw_geometry plan rows depth count=true /\
  wgn_ranges_separate tmp out=true /\
  (forall r,In r reads -> wgn_ranges_separate tmp r=true /\ wgn_ranges_separate out r=true).
Proof.
  intros plan values entries H;unfold gfw_caller_check in H.
  destruct (wgn_bound_index values (gfw_rows plan));
  destruct (wgn_bound_index values (gfw_depth plan));
  destruct (wgn_bound_index values (gfw_count plan));
  destruct (gfw_write_range plan values entries (gfw_intermediate plan));
  destruct (gfw_write_range plan values entries (gfw_output plan));
  destruct (gfw_read_ranges plan values entries);try discriminate.
  repeat rewrite andb_true_iff in H;destruct H as [[[Geometry Distinct] TempRead] OutRead].
  do 6 eexists;repeat split;try eassumption;
    match goal with Member:In ?elem _ |- _ =>
      first [exact (proj1 (forallb_forall _ _) TempRead elem Member) |
             exact (proj1 (forallb_forall _ _) OutRead elem Member)] end.
Qed.

Lemma gfw_geometry_sound : forall plan rows depth count,
  gfw_geometry plan rows depth count=true ->
  let shape:=wwp_shape (gfw_gemm plan) in
  (0<=rows<=Z.of_nat (gt_rows_cap shape))%Z /\
  (0<=depth<=Z.of_nat (gt_pitch shape))%Z /\
  (rows=0%Z \/ (0<depth)%Z) /\ count=(rows*Z.of_nat (gt_columns shape))%Z.
Proof.
  intros plan rows depth count H;unfold gfw_geometry in H.
  repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[[[A B] C] D] TmaExtent] E].
  apply Z.leb_le in A,B,C,D;apply Z.eqb_eq in E.
  rewrite Bool.orb_true_iff,Z.eqb_eq,Z.ltb_lt in TmaExtent;auto.
Qed.

Definition gfw_arguments plan :=
  [PipelineArgument (gfw_a plan);PipelineArgument (gfw_b plan);PipelineArgument (gfw_output plan);
   gfw_rows plan;gfw_depth plan] ++ map (fun view=>PipelineArgument (gfw_view_argument view)) (gfw_reads plan).

Definition gfw_rebind_output wide output_extent : ww_print_plan :=
  {|wwp_split:=wwp_split wide;wwp_mode:=wwp_mode wide;wwp_shape:=wwp_shape wide;wwp_grid:=wwp_grid wide;
    wwp_a:=0;wwp_b:=1;wwp_c:=2;wwp_rows:=3;wwp_count:=4;
    wwp_a_extent:=wwp_a_extent wide;wwp_b_extent:=wwp_b_extent wide;wwp_c_extent:=output_extent;
    wwp_a_position:=0;wwp_b_position:=1;wwp_c_position:=2;wwp_rows_position:=3;wwp_count_position:=4|}.

Definition gfw_rebind wide := gfw_rebind_output wide (wwp_c_extent wide).

Definition gfw_tensor_maps plan := ww_tma_maps (gfw_rebind (gfw_gemm plan)).

From Stdlib Require Import Strings.String.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
From Kcert.Analyses.wgmma Require Import WgmmaWidePlan.
From Kcert.Analyses.plans Require Import OrderedGemmEpiloguePlan Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32ConvPlan WgmmaTf32GemmPrinter OrderedGemmEpilogueText Tf32RowConvText.
From Kcert.Core Require Import NativeKernelModule.
Local Open Scope string_scope.

Definition gfw_entry := "wide_pointwise".
Definition gfw_view_type view :=
  "memref<"++wg_n (gfw_view_words view)++"xf32>".
Definition gfw_indexed_views plan := combine (gfw_reads plan) (seq 5 (List.length (gfw_reads plan))).
Definition gfw_lookup_view plan id :=
  find (fun entry=>Nat.eqb (gfw_view_id (fst entry)) id) (gfw_indexed_views plan).
Definition gfw_view_name plan id :=
  match gfw_lookup_view plan id with Some (_,p)=>normalized_ssa p | None=>"" end.
Definition gfw_load_type plan id :=
  option_map (fun entry=>gfw_view_type (fst entry)) (gfw_lookup_view plan id).
Definition gfw_word_name tail tag acc col index id :=
  if Nat.eqb id (gf_dot tail) then acc
  else if Nat.eqb id (sl_induction (gf_loop tail)) then index
  else if option_nat_eqb (Some id) (gf_column tail) then col
  else if Nat.eqb id (sl_lower (gf_loop tail)) then ww_c 0
  else if ge_literalb (sl_prefix (gf_loop tail)) id then ge_literal_name id
  else ww_name ("ep_"++tag++"_v"++wg_n id).

Definition gfw_print_body_with plan tag acc col index (loaded:nat->option string) :=
  let tail:=gfw_tail plan in
  let name:=fun id=>match loaded id with
    | Some value=>value | None=>gfw_word_name tail tag acc col index id end in
  let print:=fun instruction=>match instruction with
    | FloatingInstruction id operation operands=>
      option_map (fun text=>[text]) (scalar_epilogue_floating_text name id operation operands)
    | LoadInstruction id _ _=>match loaded id with
      | Some _=>Some []
      | None=>ge_print_instruction_with name (gfw_view_name plan) (gfw_load_type plan) instruction end
    | _=>None end in
  match normalized_options (map print (gf_instructions tail)) with
  | Some lines=>Some (tc_join (List.concat lines),name (sl_value (gf_loop tail)))
  | None=>None end.

Definition gfw_print_body plan tag acc col index :=
  gfw_print_body_with plan tag acc col index (fun _=>None).
Definition gfw_publication plan : ww_publication :=
  fun tag acc _ col index=>match gfw_print_body plan tag acc col index with
    | Some text=>text | None=>("","") end.

Definition gfw_software_prelude tail :=
  if existsb (fun instruction=>match instruction with
       | FloatingInstruction _ (FloatSoftwareUnary _) _=>true | _=>false end) (gf_instructions tail)
  then normalized_software_true_prefix else "".
