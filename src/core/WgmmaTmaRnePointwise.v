(** The direct Hopper RNE transport binds an ordered FP32 source recurrence.
    Its numerical policy first projects the two original operand views onto
    finite normal-or-zero TF32 RNE words, then uses the single-TF32 WGMMA
    contraction and the exact pointwise publication. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupInputPositions.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmFlatTail.
From Kcert.Framework Require Import SourceApi SourcePipeline SourcePass.
From Kcert.Core Require Import MixedSourcePipeline WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource NativeKernelModule.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.wgmma Require Import WgmmaWidePlan WgmmaTmaRneOperands.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import ContractBoundsPrinter NormalizedPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition gfr_shape (recipe:gm_recipe) rows : gt_shape :=
  let source:=wg_recipe_shape recipe rows in
  {|gt_rows_cap:=gt_rows_cap source;gt_columns:=gt_columns source;gt_pitch:=gt_pitch source;
    gt_arith:=GtTf32;gt_operands:=gt_operands source;gt_mask:=gt_mask source|}.

Definition gfr_source_recipeb recipe :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtFma,GtMaskNone=>let f:=gm_form_of (gmr_syntax recipe) in negb (gf_at f) && negb (gf_ab f) && negb (gf_batched f)
  | _,_=>false end.

(** The column-cluster route needs pairs of 128-column tiles for odd
    numbers of row tiles. Otherwise prefer 256 columns unless splitting
    the wave tail into 128-column tiles reduces the maximum work per CTA. *)
Definition gfr_narrowb shape grid :=
  let m:=gt_rows_cap shape in let n:=gt_columns shape in
  let wide:=((m+127)/128)*(n/256) in
  negb (Nat.eqb (n mod 256) 0) || negb (Nat.eqb (m mod 256) 0) ||
  ((2*wide+grid-1)/grid <? 2*((wide+grid-1)/grid))%nat.

Definition gfr_half_shapeb shape :=
  Nat.eqb (gt_rows_cap shape) 128 && Nat.eqb (gt_pitch shape) wrn_deep_depth.

Definition gfr_depthb shape :=
  (gt_pitch shape<=?ww_kact_limit false)%nat || gfr_half_shapeb shape.

Definition gfr_shapes_with_depth (depthb:gt_shape->bool) (shape:gt_shape) (a b c:Z) (grid:nat) :=
  let m:=gt_rows_cap shape in let n:=gt_columns shape in let k:=gt_pitch shape in
  gt_b_transposed (gt_operands shape) && Nat.eqb (gt_b_pitch (gt_operands shape)) k &&
  (0<?m)%nat && (0<?n)%nat && Nat.eqb (n mod 128) 0 &&
  (0<?k)%nat && Nat.eqb (k mod 32) 0 && depthb shape &&
  (0<?grid)%nat && Nat.eqb (grid mod 2) 0 && (grid<=?65534)%nat &&
  Z.eqb a (tc_fast_z m*tc_fast_z k) && Z.eqb b (tc_fast_z n*tc_fast_z k) &&
  Z.eqb c (tc_fast_z m*tc_fast_z n).

Definition gfr_shapesb := gfr_shapes_with_depth gfr_depthb.

Lemma gfr_deep_geometry : forall shape a b c grid,
  gfr_shapesb shape a b c grid=true ->
  (ww_kact_limit false<gt_pitch shape)%nat ->
  gt_rows_cap shape=128 /\ gt_pitch shape=wrn_deep_depth /\ gfr_narrowb shape grid=true.
Proof.
  intros shape a b c grid Valid Deep.
  assert (Depth:gfr_depthb shape=true).
  { unfold gfr_shapesb,gfr_shapes_with_depth in Valid;repeat rewrite andb_true_iff in Valid;tauto. }
  unfold gfr_depthb in Depth;apply orb_true_iff in Depth as [Small|Large].
  - apply Nat.leb_le in Small;lia.
  - unfold gfr_half_shapeb in Large.
    apply andb_true_iff in Large as [Rows Pitch];apply Nat.eqb_eq in Rows,Pitch.
    repeat split;try assumption.
    unfold gfr_narrowb;rewrite Rows;destruct (Nat.eqb (gt_columns shape mod 256) 0);reflexivity.
Qed.

Definition gfr_make_plan_checked (original:subgroup_native_origin) bits flags sites function grid (half:bool) depthb checked :
    option (ww_print_plan*gm_recipe) :=
  if Z.eqb bits 64 then
  match checked with
  | Some recipe=>
    let p:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
    if gm_origin_matchesb original recipe && gfr_source_recipeb recipe && nth (gpos_c p) flags false then
    match gt_parameter_extent function (gpos_a p),gt_parameter_extent function (gpos_b p),
      gt_parameter_extent function (gpos_c p),gt_site_upper (gpos_rows p) (wf_rows syntax) sites,
      gt_site_upper (gpos_count p) (wf_count syntax) sites with
    | Some a,Some b,Some c,Some m,Some k=>
      let shape:=gfr_shape recipe (Z.to_nat (m-1)) in
      if gfr_shapes_with_depth depthb shape a b c grid && Z.eqb (k-1) (Z.of_nat (gt_pitch shape)) &&
        gt_extents_validb shape (m-1) (k-1) a b c && wg_tma_shapeb shape then
        let params:=subgroup_origin_parameters original in
        let id:=fun position=>fst (nth position params (0,ScalarType Index)) in
        (* The direct printer owns the multicast and store decisions.
           Mode 0: 128x256 (2-WG), Mode 6: 128x128 (2-WG),
           Mode 1: 64x256 (1-WG),  Mode 10: 64x128 (1-WG). *)
        let mode :=
          if half then
            if negb (Nat.eqb (gt_columns shape mod 256) 0) ||
               (negb (gfr_half_shapeb shape) && gfr_narrowb shape grid)
            then 10%Z else 1%Z
          else if gfr_narrowb shape grid then 6%Z else 0%Z in
        Some ({|wwp_split:=false;wwp_mode:=mode;
          wwp_shape:=shape;wwp_grid:=grid;
          wwp_a:=id (gpos_a p);wwp_b:=id (gpos_b p);wwp_c:=id (gpos_c p);
          wwp_rows:=id (gpos_rows p);wwp_count:=id (gpos_count p);
          wwp_a_extent:=a;wwp_b_extent:=b;wwp_c_extent:=c;
          wwp_a_position:=gpos_a p;wwp_b_position:=gpos_b p;wwp_c_position:=gpos_c p;
          wwp_rows_position:=gpos_rows p;wwp_count_position:=gpos_count p|},recipe)
      else None
    | _,_,_,_,_=>None end else None
  | None=>None end else None.

Definition gfr_make_plan_for original bits flags sites function grid half :=
  gfr_make_plan_checked original bits flags sites function grid half gfr_depthb (gm_check_recipe function).

Definition gfr_make_plan original bits flags sites function grid :=
  gfr_make_plan_for original bits flags sites function grid false.

Definition gfr_pipeline_plan_depth target (component:source_pipeline_component target) grid half depthb :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let params:=subgroup_origin_parameters original in
  let schema:=session_schema _ session in
  match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
  | Some sites,Some function=>
    gfr_make_plan_checked original (tc_pipeline_bits target) (native_noalias_mask (map snd params) schema)
      sites function grid half depthb (gm_check_recipe function)
  | _,_=>None end
  else None.

Definition gfr_pipeline_plan_for target component grid half :=
  gfr_pipeline_plan_depth target component grid half gfr_depthb.

Definition gfr_pipeline_plan target component grid := gfr_pipeline_plan_for target component grid false.

Definition gfr_power := 54%Z.
Definition gfr_has_domain powers normals position :=
  existsb (fun clause=>Nat.eqb (premise_argument clause) position && (premise_magnitude_power clause<=?gfr_power)%Z) powers &&
  existsb (fun clause=>Nat.eqb (normal_premise_argument clause) position) normals.

Definition gfr_bind_planned target (gemm consumer:source_pipeline_component target) powers normals
    (planned:option (ww_print_plan*gm_recipe)) :=
  match planned with
  | Some (wide,_)=>if gfr_has_domain powers normals (wwp_a_position wide) &&
    gfr_has_domain powers normals (wwp_b_position wide)
    then gfw_bind_plan target gemm consumer wide else None
  | _=>None end.

Definition gfr_bind target gemm consumer powers normals grid :=
  gfr_bind_planned target gemm consumer powers normals (gfr_pipeline_plan target gemm grid).

Definition gfr_bind_half target gemm consumer powers normals grid :=
  gfr_bind_planned target gemm consumer powers normals (gfr_pipeline_plan_for target gemm grid true).

Definition gfr_caller_check plan values entries :=
  gfw_caller_check plan values entries &&
  match wgn_bound_index values (gfw_rows plan),wgn_bound_index values (gfw_depth plan) with
  | Some rows,Some depth=>Z.eqb rows 0 || Z.eqb depth (Z.of_nat (gt_pitch (wwp_shape (gfw_gemm plan))))
  | _,_=>false end.

Definition gfr_entry := "wide_pointwise_tma_rne".
Definition gfr_register_ring_entry := "wide_pointwise_tma_rne_register".
Definition gfr_maps_with_store plan := wd_rne_maps (gfw_rebind (gfw_gemm plan)).
Definition gfr_maps_register_ring plan :=
  wd_tma_maps_with (gfw_rebind (gfw_gemm plan)) false false true.
Definition gfr_tensor_maps plan := gfr_maps_with_store plan false.

(** Adjacent column reads can use one aligned two-word load. Full-index
    loads use the same coordinates as the ordinary pointwise publication. *)
Fixpoint gfr_column_reads column instructions : option (list (nat*nat)) :=
  match instructions with
  | []=>Some []
  | LoadInstruction id view [index]::rest=>
    if option_nat_eqb column (Some index) then
      option_map (cons (id,view)) (gfr_column_reads column rest) else None
  | LoadInstruction _ _ _::_=>None
  | _::rest=>gfr_column_reads column rest
  end.

Definition gfr_column_word tag id element :=
  ww_name (tag++"_col_"++wg_n id++"_"++wg_n element).

Definition gfr_column_load plan tag base (read:nat*nat) :=
  let '(id,view):=read in
  let pair:=ww_name (tag++"_pair_"++wg_n id) in
  match gfw_load_type plan view with
  | Some ty=>ww_line (pair++" = vector.load "++gfw_view_name plan view++"["++base++
      "] {alignment = 8} : "++ty++", vector<2xf32>") ++
    ww_each (fun e=>ww_line (gfr_column_word tag id e++" = vector.extract "++pair++"["++wg_n e++
       "] : f32 from vector<2xf32>")) 2
  | None=>"" end.

Definition gfr_print_pair plan tag column index a b : option (string*string*string) :=
  let tail:=gfw_tail plan in
  let reads:=match gfr_column_reads (gf_column tail) (gf_instructions tail) with
             | Some checked=>checked | None=>[] end in
  let column1:=ww_name (tag++"epc1") in let index1:=ww_name (tag++"epi1") in
  let loaded e id:=if existsb (fun read=>Nat.eqb (fst read) id) reads
     then Some (gfr_column_word tag id e) else None in
  let text e word col address:=gfw_print_body_with plan (tag++"_e"++wg_n e) word col address (loaded e) in
  match text 0 a column index,text 1 b column1 index1 with
  | Some (first,aw),Some (second,bw)=>
    Some (ww_idx "addi" column1 column (ww_c 1) ++ ww_idx "addi" index1 index (ww_c 1) ++
      tc_join (map (gfr_column_load plan tag column) reads) ++ first ++ second,aw,bw)
  | _,_=>None end.

Definition gfr_publication plan : ww_pair_publication :=
  fun tag _ column index a b=>
    (* The native preflight checks this same printer. SSA spellings do not
       affect the instruction or view checks. *)
    match gfr_print_pair plan tag column index a b with
    | Some text=>text | None=>("","","") end.

Definition gfr_column_output plan (reads:list (nat*nat)) tag column0 column1 rowtag j half source :=
  let wide:=gfw_rebind (gfw_gemm plan) in
  let pair:=tag++"_r"++wg_n half in
  let reg:=(4*j+2*half)%nat in
  let index:=ww_name (pair++"index") in
  let word i:=ww_name (pair++"a"++wg_n i) in
  let loaded e id:=if existsb (fun read=>Nat.eqb (fst read) id) reads
     then Some (gfr_column_word tag id e) else None in
  let text e column address:=gfw_print_body_with plan (pair++"_e"++wg_n e) (word e) column address (loaded e) in
  let index1:=ww_name (pair++"index1") in
  match text 0 column0 index,text 1 column1 index1 with
  | Some (first,a),Some (second,b)=>
    ww_idx "addi" index (ww_name (rowtag++"base")) column0 ++
    ww_idx "addi" index1 index (ww_c 1) ++
    ww_each (fun e=>ww_line (word e++" = llvm.extractvalue "++source++"["++wg_n (reg+e)++
      "] : "++ww_struct false (wwp_narrow wide))) 2 ++ first ++ second ++
    ww_line (ww_name (pair++"v")++" = vector.from_elements "++a++", "++b++" : vector<2xf32>") ++
    ww_line ("vector.store "++ww_name (pair++"v")++", "++normalized_ssa 2++"["++index++
      "] {alignment = 8} : memref<"++normalized_decimal (wwp_c_extent wide)++"xf32>, vector<2xf32>")
  | _,_=>"" end.

(** Keep at most four column pairs' readonly operands live during the two
    row-half stores. The pair indices span the existing 256-column fragment. *)
Definition gfr_column_pair_packets : list (list nat) :=
  map (fun packet=>seq (4*packet) 4) (seq 0 8).

Lemma gfr_column_pair_packets_cover :
  List.concat gfr_column_pair_packets = seq 0 32.
Proof. reflexivity. Qed.

Lemma gfr_column_pair_packets_unique : NoDup (List.concat gfr_column_pair_packets).
Proof. rewrite gfr_column_pair_packets_cover. apply seq_NoDup. Qed.

Definition gfr_column_publication plan reads packeted source :=
  let wide:=gfw_rebind (gfw_gemm plan) in let shape:=wwp_shape wide in
  let rowtag:=fun h=>"rner"++wg_n h in
  ww_idx "addi" (ww_name "rnerow") (ww_name "row0") (ww_name "w16g") ++
  ww_idx "addi" (ww_name "rnecol") (ww_name "col0") (ww_name "q2") ++
  ww_each (fun h=>let r:=rowtag h in
    ww_idx "addi" (ww_name (r++"row")) (ww_name "rnerow") (ww_c (8*h)) ++
    ww_cmp "ult" (ww_name (r++"ok")) (ww_name (r++"row")) (ww_rows wide) "index" ++
    ww_idx "muli" (ww_name (r++"base")) (ww_name (r++"row")) (ww_c (gt_columns shape))) 2 ++
  let tag:=fun j=>"rnec"++wg_n j in
  let col0:=fun j=>ww_name (tag j++"c0") in
  let col1:=fun j=>ww_name (tag j++"c1") in
  let load:=fun j=>
    ww_idx "addi" (col0 j) (ww_name "rnecol") (ww_c (8*j)) ++
    ww_idx "addi" (col1 j) (col0 j) (ww_c 1) ++
    tc_join (map (gfr_column_load plan (tag j) (col0 j)) reads) in
  let publish:=fun pairs=>
    tc_join (map load pairs) ++ ww_each (fun h=>
    ww_line ("scf.if "++ww_name (rowtag h++"ok")++" {") ++
    tc_join (map (fun j=>gfr_column_output plan reads (tag j) (col0 j) (col1 j) (rowtag h) j h source) pairs) ++
    ww_line "}") 2 in
  if packeted && Nat.eqb (wd_width wide) 256 && Nat.leb 2 (List.length reads)
  then tc_join (map publish gfr_column_pair_packets)
  else publish (seq 0 (wd_width wide/8)).

Definition gfr_column_firstb wide :=
  negb (wwp_narrow wide) && negb (wd_cluster_columns wide) && negb (wd_half_rows wide).

Lemma gfr_column_first_geometry : forall wide,
  gfr_column_firstb wide=true ->
  wwp_narrow wide=false /\ wd_cluster_columns wide=false /\ wd_half_rows wide=false.
Proof.
  intros wide Check;unfold gfr_column_firstb in Check.
  repeat rewrite andb_true_iff in Check.
  repeat rewrite negb_true_iff in Check.
  tauto.
Qed.

Definition gfr_schedule_refused wide store column_first unroll :=
  (column_first && (store || negb (gfr_column_firstb wide))) ||
  (unroll && negb (wd_rne_unrollb wide (wd_rne_stores wide store))).

(** These are the immutable source, matrix geometry and source precision
    that the emitted sampler uses. The input contract is a separate premise. *)
Theorem gfr_make_plan_for_source : forall original bits flags sites function grid half plan recipe,
  gfr_make_plan_for original bits flags sites function grid half=Some (plan,recipe) ->
  gm_check_recipe function=Some recipe /\ gm_origin_matchesb original recipe=true /\
  gfr_source_recipeb recipe=true /\ gmr_arith recipe=GtFma /\
  wwp_shape plan=gfr_shape recipe (gt_rows_cap (wwp_shape plan)) /\
  gt_arith (wwp_shape plan)=GtTf32 /\
  (half=false -> wwp_narrow plan=gfr_narrowb (wwp_shape plan) grid) /\
  wwp_grid plan=grid /\ gfr_shapesb (wwp_shape plan) (wwp_a_extent plan) (wwp_b_extent plan) (wwp_c_extent plan) grid=true /\
  (half=true -> wd_half_rows plan=true).
Proof.
  intros original bits flags sites function grid half plan recipe Check;unfold gfr_make_plan_for,gfr_make_plan_checked in Check.
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (gm_check_recipe function) as [found|] eqn:Recipe;[|discriminate].
  destruct (gm_origin_matchesb original found && gfr_source_recipeb found && _) eqn:Origin;[|discriminate].
  repeat rewrite andb_true_iff in Origin;destruct Origin as [[Match Kind] NoAlias].
  destruct (gt_parameter_extent function (gpos_a (gmr_positions found)));[|discriminate].
  destruct (gt_parameter_extent function (gpos_b (gmr_positions found)));[|discriminate].
  destruct (gt_parameter_extent function (gpos_c (gmr_positions found)));[|discriminate].
  destruct (gt_site_upper (gpos_rows (gmr_positions found)) (wf_rows (gmr_syntax found)) sites);[|discriminate].
  destruct (gt_site_upper (gpos_count (gmr_positions found)) (wf_count (gmr_syntax found)) sites);[|discriminate].
  match type of Check with (if ?admitted then _ else _)=_ => destruct admitted eqn:Shape;[|discriminate] end.
  repeat rewrite andb_true_iff in Shape;destruct Shape as [[[Geometry _] _] _].
  injection Check as <- <-;repeat split;try assumption;try reflexivity.
  - unfold gfr_source_recipeb in Kind;destruct (gmr_arith found);try discriminate;reflexivity.
  - intros ->;unfold wwp_narrow;cbn [wwp_mode]. now destruct (gfr_narrowb _ _).
  - intros ->;unfold wd_half_rows;cbn [wwp_mode].
    destruct (negb _ || _); rewrite !orb_true_r; reflexivity.
Qed.

Theorem gfr_make_plan_source : forall original bits flags sites function grid plan recipe,
  gfr_make_plan original bits flags sites function grid=Some (plan,recipe) ->
  gm_check_recipe function=Some recipe /\ gm_origin_matchesb original recipe=true /\
  gfr_source_recipeb recipe=true /\ gmr_arith recipe=GtFma /\
  wwp_shape plan=gfr_shape recipe (gt_rows_cap (wwp_shape plan)) /\
  gt_arith (wwp_shape plan)=GtTf32 /\ wwp_narrow plan=gfr_narrowb (wwp_shape plan) grid /\ wwp_grid plan=grid /\
  gfr_shapesb (wwp_shape plan) (wwp_a_extent plan) (wwp_b_extent plan) (wwp_c_extent plan) grid=true.
Proof.
  intros original bits flags sites function grid plan recipe Check.
  destruct (gfr_make_plan_for_source _ _ _ _ _ _ false _ _ Check) as (A & B & C & D & E & F & G & H & I & _).
  repeat split; try assumption; exact (G eq_refl).
Qed.

Lemma gfr_make_half_threads : forall original bits flags sites function grid plan recipe,
  gfr_make_plan_for original bits flags sites function grid true=Some (plan,recipe) ->
  wd_rne_threads plan=256.
Proof.
  intros original bits flags sites function grid plan recipe Check.
  destruct (gfr_make_plan_for_source _ _ _ _ _ _ true _ _ Check) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Half).
  unfold wd_rne_threads; rewrite (Half eq_refl); reflexivity.
Qed.

Theorem gfr_bound_source : forall target gemm consumer powers normals grid plan,
  gfr_bind target gemm consumer powers normals grid=Some plan ->
  let wide:=gfw_gemm plan in
  let origin:=source_api_native_origin target (pipeline_session _ consumer) in
  (exists recipe,gfr_pipeline_plan target gemm grid=Some (wide,recipe)) /\
  gfr_has_domain powers normals (wwp_a_position wide)=true /\
  gfr_has_domain powers normals (wwp_b_position wide)=true /\
  gf_decode_tail (gt_columns (wwp_shape wide)) (subgroup_origin_body origin)=Some (gfw_tail plan) /\
  nth_error (pipeline_arguments _ gemm) (wwp_c_position wide)=Some (PipelineArgument (gfw_intermediate plan)).
Proof.
  intros target gemm consumer powers normals grid plan Bound;unfold gfr_bind,gfr_bind_planned in Bound.
  destruct (gfr_pipeline_plan target gemm grid) as [[wide recipe]|] eqn:Producer;[|discriminate].
  destruct (gfr_has_domain powers normals (wwp_a_position wide) &&
            gfr_has_domain powers normals (wwp_b_position wide)) eqn:Domain;[|discriminate].
  apply andb_true_iff in Domain as [A B].
  destruct (gfw_bind_plan_decodes _ _ _ _ _ Bound) as [<- [_ [_ [Tail Output]]]].
  split;[now exists recipe|repeat split;assumption].
Qed.

Lemma gfr_domain_from_source_contract : forall powers normals position iw cfg ctx memory values view index raw,
  gfr_has_domain powers normals position=true ->
  value_premises_valid iw cfg ctx memory values powers ->
  normal_premises_valid iw cfg ctx memory values normals ->
  argument_view values position=Some view ->
  premise_word iw cfg ctx memory view index=Some raw ->
  wrn_rawb raw=true.
Proof.
  intros powers normals position iw cfg ctx memory values view index raw Domain Values Normals View Read.
  unfold gfr_has_domain in Domain;apply andb_true_iff in Domain as [ValuesAdmitted NormalsAdmitted].
  apply existsb_exists in ValuesAdmitted as [power [ListedPower Power]].
  apply existsb_exists in NormalsAdmitted as [normal [ListedNormal Normal]].
  apply andb_true_iff in Power as [PArg Magnitude].
  apply Nat.eqb_eq in PArg,Normal;apply Z.leb_le in Magnitude.
  unfold value_premises_valid in Values;rewrite Forall_forall in Values.
  unfold normal_premises_valid in Normals;rewrite Forall_forall in Normals.
  destruct (Values _ ListedPower) as [av [Av Finite]].
  destruct (Normals _ ListedNormal) as [nv [Nv NoSubnormal]].
  rewrite PArg,View in Av;injection Av as <-.
  rewrite Normal,View in Nv;injection Nv as <-.
  eapply wrn_value_domain;[exact Magnitude|eapply Finite|eapply NoSubnormal];exact Read.
Qed.

Lemma gfr_caller_active_depth : forall plan values entries,
  gfr_caller_check plan values entries=true ->
  gfw_caller_check plan values entries=true /\
  exists rows depth,wgn_bound_index values (gfw_rows plan)=Some rows /\
    wgn_bound_index values (gfw_depth plan)=Some depth /\
    (rows=0%Z \/ depth=Z.of_nat (gt_pitch (wwp_shape (gfw_gemm plan)))).
Proof.
  intros plan values entries Check;unfold gfr_caller_check in Check;apply andb_true_iff in Check as [Caller Depth].
  split;[exact Caller|].
  destruct (wgn_bound_index values (gfw_rows plan));
    destruct (wgn_bound_index values (gfw_depth plan));try discriminate.
  rewrite orb_true_iff,!Z.eqb_eq in Depth;do 2 eexists;repeat split;try reflexivity;exact Depth.
Qed.

Lemma gfr_local_tma_k4_activity : forall plan values entries,
  wd_midshape_unclusteredb (gfw_rebind (gfw_gemm plan))=true ->
  gfr_caller_check plan values entries=true ->
  exists rows depth,wgn_bound_index values (gfw_rows plan)=Some rows /\
    wgn_bound_index values (gfw_depth plan)=Some depth /\
    (rows=0%Z \/ Z.to_nat depth/32=4*128).
Proof.
  intros plan values entries Shape Caller.
  destruct (gfr_caller_active_depth _ _ _ Caller) as [_ [rows [depth [Rows [Depth Activity]]]]].
  pose proof (wd_midshape_local_k4_schedule _ Shape) as [_ [Chunks _]].
  exists rows,depth. split;[exact Rows|]. split;[exact Depth|].
  destruct Activity as [Zero|Full];[now left|].
  right. rewrite Full,Nat2Z.id. exact Chunks.
Qed.

Lemma gfr_column_reads_sound : forall instructions column reads,
  gfr_column_reads column instructions=Some reads ->
  forall id view indices,In (LoadInstruction id view indices) instructions ->
  exists c,column=Some c /\ indices=[c] /\ In (id,view) reads.
Proof.
  induction instructions as [|head rest IH];intros column reads Checked id view indices Member;[contradiction|].
  destruct head as [|dst operand subs| | | | | | | | | |];
    try (cbn in Checked;destruct Member as [Impossible|Later];[discriminate|eapply IH; eassumption]).
  cbn [gfr_column_reads] in Checked.
  destruct subs as [|j [|k is]];try discriminate.
  destruct column as [c|];[|discriminate].
  cbn [option_nat_eqb] in Checked.
  destruct (Nat.eqb_spec c j) as [->|Diff].
  - destruct (gfr_column_reads (Some j) rest) as [tail|] eqn:Tail;[|discriminate].
    injection Checked as <-. destruct Member as [Previous|Later].
    + inversion Previous;subst. eexists;split;[reflexivity|]. split;[reflexivity|]. now left.
    + destruct (IH _ _ Tail _ _ _ Later) as [shared [Same [Sub Read]]].
      exists shared;split;[exact Same|]. split;[exact Sub|]. now right.
  - discriminate.
Qed.

(** Shared wide TMA-RNE GEMM launch metadata (used by direct-RNE GEMM and ordered row pipelines). *)
Definition orp_gemm_entry := "wide_tma_rne_gemm".
Definition orp_small_entry := "wide_tma_rne_small_tn".
Definition orp_wide_maps_with_store wide store := wd_rne_maps (gfw_rebind wide) store.
Definition orp_wide_maps wide := orp_wide_maps_with_store wide false.
Definition orp_wide_maps_six_stage wide := wd_tma_maps_with (gfw_rebind wide) false false true.
