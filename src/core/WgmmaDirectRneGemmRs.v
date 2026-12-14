(** Register-A direct RNE GEMM (#1384), an opt-in `direct-staged` variant.

    It binds an ordered FP32 GEMM source whose operands are both untransposed
    (NN, C = A B with B [K, N]) or both transposed (TT, C = A^T B^T with A
    [K, M], B [N, K]). The kernel reads one MN-major operand X ([K, P]) from
    registers and one K-major operand Y ([Q, K]) through the packed RNE map:
    TT has X = A, Y = B and D = C; NN swaps them (X = B, Y = A, D = C^T) and
    serves only a caller with all rows or none active. The kernel shape is
    the TN shape [P, Q, K] the direct printer reads, with the column-first K4
    clustered wide schedule. Operand geometry and rounding:
    analyses/wgmma/WgmmaRegisterA.v. *)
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
From Kcert.Emit Require Import ContractBoundsPrinter NormalizedPrinter Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter OrderedGemmEpilogueText.
From Kcert.Analyses.wgmma Require Import WgmmaRegisterA.
From Kcert.Core Require Import WgmmaTmaRnePointwise WgmmaDirectRneGemm WgmmaOrderedRowPlan.
From Kcert.Analyses.plans Require Import OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import WgmmaRnaDirectPrinter OrderedGemmEpilogueText.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate GemmEpilogueRecipe.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition gfr_rs_recipeb recipe :=
  match gmr_arith recipe with
  | GtFma=>let f:=gm_form_of (gmr_syntax recipe) in
    negb (gf_ab f) && Bool.eqb (gf_at f) (gf_bt f) &&
    (* a batched B (#3) only on unmasked NN *)
    (negb (gf_batched f) || (negb (gf_at f) && match gm_mask_of (gmr_syntax recipe) with GtMaskNone=>true | _=>false end)) &&
    (* a triangular mask (#14, #15) only on NN, which publishes D = C^T *)
    match gm_mask_of (gmr_syntax recipe) with GtMaskNone=>true | _=>negb (gf_at f) end
  | _=>false end.

(** NN publishes the transpose of the kernel's D. *)
Definition gfr_rs_swap recipe := negb (gf_at (gm_form_of (gmr_syntax recipe))).

Definition gfr_rs_kernel_shape (P Q K:nat) (mask:gt_mask_kind) : gt_shape :=
  {|gt_rows_cap:=P;gt_columns:=Q;gt_pitch:=K;gt_arith:=GtTf32;
    gt_operands:={|gt_a_transposed:=false;gt_b_transposed:=true;gt_b_pitch:=K;gt_batch_rows:=0;
      gt_batch_stride:=0;gt_a_batched:=false;gt_a_batch_stride:=0;gt_batch_shift:=false|};
    gt_mask:=mask|}.

(** The source layout: NN reads A [M, K] at pitch K and B [K, N]; TT reads
    A [K, M] at pitch M and B [N, K] at pitch K. *)
Definition gfr_rs_layoutb (s:gt_shape) (swap:bool) (K:nat) :=
  let ops:=gt_operands s in
  if swap then negb (gt_a_transposed ops) && negb (gt_b_transposed ops) && Nat.eqb (gt_pitch s) K
  else gt_a_transposed ops && gt_b_transposed ops && Nat.eqb (gt_pitch s) (gt_rows_cap s) &&
    Nat.eqb (gt_b_pitch ops) K.

(** A batched kernel shape records the batch rows [RB] of its Q (A's) rows. *)
Definition gfr_rs_batched (ks:gt_shape) (RB:nat) : gt_shape :=
  {|gt_rows_cap:=gt_rows_cap ks;gt_columns:=gt_columns ks;gt_pitch:=gt_pitch ks;gt_arith:=gt_arith ks;
    gt_operands:={|gt_a_transposed:=false;gt_b_transposed:=true;gt_b_pitch:=gt_pitch ks;gt_batch_rows:=RB;
      gt_batch_stride:=0;gt_a_batched:=false;gt_a_batch_stride:=0;gt_batch_shift:=false|};
    gt_mask:=gt_mask ks|}.
(** The batched B: whole 256-row Q tiles per batch, B batches [K N] words
    apart, and [Q / RB] of them in B's view. *)
Definition gfr_rs_batchb (s:gt_shape) (RB K:nat) (xa:Z) :=
  Nat.eqb RB 0 ||
  (Nat.eqb (RB mod 256) 0 && Nat.eqb (gt_rows_cap s mod RB) 0 &&
   Nat.eqb (gt_batch_stride (gt_operands s)) (K*gt_columns s) &&
   Z.eqb xa (tc_fast_z (gt_rows_cap s/RB)*tc_fast_z K*tc_fast_z (gt_columns s))%Z).

(** A Q tile [256 w, 256 w + 256) lies in one batch of [RB = 256 u] rows. *)
Lemma gfr_rs_tile_one_batch : forall u w j,0<u -> j<256 ->
  (256*w+j)/(256*u)=(256*w)/(256*u).
Proof.
  intros u w j U J.
  pose proof (Nat.div_mod w u ltac:(lia)) as D. pose proof (Nat.mod_upper_bound w u ltac:(lia)) as M.
  rewrite <- (Nat.div_unique (256*w+j) (256*u) (w/u) (256*(w mod u)+j)) by nia.
  rewrite <- (Nat.div_unique (256*w) (256*u) (w/u) (256*(w mod u))) by nia.
  reflexivity.
Qed.
(** The K depth of the column-first schedule: whole K4 groups, or (#1384,
    L1 #7 and #9) a short K of one, two or three chunks on an unmasked,
    unbatched shape, which [wd_rs_short] prints with one partial group per tile. *)
Definition gfr_rs_k4b (ks:gt_shape) := (128<=?gt_pitch ks)%nat && Nat.eqb (gt_pitch ks mod 128) 0.
Definition gfr_rs_shortb (ks:gt_shape) :=
  (0<?gt_pitch ks)%nat && (gt_pitch ks<?128)%nat && Nat.eqb (gt_pitch ks mod 32) 0 &&
  match gt_mask ks with GtMaskNone=>true | _=>false end.
Definition gfr_rs_depthb (ks:gt_shape) := gfr_rs_k4b ks || gfr_rs_shortb ks.
Lemma gfr_rs_mask_none : forall m,match m with GtMaskNone=>true | _=>false end=true -> m=GtMaskNone.
Proof. intros m H;destruct m;[reflexivity|discriminate|discriminate]. Qed.

(** The column-first K4 wide schedule: whole 256-row cluster pairs, no
    narrow split, four chunk groups (or one short group). *)
Definition gfr_rs_geometryb (ks:gt_shape) grid :=
  Nat.eqb (gt_rows_cap ks mod 256) 0 && negb (gfr_narrowb ks grid) &&
  gfr_rs_depthb ks &&
  (* a masked shape lists its pairs nonzero-first ([wra_tri_order_sound]) *)
  match gt_mask ks with
  | GtMaskNone=>true
  | mask=>wra_tri_orderb mask (gt_rows_cap ks/256) (gt_columns ks/256) end.

(** The printed kernel shape facts, restated for the theorem below. *)
Definition gfr_rs_kernelb (ks:gt_shape) :=
  gt_b_transposed (gt_operands ks) && Nat.eqb (gt_rows_cap ks mod 256) 0 && Nat.eqb (gt_columns ks mod 256) 0 &&
  gfr_rs_depthb ks.

Definition gfr_make_plan_rs_recipe (original:subgroup_native_origin) bits flags sites function grid (checked:option gm_recipe) :
    option (ww_print_plan*bool) :=
  if Z.eqb bits 64 then
  match checked with
  | Some recipe=>
    let p:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
    if gm_origin_matchesb original recipe && gfr_rs_recipeb recipe && nth (gpos_c p) flags false then
    match gt_parameter_extent function (gpos_a p),gt_parameter_extent function (gpos_b p),
      gt_parameter_extent function (gpos_c p),gt_site_upper (gpos_rows p) (wf_rows syntax) sites,
      gt_site_upper (gpos_count p) (wf_count syntax) sites with
    | Some a,Some b,Some c,Some m,Some k=>
      let s:=gfr_shape recipe (Z.to_nat (m-1)) in
      let swap:=gfr_rs_swap recipe in
      let K:=Z.to_nat (k-1) in
      let mask:=gm_mask_of syntax in
      let ks0:=if swap then gfr_rs_kernel_shape (gt_columns s) (gt_rows_cap s) K mask
              else gfr_rs_kernel_shape (gt_rows_cap s) (gt_columns s) K mask in
      (* a batched B (#3): batch [q / RB] of the kernel's Q rows (A's rows) reads X words [batch K N] on *)
      let RB:=gt_batch_rows (gt_operands s) in
      let ks:=gfr_rs_batched ks0 RB in
      let xa:=if swap then b else a in let yb:=if swap then a else b in
      let xk:=if Nat.eqb RB 0 then xa else (tc_fast_z (gt_rows_cap ks)*tc_fast_z K)%Z in
      if gfr_rs_kernelb ks && ((0<?m)%Z && (0<?k)%Z && gfr_rs_layoutb s swap K &&
        gfr_rs_batchb s RB K xa &&
        gfr_shapesb ks xk yb c grid && gfr_rs_geometryb ks grid &&
        gt_extents_validb s (m-1) (k-1) a b c && wg_tma_shapeb ks0) then
        let params:=subgroup_origin_parameters original in
        let id:=fun position=>fst (nth position params (0,ScalarType Index)) in
        let xp:=if swap then gpos_b p else gpos_a p in let yp:=if swap then gpos_a p else gpos_b p in
        Some ({|wwp_split:=false;wwp_mode:=0%Z;wwp_shape:=ks;wwp_grid:=grid;
          wwp_a:=id xp;wwp_b:=id yp;wwp_c:=id (gpos_c p);
          wwp_rows:=id (gpos_rows p);wwp_count:=id (gpos_count p);
          wwp_a_extent:=xa;wwp_b_extent:=yb;wwp_c_extent:=c;
          wwp_a_position:=xp;wwp_b_position:=yp;wwp_c_position:=gpos_c p;
          wwp_rows_position:=gpos_rows p;wwp_count_position:=gpos_count p|},swap)
      else None
    | _,_,_,_,_=>None end else None
  | None=>None end else None.

Definition gfr_make_plan_rs original bits flags sites function grid :=
  gfr_make_plan_rs_recipe original bits flags sites function grid (gm_check_recipe function).

Definition gfr_pipeline_plan_rs target (component:source_pipeline_component target) grid :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let params:=subgroup_origin_parameters original in
  let schema:=session_schema _ session in
  match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
  | Some sites,Some function=>
    gfr_make_plan_rs original (tc_pipeline_bits target) (native_noalias_mask (map snd params) schema)
      sites function grid
  | _,_=>None end
  else None.

Record drg_rs_plan := {drgr_base:drg_plan; drgr_swap:bool}.

Definition drg_bind_rs target (component:source_pipeline_component target) powers normals grid :=
  match gfr_pipeline_plan_rs target component grid with
  | Some (wide,swap)=>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then option_map (fun base=>{|drgr_base:=base;drgr_swap:=swap|}) (drg_link (pipeline_arguments _ component) wide)
    else None
  | None=>None end.

(** NN serves an empty or complete caller: the source's active rows are the
    kernel's D columns [Q]. TT keeps the direct route's row activity. *)
Definition drg_rs_activity (shape:gt_shape) (swap:bool) rows depth :=
  if swap then
    (Z.eqb rows 0 || Z.eqb rows (tc_fast_z (gt_columns shape))) &&
    (Z.eqb depth (tc_fast_z (gt_pitch shape)) ||
     (Z.eqb rows 0 && (0<=?depth)%Z && (depth<=?tc_fast_z (gt_pitch shape))%Z))
  else drg_activity shape rows depth.

Definition drg_rs_caller_check plan values entries :=
  let base:=drgr_base plan in let wide:=drg_wide base in
  match wgn_bound_index values (drg_rows base),wgn_bound_index values (drg_depth base),
        wgn_view_bytes entries values (drg_a base) (Z.to_nat (wwp_a_extent wide)),
        wgn_view_bytes entries values (drg_b base) (Z.to_nat (wwp_b_extent wide)),
        wgn_view_bytes entries values (drg_c base) (Z.to_nat (wwp_c_extent wide)) with
  | Some rows,Some depth,Some a,Some b,Some c=>
    drg_rs_activity (wwp_shape wide) (drgr_swap plan) rows depth &&
    wgn_ranges_separate c a && wgn_ranges_separate c b
  | _,_,_,_,_=>false end.

(** Without [swap] the check is the direct route's caller check. *)
Lemma drg_rs_caller_check_tt : forall plan values entries,drgr_swap plan=false ->
  drg_rs_caller_check plan values entries=drg_caller_check (drgr_base plan) values entries.
Proof. intros plan values entries Swap;unfold drg_rs_caller_check,drg_rs_activity;rewrite Swap;reflexivity. Qed.

Definition drg_rs_entry := "wide_tma_rne_gemm_rs".
Definition drg_rs_arguments plan := drg_arguments (drgr_base plan).
Definition drg_rs_maps plan := wd_rs_maps (gfw_rebind (drg_wide (drgr_base plan))).

Theorem drg_bind_rs_sound : forall target component powers normals grid plan,
  drg_bind_rs target component powers normals grid=Some plan ->
  gfr_pipeline_plan_rs target component grid=Some (drg_wide (drgr_base plan),drgr_swap plan) /\
  gfr_has_domain powers normals (wwp_a_position (drg_wide (drgr_base plan)))=true /\
  gfr_has_domain powers normals (wwp_b_position (drg_wide (drgr_base plan)))=true /\
  wgn_pointer_arg (pipeline_arguments _ component) (wwp_c_position (drg_wide (drgr_base plan)))=
    Some (drg_c (drgr_base plan)).
Proof.
  intros target component powers normals grid plan Bind;unfold drg_bind_rs in Bind.
  destruct (gfr_pipeline_plan_rs target component grid) as [[wide swap]|] eqn:Plan;[|discriminate].
  destruct (_ && _) eqn:Powers;[|discriminate]. apply andb_true_iff in Powers as [A B].
  destruct (drg_link (pipeline_arguments _ component) wide) as [base|] eqn:Link;[|discriminate].
  injection Bind as <-. simpl.
  destruct (drg_link_sound _ _ _ Link) as [Wide C].
  rewrite Wide. auto.
Qed.

(** The admitted kernel shape is the column-first K4 wide shape the printer
    and the RNE B map expect. *)
(** A masked kernel shape comes only from an NN source. *)
Theorem gfr_rs_recipe_mask_nn : forall recipe,gfr_rs_recipeb recipe=true ->
  gm_mask_of (gmr_syntax recipe)<>GtMaskNone -> gfr_rs_swap recipe=true.
Proof.
  intros recipe Check Masked;unfold gfr_rs_recipeb in Check;unfold gfr_rs_swap.
  destruct (gmr_arith recipe);try discriminate.
  repeat rewrite andb_true_iff in Check;destruct Check as [_ Mask].
  destruct (gm_mask_of (gmr_syntax recipe));[contradiction|exact Mask|exact Mask].
Qed.

Theorem gfr_make_plan_rs_shape : forall original bits flags sites function grid wide swap,
  gfr_make_plan_rs original bits flags sites function grid=Some (wide,swap) ->
  wwp_mode wide=0%Z /\ gt_b_transposed (gt_operands (wwp_shape wide))=true /\
  gt_rows_cap (wwp_shape wide) mod 256=0 /\ gt_columns (wwp_shape wide) mod 256=0 /\
  ((gt_pitch (wwp_shape wide) mod 128=0 /\ 128<=gt_pitch (wwp_shape wide)) \/
   (gt_pitch (wwp_shape wide) mod 32=0 /\ 0<gt_pitch (wwp_shape wide)<128 /\
    gt_mask (wwp_shape wide)=GtMaskNone)).
Proof.
  intros original bits flags sites function grid wide swap Plan;unfold gfr_make_plan_rs,gfr_make_plan_rs_recipe in Plan.
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (gm_check_recipe function) as [recipe|];[|discriminate].
  destruct (_ && _ && _);[|discriminate].
  repeat match type of Plan with
    | context[match ?x with Some _=>_ | None=>_ end]=>destruct x;[|discriminate]
    end.
  match type of Plan with context[if ?c then _ else _]=>destruct c eqn:Checks;[|discriminate] end.
  injection Plan as <- <-. cbn [wwp_mode wwp_shape].
  apply andb_true_iff in Checks as [Kernel _].
  unfold gfr_rs_kernelb in Kernel. repeat rewrite andb_true_iff in Kernel.
  destruct Kernel as [[[Bt Rows] Cols] Depth].
  apply Nat.eqb_eq in Rows,Cols.
  repeat split;try assumption.
  unfold gfr_rs_depthb,gfr_rs_k4b,gfr_rs_shortb in Depth.
  apply orb_true_iff in Depth as [K4|Short].
  - apply andb_true_iff in K4 as [Low Aligned];apply Nat.leb_le in Low;apply Nat.eqb_eq in Aligned.
    left;split;assumption.
  - repeat rewrite andb_true_iff in Short;destruct Short as [[[Pos High] Aligned] Mask].
    apply Nat.ltb_lt in Pos,High;apply Nat.eqb_eq in Aligned.
    right;split;[assumption|split;[split;assumption|]].
    exact (gfr_rs_mask_none _ Mask).
Qed.

(** A short-K kernel shape ([wd_rs_short]) has one to three chunks, so its
    single partial group names ring slots 0 .. chunks - 1 only. *)
Theorem gfr_rs_short_chunks : forall ks,gfr_rs_shortb ks=true ->
  1<=gt_pitch ks/32<=3 /\ gt_pitch ks=32*(gt_pitch ks/32) /\ gt_mask ks=GtMaskNone.
Proof.
  intros ks Short;unfold gfr_rs_shortb in Short.
  repeat rewrite andb_true_iff in Short;destruct Short as [[[Pos High] Aligned] Mask].
  apply Nat.ltb_lt in Pos,High;apply Nat.eqb_eq in Aligned.
  assert (E:gt_pitch ks=32*(gt_pitch ks/32)+gt_pitch ks mod 32) by (apply Nat.div_mod;lia).
  rewrite Aligned,Nat.add_0_r in E.
  split;[lia|split;[exact E|]].
  exact (gfr_rs_mask_none _ Mask).
Qed.

(** Every admitted depth is K4-aligned or short, never both. *)
Theorem gfr_rs_depth_exclusive : forall ks,gfr_rs_k4b ks=true -> gfr_rs_shortb ks=false.
Proof.
  intros ks K4;unfold gfr_rs_k4b in K4;unfold gfr_rs_shortb.
  apply andb_true_iff in K4 as [Low _];apply Nat.leb_le in Low.
  destruct (gt_pitch ks<?128)%nat eqn:H;[apply Nat.ltb_lt in H;lia|].
  rewrite andb_false_r;reflexivity.
Qed.

(** ** NT (#16): C = A^T B with A [K, M] and B [K, N]. Both operands are
    MN-major, so a first launch transposes A into a caller workspace W
    [M, K] ([wd_tr_body]; [wra_tr_phases_cover], [wra_tr_transposed]) and the
    register-A NN kernel then reads X = B and Y = W, publishing D = C^T. The
    GEMM plan carries A's source position as its second operand (the word
    source of W); its launch binds the workspace there instead. *)
Definition gfr_nt_recipeb recipe :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtFma,GtMaskNone=>let f:=gm_form_of (gmr_syntax recipe) in
    negb (gf_ab f) && negb (gf_batched f) && gf_at f && negb (gf_bt f)
  | _,_=>false end.

Definition gfr_make_plan_nt (original:subgroup_native_origin) bits flags sites function grid : option ww_print_plan :=
  if Z.eqb bits 64 then
  match gm_check_recipe function with
  | Some recipe=>
    let p:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
    if gm_origin_matchesb original recipe && gfr_nt_recipeb recipe && nth (gpos_c p) flags false then
    match gt_parameter_extent function (gpos_a p),gt_parameter_extent function (gpos_b p),
      gt_parameter_extent function (gpos_c p),gt_site_upper (gpos_rows p) (wf_rows syntax) sites,
      gt_site_upper (gpos_count p) (wf_count syntax) sites with
    | Some a,Some b,Some c,Some m,Some k=>
      let s:=gfr_shape recipe (Z.to_nat (m-1)) in
      let K:=Z.to_nat (k-1) in let M:=gt_rows_cap s in let N:=gt_columns s in
      let ks:=gfr_rs_kernel_shape N M K GtMaskNone in
      let w:=(tc_fast_z M*tc_fast_z K)%Z in
      if gfr_rs_kernelb ks && ((0<?m)%Z && (0<?k)%Z && Nat.eqb (gt_pitch s) M &&
        gt_a_transposed (gt_operands s) && negb (gt_b_transposed (gt_operands s)) &&
        Z.eqb a w && Nat.eqb (M mod 64) 0 && Nat.eqb (K mod 64) 0 &&
        gfr_shapesb ks b w c grid && gfr_rs_geometryb ks grid &&
        gt_extents_validb s (m-1) (k-1) a b c && wg_tma_shapeb ks) then
        let params:=subgroup_origin_parameters original in
        let id:=fun position=>fst (nth position params (0,ScalarType Index)) in
        Some {|wwp_split:=false;wwp_mode:=0%Z;wwp_shape:=ks;wwp_grid:=grid;
          wwp_a:=id (gpos_b p);wwp_b:=id (gpos_a p);wwp_c:=id (gpos_c p);
          wwp_rows:=id (gpos_rows p);wwp_count:=id (gpos_count p);
          wwp_a_extent:=b;wwp_b_extent:=w;wwp_c_extent:=c;
          wwp_a_position:=gpos_b p;wwp_b_position:=gpos_a p;wwp_c_position:=gpos_c p;
          wwp_rows_position:=gpos_rows p;wwp_count_position:=gpos_count p|}
      else None
    | _,_,_,_,_=>None end else None
  | None=>None end else None.

Definition gfr_pipeline_plan_nt target (component:source_pipeline_component target) grid :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let params:=subgroup_origin_parameters original in
  let schema:=session_schema _ session in
  match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
  | Some sites,Some function=>
    gfr_make_plan_nt original (tc_pipeline_bits target) (native_noalias_mask (map snd params) schema)
      sites function grid
  | _,_=>None end
  else None.

Record drg_nt_plan := {drgt_base:drg_plan; drgt_workspace:nat}.

Definition drg_bind_nt target (component:source_pipeline_component target) powers normals grid workspace :=
  match gfr_pipeline_plan_nt target component grid with
  | Some wide=>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then option_map (fun base=>{|drgt_base:=base;drgt_workspace:=workspace|})
      (drg_link (pipeline_arguments _ component) wide)
    else None
  | None=>None end.

(** The caller: an empty or complete NN activity, A [K M], B, C and the
    workspace [M K] words, the workspace separate from A, B and C, and C
    separate from A and B.  The workspace is the placement's declared f32
    scratch argument (#16), which no source stage reads: wgn_view_bytes
    checks its type (a 32-bit word view), its exact size (one unit-stride
    view of exactly M*K words at offset 0, inside a live allocation), its
    16-byte alignment, and wgn_ranges_separate its disjointness. *)
Definition drg_nt_caller_check plan values entries :=
  let base:=drgt_base plan in let wide:=drg_wide base in let shape:=wwp_shape wide in
  let w:=Z.to_nat (wwp_b_extent wide) in
  match wgn_bound_index values (drg_rows base),wgn_bound_index values (drg_depth base),
        wgn_view_bytes entries values (drg_a base) (Z.to_nat (wwp_a_extent wide)),
        wgn_view_bytes entries values (drg_b base) w,
        wgn_view_bytes entries values (drgt_workspace plan) w,
        wgn_view_bytes entries values (drg_c base) (Z.to_nat (wwp_c_extent wide)) with
  | Some rows,Some depth,Some b,Some a,Some ws,Some c=>
    drg_rs_activity shape true rows depth &&
    wgn_ranges_separate ws a && wgn_ranges_separate ws b && wgn_ranges_separate ws c &&
    wgn_ranges_separate c a && wgn_ranges_separate c b
  | _,_,_,_,_,_=>false end.

Definition drg_nt_transpose_entry := "nt_transpose_tile".
Definition drg_nt_transpose_grid plan :=
  let shape:=wwp_shape (drg_wide (drgt_base plan)) in wd_tr_grid (gt_columns shape) (gt_pitch shape).
Definition drg_nt_transpose_arguments plan :=
  [PipelineArgument (drg_b (drgt_base plan));PipelineArgument (drgt_workspace plan)].
Definition drg_nt_gemm_arguments plan :=
  let base:=drgt_base plan in
  [PipelineArgument (drg_a base);PipelineArgument (drgt_workspace plan);PipelineArgument (drg_c base);
   drg_rows base;drg_depth base].
Definition drg_nt_rs_plan plan := {|drgr_base:=drgt_base plan;drgr_swap:=true|}.
Definition drg_nt_maps plan := drg_rs_maps (drg_nt_rs_plan plan).

Theorem drg_bind_nt_sound : forall target component powers normals grid workspace plan,
  drg_bind_nt target component powers normals grid workspace=Some plan ->
  gfr_pipeline_plan_nt target component grid=Some (drg_wide (drgt_base plan)) /\
  drgt_workspace plan=workspace /\
  gfr_has_domain powers normals (wwp_a_position (drg_wide (drgt_base plan)))=true /\
  gfr_has_domain powers normals (wwp_b_position (drg_wide (drgt_base plan)))=true.
Proof.
  intros target component powers normals grid workspace plan Bind;unfold drg_bind_nt in Bind.
  destruct (gfr_pipeline_plan_nt target component grid) as [wide|] eqn:Plan;[|discriminate].
  destruct (_ && _) eqn:Powers;[|discriminate]. apply andb_true_iff in Powers as [A B].
  destruct (drg_link (pipeline_arguments _ component) wide) as [base|] eqn:Link;[|discriminate].
  injection Bind as <-. simpl.
  destruct (drg_link_sound _ _ _ Link) as [Wide _].
  rewrite Wide. auto.
Qed.

(** The admitted NT shape has whole transpose tiles and the register-A
    kernel shape. *)
Theorem gfr_make_plan_nt_shape : forall original bits flags sites function grid wide,
  gfr_make_plan_nt original bits flags sites function grid=Some wide ->
  gfr_rs_kernelb (wwp_shape wide)=true /\ gt_columns (wwp_shape wide) mod 64=0 /\ gt_pitch (wwp_shape wide) mod 64=0.
Proof.
  intros original bits flags sites function grid wide Plan;unfold gfr_make_plan_nt in Plan.
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (gm_check_recipe function) as [recipe|];[|discriminate].
  destruct (_ && _ && _);[|discriminate].
  repeat match type of Plan with
    | context[match ?x with Some _=>_ | None=>_ end]=>destruct x;[|discriminate]
    end.
  match type of Plan with context[if ?c then _ else _]=>destruct c eqn:Checks;[|discriminate] end.
  injection Plan as <-. cbn [wwp_shape].
  apply andb_true_iff in Checks as [Kernel Rest]. repeat rewrite andb_true_iff in Rest.
  destruct Rest as [[[[[[[[[[[_ _] _] _] _] _] Mmod] Kmod] _] _] _] _].
  apply Nat.eqb_eq in Mmod,Kmod. cbn. auto.
Qed.

(** ** Irregular NN (#1384, L1 #8): C = A B with A [M, K], B [K, N] at any
    extents. The rows of A and B are not 16-byte aligned, so a first launch
    copies them into one declared f32 workspace: B' [K', P'] from word 0 and
    A' [Q', K'] after it ([wd_pad_body]; [wra_pad_a_source], [wra_pad_x_source],
    [wra_pad_column_cover]), with P' = up N 256, Q' = up M 256, K' = up K 128
    and the [K' - K] zero words first in K (TF32 eager's residue-first k
    order). The register-A NN kernel then runs on the padded shape [P', Q', K']
    with X = B' and Y = A' (P' rows into the Y view) and publishes only the
    words p < N, q < M of D' = C'^T at C[q N + p] ([wra_pad_publish_index],
    [wra_pad_publish_injective]). The GEMM plan carries B's and A's source
    positions as its operands (their premises); both launches bind the
    workspace in their place. *)
Definition gfr_pad_recipeb recipe :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtFma,GtMaskNone=>let f:=gm_form_of (gmr_syntax recipe) in
    negb (gf_ab f) && negb (gf_batched f) && negb (gf_at f) && negb (gf_bt f)
  | _,_=>false end.

Record gfr_pad_shape := {gps_M:nat; gps_N:nat; gps_K:nat; gps_P:nat; gps_Q:nat; gps_Kp:nat}.
Definition gfr_pad_words s := gps_Kp s*gps_P s+gps_Q s*gps_Kp s.

Definition gfr_make_plan_pad (original:subgroup_native_origin) bits flags sites function grid :
    option (ww_print_plan*gfr_pad_shape) :=
  if Z.eqb bits 64 then
  match gm_check_recipe function with
  | Some recipe=>
    let p:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
    if gm_origin_matchesb original recipe && gfr_pad_recipeb recipe && nth (gpos_c p) flags false then
    match gt_parameter_extent function (gpos_a p),gt_parameter_extent function (gpos_b p),
      gt_parameter_extent function (gpos_c p),gt_site_upper (gpos_rows p) (wf_rows syntax) sites,
      gt_site_upper (gpos_count p) (wf_count syntax) sites with
    | Some a,Some b,Some c,Some m,Some k=>
      let s:=gfr_shape recipe (Z.to_nat (m-1)) in
      let K:=Z.to_nat (k-1) in let M:=gt_rows_cap s in let N:=gt_columns s in
      let P:=wra_pad_up N 256 in let Q:=wra_pad_up M 256 in let Kp:=wra_pad_up K 128 in
      let ks:=gfr_rs_kernel_shape P Q Kp GtMaskNone in
      let w:=tc_fast_z (Kp*P+Q*Kp) in
      if gfr_rs_kernelb ks && ((0<?m)%Z && (0<?k)%Z && gfr_rs_layoutb s true K &&
        Nat.eqb (gt_batch_rows (gt_operands s)) 0 && (0<?M)%nat && (0<?N)%nat && (0<?K)%nat &&
        Z.eqb a (tc_fast_z M*tc_fast_z K) && Z.eqb b (tc_fast_z K*tc_fast_z N) &&
        Z.eqb c (tc_fast_z M*tc_fast_z N) &&
        gfr_shapesb ks (tc_fast_z (Kp*P)) (tc_fast_z (Q*Kp)) (tc_fast_z (P*Q)) grid && gfr_rs_geometryb ks grid &&
        gt_extents_validb s (m-1) (k-1) a b c && wg_tma_shapeb ks) then
        let params:=subgroup_origin_parameters original in
        let id:=fun position=>fst (nth position params (0,ScalarType Index)) in
        Some ({|wwp_split:=false;wwp_mode:=0%Z;wwp_shape:=ks;wwp_grid:=grid;
          wwp_a:=id (gpos_b p);wwp_b:=id (gpos_a p);wwp_c:=id (gpos_c p);
          wwp_rows:=id (gpos_rows p);wwp_count:=id (gpos_count p);
          wwp_a_extent:=w;wwp_b_extent:=w;wwp_c_extent:=c;
          wwp_a_position:=gpos_b p;wwp_b_position:=gpos_a p;wwp_c_position:=gpos_c p;
          wwp_rows_position:=gpos_rows p;wwp_count_position:=gpos_count p|},
          {|gps_M:=M;gps_N:=N;gps_K:=K;gps_P:=P;gps_Q:=Q;gps_Kp:=Kp|})
      else None
    | _,_,_,_,_=>None end else None
  | None=>None end else None.

Definition gfr_pipeline_plan_pad target (component:source_pipeline_component target) grid :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let params:=subgroup_origin_parameters original in
  let schema:=session_schema _ session in
  match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
  | Some sites,Some function=>
    gfr_make_plan_pad original (tc_pipeline_bits target) (native_noalias_mask (map snd params) schema)
      sites function grid
  | _,_=>None end
  else None.

Record drg_pad_plan := {drgp_base:drg_plan; drgp_shape:gfr_pad_shape; drgp_workspace:nat}.

Definition drg_bind_pad target (component:source_pipeline_component target) powers normals grid workspace :=
  match gfr_pipeline_plan_pad target component grid with
  | Some (wide,shape)=>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then option_map (fun base=>{|drgp_base:=base;drgp_shape:=shape;drgp_workspace:=workspace|})
      (drg_link (pipeline_arguments _ component) wide)
    else None
  | None=>None end.

(** The caller: an empty or complete NN activity over A [M K], B [K N], C
    [M N] and the declared f32 workspace of exactly K' P' + Q' K' words
    (type, size, 16-byte alignment: wgn_view_bytes), the workspace separate
    from A, B and C, and C separate from A and B. *)
Definition drg_pad_caller_check plan values entries :=
  let base:=drgp_base plan in let s:=drgp_shape plan in
  match wgn_bound_index values (drg_rows base),wgn_bound_index values (drg_depth base),
        wgn_view_bytes entries values (drg_a base) (gps_K s*gps_N s),
        wgn_view_bytes entries values (drg_b base) (gps_M s*gps_K s),
        wgn_view_bytes entries values (drgp_workspace plan) (gfr_pad_words s),
        wgn_view_bytes entries values (drg_c base) (gps_M s*gps_N s) with
  | Some rows,Some depth,Some b,Some a,Some ws,Some c=>
    (Z.eqb rows 0 || Z.eqb rows (tc_fast_z (gps_M s))) &&
    (Z.eqb depth (tc_fast_z (gps_K s)) ||
     (Z.eqb rows 0 && (0<=?depth)%Z && (depth<=?tc_fast_z (gps_K s))%Z)) &&
    wgn_ranges_separate ws a && wgn_ranges_separate ws b && wgn_ranges_separate ws c &&
    wgn_ranges_separate c a && wgn_ranges_separate c b
  | _,_,_,_,_,_=>false end.

Definition drg_pad_entry := "irregular_pad_operands".
Definition drg_pad_grid plan := let s:=drgp_shape plan in wd_pad_grid (gps_Q s) (gps_Kp s).
Definition drg_pad_arguments plan :=
  [PipelineArgument (drg_b (drgp_base plan));PipelineArgument (drg_a (drgp_base plan));
   PipelineArgument (drgp_workspace plan)].
Definition drg_pad_native plan :=
  let s:=drgp_shape plan in
  wgn_native_module drg_pad_entry
    [normalized_ssa 0++": memref<"++wg_n (gps_M s*gps_K s)++"xf32>";
     normalized_ssa 1++": memref<"++wg_n (gps_K s*gps_N s)++"xf32>";
     normalized_ssa 2++": memref<"++wg_n (gfr_pad_words s)++"xf32>"]
    (drg_pad_grid plan) 256 "" (wd_pad_body (gps_M s) (gps_N s) (gps_K s) (gps_P s) (gps_Q s) (gps_Kp s)).
Definition drg_pad_gemm_arguments plan :=
  let base:=drgp_base plan in
  [PipelineArgument (drgp_workspace plan);PipelineArgument (drgp_workspace plan);PipelineArgument (drg_c base);
   drg_rows base;drg_depth base].
Definition drg_pad_maps plan :=
  let s:=drgp_shape plan in wd_rs_pad_maps (gfw_rebind (drg_wide (drgp_base plan))) (gps_P s+gps_Q s).

Theorem drg_bind_pad_sound : forall target component powers normals grid workspace plan,
  drg_bind_pad target component powers normals grid workspace=Some plan ->
  gfr_pipeline_plan_pad target component grid=Some (drg_wide (drgp_base plan),drgp_shape plan) /\
  drgp_workspace plan=workspace /\
  gfr_has_domain powers normals (wwp_a_position (drg_wide (drgp_base plan)))=true /\
  gfr_has_domain powers normals (wwp_b_position (drg_wide (drgp_base plan)))=true.
Proof.
  intros target component powers normals grid workspace plan Bind;unfold drg_bind_pad in Bind.
  destruct (gfr_pipeline_plan_pad target component grid) as [[wide shape]|] eqn:Plan;[|discriminate].
  destruct (_ && _) eqn:Powers;[|discriminate]. apply andb_true_iff in Powers as [A B].
  destruct (drg_link (pipeline_arguments _ component) wide) as [base|] eqn:Link;[|discriminate].
  injection Bind as <-. simpl.
  destruct (drg_link_sound _ _ _ Link) as [Wide _].
  rewrite Wide. auto.
Qed.

(** The admitted kernel shape is the padded register-A shape of the source
    extents, each padding below one tile ([wra_pad_up_bounds]). *)
Theorem gfr_make_plan_pad_shape : forall original bits flags sites function grid wide s,
  gfr_make_plan_pad original bits flags sites function grid=Some (wide,s) ->
  gfr_rs_kernelb (wwp_shape wide)=true /\ gt_mask (wwp_shape wide)=GtMaskNone /\
  gt_rows_cap (wwp_shape wide)=gps_P s /\ gt_columns (wwp_shape wide)=gps_Q s /\ gt_pitch (wwp_shape wide)=gps_Kp s /\
  gps_P s=wra_pad_up (gps_N s) 256 /\ gps_Q s=wra_pad_up (gps_M s) 256 /\ gps_Kp s=wra_pad_up (gps_K s) 128 /\
  0<gps_M s /\ 0<gps_N s /\ 0<gps_K s.
Proof.
  intros original bits flags sites function grid wide s Plan;unfold gfr_make_plan_pad in Plan.
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (gm_check_recipe function) as [recipe|];[|discriminate].
  destruct (_ && _ && _);[|discriminate].
  repeat match type of Plan with
    | context[match ?x with Some _=>_ | None=>_ end]=>destruct x;[|discriminate]
    end.
  match type of Plan with context[if ?c then _ else _]=>destruct c eqn:Checks;[|discriminate] end.
  injection Plan as <- <-. cbn [wwp_shape gps_M gps_N gps_K gps_P gps_Q gps_Kp].
  apply andb_true_iff in Checks as [Kernel Rest]. repeat rewrite andb_true_iff in Rest.
  destruct Rest as [[[[[[[[[[[[[_ _] _] _] Mp] Np] Kp] _] _] _] _] _] _] _].
  apply Nat.ltb_lt in Mp,Np,Kp.
  repeat split;try assumption;try reflexivity;try lia.
Qed.

(** ** Split K (#1384, L1 #6): C = A B (NN) with a deep K, as two launches.
    The register-A NN kernel runs [tiles0 S] work items: item [w] is tile
    [w mod tiles0] over the K chunks of split [w / tiles0]
    ([wra_split_chunk_cover], [wra_split_chunk_unique]), each split a K / S
    deep contraction within the output budget's depth limit, and stores its
    partial D_s = C_s^T into slab [s] of a declared f32 workspace of S M N
    words ([wra_split_slab_index]). The second launch, [wd_split_reduce_body],
    sums the slabs in the fixed left-fold order s = 0 .. S - 1 in FP32
    ([wra_split_order], [wra_split_reduce_cover]). The summation order differs
    from a sequential K: the result is deterministic but not the RNE
    reference bit for bit (the user's split-K decision, 2026-11-29). *)
Record gfr_split_shape := {gss_M:nat; gss_N:nat; gss_K:nat; gss_S:nat}.
Definition gfr_split_words s := gss_S s*(gss_M s*gss_N s).

Definition gfr_make_plan_split (original:subgroup_native_origin) bits flags sites function grid (S:nat) :
    option (ww_print_plan*gfr_split_shape) :=
  if Z.eqb bits 64 then
  match gm_check_recipe function with
  | Some recipe=>
    let p:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
    if gm_origin_matchesb original recipe && gfr_pad_recipeb recipe && nth (gpos_c p) flags false then
    match gt_parameter_extent function (gpos_a p),gt_parameter_extent function (gpos_b p),
      gt_parameter_extent function (gpos_c p),gt_site_upper (gpos_rows p) (wf_rows syntax) sites,
      gt_site_upper (gpos_count p) (wf_count syntax) sites with
    | Some a,Some b,Some c,Some m,Some k=>
      let s:=gfr_shape recipe (Z.to_nat (m-1)) in
      let K:=Z.to_nat (k-1) in let M:=gt_rows_cap s in let N:=gt_columns s in
      let ks:=gfr_rs_kernel_shape N M K GtMaskNone in
      let kss:=gfr_rs_kernel_shape N M (K/S) GtMaskNone in
      if gfr_rs_kernelb kss && ((0<?m)%Z && (0<?k)%Z && gfr_rs_layoutb s true K &&
        Nat.eqb (gt_batch_rows (gt_operands s)) 0 && (2<=?S)%nat && Nat.eqb (K mod (128*S)) 0 &&
        Z.eqb a (tc_fast_z M*tc_fast_z K) && Z.eqb b (tc_fast_z K*tc_fast_z N) &&
        Z.eqb c (tc_fast_z M*tc_fast_z N) && Nat.eqb ((M*N) mod 1024) 0 &&
        gfr_shapesb kss (tc_fast_z (N*(K/S))) (tc_fast_z (M*(K/S))) (tc_fast_z (N*M)) grid &&
        Nat.eqb (N mod 256) 0 &&
        gt_extents_validb s (m-1) (k-1) a b c && wg_tma_shapeb ks) then
        let params:=subgroup_origin_parameters original in
        let id:=fun position=>fst (nth position params (0,ScalarType Index)) in
        Some ({|wwp_split:=false;wwp_mode:=0%Z;wwp_shape:=ks;wwp_grid:=grid;
          wwp_a:=id (gpos_b p);wwp_b:=id (gpos_a p);wwp_c:=id (gpos_c p);
          wwp_rows:=id (gpos_rows p);wwp_count:=id (gpos_count p);
          wwp_a_extent:=b;wwp_b_extent:=a;wwp_c_extent:=tc_fast_z (S*(M*N));
          wwp_a_position:=gpos_b p;wwp_b_position:=gpos_a p;wwp_c_position:=gpos_c p;
          wwp_rows_position:=gpos_rows p;wwp_count_position:=gpos_count p|},
          {|gss_M:=M;gss_N:=N;gss_K:=K;gss_S:=S|})
      else None
    | _,_,_,_,_=>None end else None
  | None=>None end else None.

Definition gfr_pipeline_plan_split target (component:source_pipeline_component target) grid S :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let params:=subgroup_origin_parameters original in
  let schema:=session_schema _ session in
  match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
  | Some sites,Some function=>
    gfr_make_plan_split original (tc_pipeline_bits target) (native_noalias_mask (map snd params) schema)
      sites function grid S
  | _,_=>None end
  else None.

Record drg_split_plan := {drgs_base:drg_plan; drgs_shape:gfr_split_shape; drgs_workspace:nat}.

Definition drg_bind_split target (component:source_pipeline_component target) powers normals grid S workspace :=
  match gfr_pipeline_plan_split target component grid S with
  | Some (wide,shape)=>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then option_map (fun base=>{|drgs_base:=base;drgs_shape:=shape;drgs_workspace:=workspace|})
      (drg_link (pipeline_arguments _ component) wide)
    else None
  | None=>None end.

(** The caller: an empty or complete NN activity over A [M K], B [K N], C
    [M N] and the declared f32 workspace of exactly S M N words (type, size,
    16-byte alignment), the workspace separate from A, B and C, and C
    separate from A and B. *)
Definition drg_split_caller_layout (tn:bool) plan values entries :=
  let base:=drgs_base plan in let s:=drgs_shape plan in
  match wgn_bound_index values (drg_rows base),wgn_bound_index values (drg_depth base),
        wgn_view_bytes entries values (drg_a base) (if tn then gss_M s*gss_K s else gss_K s*gss_N s),
        wgn_view_bytes entries values (drg_b base) (if tn then gss_N s*gss_K s else gss_M s*gss_K s),
        wgn_view_bytes entries values (drgs_workspace plan) (gfr_split_words s),
        wgn_view_bytes entries values (drg_c base) (gss_M s*gss_N s) with
  | Some rows,Some depth,Some b,Some a,Some ws,Some c=>
    (Z.eqb rows 0 || Z.eqb rows (tc_fast_z (gss_M s))) &&
    (Z.eqb depth (tc_fast_z (gss_K s)) ||
     (Z.eqb rows 0 && (0<=?depth)%Z && (depth<=?tc_fast_z (gss_K s))%Z)) &&
    wgn_ranges_separate ws a && wgn_ranges_separate ws b && wgn_ranges_separate ws c &&
    wgn_ranges_separate c a && wgn_ranges_separate c b
  | _,_,_,_,_,_=>false end.

Definition drg_split_caller_check := drg_split_caller_layout false.

Definition drg_split_gemm_arguments plan :=
  let base:=drgs_base plan in
  [PipelineArgument (drg_a base);PipelineArgument (drg_b base);PipelineArgument (drgs_workspace plan);
   drg_rows base;drg_depth base].
Definition drg_split_maps plan := wd_rs_maps (gfw_rebind (drg_wide (drgs_base plan))).
Definition drg_split_reduce_entry := "split_k_ordered_reduce".
Definition drg_split_reduce_grid plan := let s:=drgs_shape plan in wd_split_reduce_grid (gss_M s*gss_N s).
(** The reduce also takes the caller's rows: it stores nothing for an empty
    caller, whose GEMM launch leaves the workspace unwritten. *)
Definition drg_split_reduce_arguments plan :=
  [PipelineArgument (drgs_workspace plan);PipelineArgument (drg_c (drgs_base plan));drg_rows (drgs_base plan)].
Definition drg_split_reduce_native plan :=
  let s:=drgs_shape plan in
  wgn_native_module drg_split_reduce_entry
    [normalized_ssa 0++": memref<"++wg_n (gfr_split_words s)++"xf32>";
     normalized_ssa 1++": memref<"++wg_n (gss_M s*gss_N s)++"xf32>";normalized_ssa 2++": index"]
    (drg_split_reduce_grid plan) 256 "" (wd_split_reduce_body (gss_M s*gss_N s) (gss_S s)).

(** An empty caller leaves C untouched: the GEMM launch runs [tiles = 0]
    work items, and the reduce launch is bound to the same rows argument and
    guarded by rows <> 0. *)
Theorem drg_split_reduce_reads_rows : forall plan,
  nth_error (drg_split_reduce_arguments plan) 2=Some (drg_rows (drgs_base plan)) /\
  nth_error (drg_split_gemm_arguments plan) 3=Some (drg_rows (drgs_base plan)).
Proof. intros plan;split;reflexivity. Qed.

Theorem drg_bind_split_sound : forall target component powers normals grid S workspace plan,
  drg_bind_split target component powers normals grid S workspace=Some plan ->
  gfr_pipeline_plan_split target component grid S=Some (drg_wide (drgs_base plan),drgs_shape plan) /\
  drgs_workspace plan=workspace /\
  gfr_has_domain powers normals (wwp_a_position (drg_wide (drgs_base plan)))=true /\
  gfr_has_domain powers normals (wwp_b_position (drg_wide (drgs_base plan)))=true.
Proof.
  intros target component powers normals grid S workspace plan Bind;unfold drg_bind_split in Bind.
  destruct (gfr_pipeline_plan_split target component grid S) as [[wide shape]|] eqn:Plan;[|discriminate].
  destruct (_ && _) eqn:Powers;[|discriminate]. apply andb_true_iff in Powers as [A B].
  destruct (drg_link (pipeline_arguments _ component) wide) as [base|] eqn:Link;[|discriminate].
  injection Bind as <-. simpl.
  destruct (drg_link_sound _ _ _ Link) as [Wide _].
  rewrite Wide. auto.
Qed.

(** The admitted split: S >= 2 splits of whole K4 groups, each split's
    kernel shape admitted by the register-A route, and the full-K plan shape. *)
Theorem gfr_make_plan_split_shape : forall original bits flags sites function grid S wide s,
  gfr_make_plan_split original bits flags sites function grid S=Some (wide,s) ->
  gss_S s=S /\ 2<=S /\ gss_K s mod (128*S)=0 /\ gt_pitch (wwp_shape wide)=gss_K s /\
  gt_rows_cap (wwp_shape wide)=gss_N s /\ gt_columns (wwp_shape wide)=gss_M s /\
  gfr_rs_kernelb (gfr_rs_kernel_shape (gss_N s) (gss_M s) (gss_K s/S) GtMaskNone)=true.
Proof.
  intros original bits flags sites function grid S wide s Plan;unfold gfr_make_plan_split in Plan.
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (gm_check_recipe function) as [recipe|];[|discriminate].
  destruct (_ && _ && _);[|discriminate].
  repeat match type of Plan with
    | context[match ?x with Some _=>_ | None=>_ end]=>destruct x;[|discriminate]
    end.
  match type of Plan with context[if ?c then _ else _]=>destruct c eqn:Checks;[|discriminate] end.
  injection Plan as <- <-. cbn [wwp_shape gss_M gss_N gss_K gss_S].
  apply andb_true_iff in Checks as [Kernel Rest]. repeat rewrite andb_true_iff in Rest.
  destruct Rest as [[[[[[[[[[[[[_ _] _] _] Two] Kmod] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in Two;apply Nat.eqb_eq in Kmod.
  repeat split;try assumption;try reflexivity.
Qed.

(** ** Streaming 1x1 (#1517, KernelBench L3 #21), opt-in: C = W X per image
    of a 1x1 convolution, as the ordered FP32 GEMM source with a batched B and
    a shared A: [gf_batched] and [gf_ab] with A batch stride 0, RB = OC batch
    rows, B batches [K N] words apart, M = B OC, N = P, K = IC. A first launch
    copies W [OC, K] into the declared f32 workspace W' [Q'b, K']
    ([wd_stream_pad_body]; Q'b = up OC 256, K' = up K 128, +0 at [q >= OC]
    and [k >= K]: residue-last, [wra_stream_w_source]). The register-A NN
    kernel then runs once over all images on the flat tile space [P, B Q'b,
    K'] (P = N): X is the caller's own X [B, K, N] through a rank-4 map whose
    K extent is the caller's K (its K' - K residue rows read the map's
    out-of-bounds +0), Y = W' (rows [q' mod Q'b]), and the epilogue publishes
    only the rows [q' mod Q'b < OC] of D = C^T, at the source's word
    C[(b OC + q) N + p] ([wra_stream_image], [wra_stream_publish_index],
    [wra_stream_publish_injective]). X is not copied. The GEMM plan carries
    B's and A's source positions as its operands (their premises); the GEMM
    launch binds the workspace in A's place. The register-A schedule is the
    unchanged column-first K4 clustered one; only the wide 256-column tile is
    printed, so the narrow-tile preference [gfr_narrowb] of the per-image
    route does not gate the flat tile space. *)
Definition gfr_stream_recipeb recipe :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtFma,GtMaskNone=>let f:=gm_form_of (gmr_syntax recipe) in
    gf_ab f && gf_batched f && negb (gf_at f) && negb (gf_bt f)
  | _,_=>false end.

Record gfr_stream_shape := {gst_OC:nat; gst_N:nat; gst_K:nat; gst_B:nat; gst_Qb:nat; gst_Kp:nat}.
Definition gfr_stream_words s := gst_Qb s*gst_Kp s.

(** The flat kernel shape's schedule: whole 256-row P pairs and whole K4 groups. *)
Definition gfr_stream_geometryb (ks:gt_shape) :=
  Nat.eqb (gt_rows_cap ks mod 256) 0 && gfr_rs_k4b ks && match gt_mask ks with GtMaskNone=>true | _=>false end.

Definition gfr_make_plan_stream (original:subgroup_native_origin) bits flags sites function grid :
    option (ww_print_plan*gfr_stream_shape) :=
  if Z.eqb bits 64 then
  match gm_check_recipe function with
  | Some recipe=>
    let p:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
    if gm_origin_matchesb original recipe && gfr_stream_recipeb recipe && nth (gpos_c p) flags false then
    match gt_parameter_extent function (gpos_a p),gt_parameter_extent function (gpos_b p),
      gt_parameter_extent function (gpos_c p),gt_site_upper (gpos_rows p) (wf_rows syntax) sites,
      gt_site_upper (gpos_count p) (wf_count syntax) sites with
    | Some a,Some b,Some c,Some m,Some k=>
      let s:=gfr_shape recipe (Z.to_nat (m-1)) in let ops:=gt_operands s in
      let K:=Z.to_nat (k-1) in let M:=gt_rows_cap s in let N:=gt_columns s in
      let OC:=gt_batch_rows ops in let B:=M/OC in
      let Qb:=wra_pad_up OC 256 in let Kp:=wra_pad_up K 128 in
      let ks:=gfr_rs_kernel_shape N (B*Qb) Kp GtMaskNone in
      if gfr_rs_kernelb ks && ((0<?m)%Z && (0<?k)%Z && gfr_rs_layoutb s true K &&
        (0<?OC)%nat && (0<?N)%nat && (0<?K)%nat && (0<?B)%nat && Nat.eqb M (B*OC) &&
        gt_a_batched ops && Nat.eqb (gt_a_batch_stride ops) 0 && Nat.eqb (gt_batch_stride ops) (K*N) &&
        Z.eqb a (tc_fast_z (OC*K)) && Z.eqb b (tc_fast_z (B*K*N)) && Z.eqb c (tc_fast_z (M*N)) &&
        gfr_shapesb ks (tc_fast_z (N*Kp)) (tc_fast_z (B*Qb*Kp)) (tc_fast_z (N*(B*Qb))) grid &&
        gfr_stream_geometryb ks &&
        gt_extents_validb s (m-1) (k-1) a b c && wg_tma_shapeb ks) then
        let params:=subgroup_origin_parameters original in
        let id:=fun position=>fst (nth position params (0,ScalarType Index)) in
        Some ({|wwp_split:=false;wwp_mode:=0%Z;wwp_shape:=ks;wwp_grid:=grid;
          wwp_a:=id (gpos_b p);wwp_b:=id (gpos_a p);wwp_c:=id (gpos_c p);
          wwp_rows:=id (gpos_rows p);wwp_count:=id (gpos_count p);
          wwp_a_extent:=b;wwp_b_extent:=tc_fast_z (Qb*Kp);wwp_c_extent:=c;
          wwp_a_position:=gpos_b p;wwp_b_position:=gpos_a p;wwp_c_position:=gpos_c p;
          wwp_rows_position:=gpos_rows p;wwp_count_position:=gpos_count p|},
          {|gst_OC:=OC;gst_N:=N;gst_K:=K;gst_B:=B;gst_Qb:=Qb;gst_Kp:=Kp|})
      else None
    | _,_,_,_,_=>None end else None
  | None=>None end else None.

Definition gfr_pipeline_plan_stream target (component:source_pipeline_component target) grid :=
  if wp_pipeline_targetb target then
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  let params:=subgroup_origin_parameters original in
  let schema:=session_schema _ session in
  match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
  | Some sites,Some function=>
    gfr_make_plan_stream original (tc_pipeline_bits target) (native_noalias_mask (map snd params) schema)
      sites function grid
  | _,_=>None end
  else None.

Record drg_stream_plan := {drgm_base:drg_plan; drgm_shape:gfr_stream_shape; drgm_workspace:nat}.

Definition drg_bind_stream target (component:source_pipeline_component target) powers normals grid workspace :=
  match gfr_pipeline_plan_stream target component grid with
  | Some (wide,shape)=>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then option_map (fun base=>{|drgm_base:=base;drgm_shape:=shape;drgm_workspace:=workspace|})
      (drg_link (pipeline_arguments _ component) wide)
    else None
  | None=>None end.

(** The caller: an empty or complete NN activity over W [OC K], X [B K N], C
    [B OC N] and the declared f32 workspace of exactly Q'b K' words (type,
    size, 16-byte alignment: wgn_view_bytes), the workspace separate from W, X
    and C, and C separate from W and X. *)
Definition drg_stream_caller_check plan values entries :=
  let base:=drgm_base plan in let s:=drgm_shape plan in
  match wgn_bound_index values (drg_rows base),wgn_bound_index values (drg_depth base),
        wgn_view_bytes entries values (drg_a base) (gst_B s*gst_K s*gst_N s),
        wgn_view_bytes entries values (drg_b base) (gst_OC s*gst_K s),
        wgn_view_bytes entries values (drgm_workspace plan) (gfr_stream_words s),
        wgn_view_bytes entries values (drg_c base) (gst_B s*gst_OC s*gst_N s) with
  | Some rows,Some depth,Some x,Some w,Some ws,Some c=>
    (Z.eqb rows 0 || Z.eqb rows (tc_fast_z (gst_B s*gst_OC s))) &&
    (Z.eqb depth (tc_fast_z (gst_K s)) ||
     (Z.eqb rows 0 && (0<=?depth)%Z && (depth<=?tc_fast_z (gst_K s))%Z)) &&
    wgn_ranges_separate ws w && wgn_ranges_separate ws x && wgn_ranges_separate ws c &&
    wgn_ranges_separate c w && wgn_ranges_separate c x
  | _,_,_,_,_,_=>false end.

Definition drg_stream_pad_entry := "stream_pad_weight".
Definition drg_stream_pad_grid plan := let s:=drgm_shape plan in wd_stream_pad_grid (gst_Qb s) (gst_Kp s).
Definition drg_stream_pad_arguments plan :=
  [PipelineArgument (drg_b (drgm_base plan));PipelineArgument (drgm_workspace plan)].
Definition drg_stream_pad_native plan :=
  let s:=drgm_shape plan in
  wgn_native_module drg_stream_pad_entry
    [normalized_ssa 0++": memref<"++wg_n (gst_OC s*gst_K s)++"xf32>";
     normalized_ssa 1++": memref<"++wg_n (gfr_stream_words s)++"xf32>"]
    (drg_stream_pad_grid plan) 256 "" (wd_stream_pad_body (gst_OC s) (gst_K s) (gst_Qb s) (gst_Kp s)).
Definition drg_stream_gemm_arguments plan :=
  let base:=drgm_base plan in
  [PipelineArgument (drg_a base);PipelineArgument (drgm_workspace plan);PipelineArgument (drg_c base);
   drg_rows base;drg_depth base].
Definition drg_stream_maps plan :=
  let s:=drgm_shape plan in wd_rs_stream_maps (gfw_rebind (drg_wide (drgm_base plan))) (gst_K s) (gst_Qb s).
(** The rank-4 X map's image count and image stride in words (the caller's X [B, K, N]). *)
Definition drg_stream_x_images plan := let s:=drgm_shape plan in (gst_B s,gst_K s*gst_N s).

Theorem drg_bind_stream_sound : forall target component powers normals grid workspace plan,
  drg_bind_stream target component powers normals grid workspace=Some plan ->
  gfr_pipeline_plan_stream target component grid=Some (drg_wide (drgm_base plan),drgm_shape plan) /\
  drgm_workspace plan=workspace /\
  gfr_has_domain powers normals (wwp_a_position (drg_wide (drgm_base plan)))=true /\
  gfr_has_domain powers normals (wwp_b_position (drg_wide (drgm_base plan)))=true.
Proof.
  intros target component powers normals grid workspace plan Bind;unfold drg_bind_stream in Bind.
  destruct (gfr_pipeline_plan_stream target component grid) as [[wide shape]|] eqn:Plan;[|discriminate].
  destruct (_ && _) eqn:Powers;[|discriminate]. apply andb_true_iff in Powers as [A B].
  destruct (drg_link (pipeline_arguments _ component) wide) as [base|] eqn:Link;[|discriminate].
  injection Bind as <-. simpl.
  destruct (drg_link_sound _ _ _ Link) as [Wide _].
  rewrite Wide. auto.
Qed.

(** The admitted kernel shape is the flat register-A shape [N, B Q'b, K'] of
    the source extents: whole 256-row Q tiles per image ([gfr_rs_tile_one_batch]),
    whole K4 groups, the K residue and the Q'b - OC rows each below one tile
    ([wra_pad_up_bounds]), and the source rows exactly the B images of OC rows. *)
Theorem gfr_make_plan_stream_shape : forall original bits flags sites function grid wide s,
  gfr_make_plan_stream original bits flags sites function grid=Some (wide,s) ->
  gfr_rs_kernelb (wwp_shape wide)=true /\ gt_mask (wwp_shape wide)=GtMaskNone /\
  gt_batch_rows (gt_operands (wwp_shape wide))=0 /\
  gt_rows_cap (wwp_shape wide)=gst_N s /\ gt_columns (wwp_shape wide)=gst_B s*gst_Qb s /\
  gt_pitch (wwp_shape wide)=gst_Kp s /\
  gst_Qb s=wra_pad_up (gst_OC s) 256 /\ gst_Kp s=wra_pad_up (gst_K s) 128 /\
  0<gst_OC s /\ 0<gst_N s /\ 0<gst_K s /\ 0<gst_B s /\ gst_Kp s mod 128=0 /\ 128<=gst_Kp s.
Proof.
  intros original bits flags sites function grid wide s Plan;unfold gfr_make_plan_stream in Plan.
  destruct (Z.eqb bits 64);[|discriminate].
  destruct (gm_check_recipe function) as [recipe|];[|discriminate].
  destruct (_ && _ && _);[|discriminate].
  repeat match type of Plan with
    | context[match ?x with Some _=>_ | None=>_ end]=>destruct x;[|discriminate]
    end.
  match type of Plan with context[if ?c then _ else _]=>destruct c eqn:Checks;[|discriminate] end.
  injection Plan as <- <-. cbn [wwp_shape gst_OC gst_N gst_K gst_B gst_Qb gst_Kp].
  apply andb_true_iff in Checks as [Kernel Rest]. repeat rewrite andb_true_iff in Rest.
  destruct Rest as [[[[[[[[[[[[[[[[[_ _] _] OCp] Np] Kp] Bp] _] _] _] _] _] _] _] _] Geometry] _] _].
  apply Nat.ltb_lt in OCp,Np,Kp,Bp.
  unfold gfr_stream_geometryb in Geometry. repeat rewrite andb_true_iff in Geometry.
  destruct Geometry as [[_ K4] _]. unfold gfr_rs_k4b in K4. apply andb_true_iff in K4 as [Low Aligned].
  apply Nat.leb_le in Low;apply Nat.eqb_eq in Aligned. cbn in Low,Aligned.
  repeat split;try assumption;try reflexivity;try lia.
Qed.

(** Direct TN split-K. Both TMA maps address the original [M,K] and [N,K]
    inputs. Block coordinate z selects a disjoint span of 32-word K chunks
    on both maps. Its consumer writes slab z of the [S,M,N] workspace.
    All CTAs in a cluster share z. The existing ordered reducer consumes the
    slabs from 0 to S-1, with full or empty caller activity. *)
Definition drg_tn_split_geometryb shape splits :=
  let chunks:=gt_pitch shape/32 in
  (2<=?splits) && (splits<=?chunks) && (chunks<=?1024) &&
  Nat.eqb (chunks mod splits) 0 && Nat.eqb (gt_pitch shape mod 32) 0 &&
  Nat.eqb ((gt_rows_cap shape*gt_columns shape) mod 1024) 0.

Definition drg_tn_split_base target component powers normals grid splits :=
  drg_bind_planned target component powers normals
    (gfr_pipeline_plan_depth target component grid false (fun s=>drg_tn_split_geometryb s splits)).

Definition drg_bind_tn_split target component powers normals grid splits workspace :=
  match drg_tn_split_base target component powers normals grid splits with
  | None=>None
  | Some base=>
    let shape:=wwp_shape (drg_wide base) in
    if drg_tn_split_geometryb shape splits then
      Some {|drgs_base:=base;drgs_workspace:=workspace;
             drgs_shape:={|gss_M:=gt_rows_cap shape;gss_N:=gt_columns shape;
                           gss_K:=gt_pitch shape;gss_S:=splits|}|}
    else None
  end.

Theorem drg_tn_split_bound : forall target component powers normals grid splits workspace plan,
  drg_bind_tn_split target component powers normals grid splits workspace=Some plan ->
  drg_tn_split_base target component powers normals grid splits=Some (drgs_base plan) /\
  drgs_workspace plan=workspace /\ gss_S (drgs_shape plan)=splits /\
  drg_tn_split_geometryb (wwp_shape (drg_wide (drgs_base plan))) splits=true.
Proof.
  intros * Bind;unfold drg_bind_tn_split in Bind.
  destruct (drg_tn_split_base target component powers normals grid splits) as [base|] eqn:Source;[|discriminate].
  destruct (drg_tn_split_geometryb _ _) eqn:Geometry;[|discriminate].
  injection Bind as <-;cbn;auto.
Qed.

(** Each K word is read by exactly one slice. Repeated division by the
    fixed chunk width first identifies a TMA chunk, then its slice. *)
Theorem drg_tn_split_partition : forall shape splits,
  drg_tn_split_geometryb shape splits=true ->
  let chunks:=gt_pitch shape/32 in
  let per:=chunks/splits in
  0<per /\ gt_pitch shape=splits*per*32 /\
  (forall chunk,chunk<chunks -> chunk/per<splits /\
    chunk=chunk/per*per+chunk mod per /\ chunk mod per<per).
Proof.
  intros shape splits H. unfold drg_tn_split_geometryb in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[Two Limit] _] Aligned] Whole] _].
  apply Nat.leb_le in Two,Limit;apply Nat.eqb_eq in Aligned,Whole.
  cbn zeta.
  pose proof (Nat.div_mod (gt_pitch shape/32) splits ltac:(lia)) as Chunks.
  pose proof (Nat.div_mod (gt_pitch shape) 32 ltac:(lia)) as Words.
  rewrite Aligned, Nat.add_0_r in Chunks. rewrite Whole, Nat.add_0_r in Words.
  assert (Pos:0<(gt_pitch shape/32)/splits) by (apply Nat.div_str_pos;lia).
  split;[exact Pos|]. split;[nia|].
  intros chunk Bound. apply wra_split_chunk_cover;[exact Pos|lia].
Qed.

Definition drg_tn_split_maps plan :=
  wd_tma_maps_with (gfw_rebind (drg_wide (drgs_base plan))) false false true.

Definition drg_tn_split_entry := "wide_tma_rne_tn_split".

(** Apply the checked epilogue once, after the final FP32 slab addition.
    The partials retain their original TN source and never read bias or residual views. *)
Definition dre_bind_tn_split target component powers normals grid splits workspace :=
  match dre_bind_at_depth target component powers normals grid (fun s=>drg_tn_split_geometryb s splits) with
  | Some ep=>let base:=dre_gemm ep in let shape:=wwp_shape (drg_wide base) in
    if drg_tn_split_geometryb shape splits then
      Some (ep,{|drgs_base:=base;drgs_workspace:=workspace;
          drgs_shape:={|gss_M:=gt_rows_cap shape;gss_N:=gt_columns shape;gss_K:=gt_pitch shape;gss_S:=splits|}|})
    else None
  | None=>None end.

Theorem dre_tn_split_bound : forall target component powers normals grid splits workspace ep split,
  dre_bind_tn_split target component powers normals grid splits workspace=Some (ep,split) ->
  dre_bind_at_depth target component powers normals grid (fun s=>drg_tn_split_geometryb s splits)=Some ep /\
  drgs_base split=dre_gemm ep /\ drgs_workspace split=workspace /\
  drg_tn_split_geometryb (wwp_shape (drg_wide (dre_gemm ep))) splits=true.
Proof.
  intros * Bind;unfold dre_bind_tn_split in Bind.
  destruct (dre_bind_at_depth _ _ _ _ _ _) as [plan|] eqn:Bound;[|discriminate].
  destruct (drg_tn_split_geometryb _ _) eqn:Shape;[|discriminate].
  injection Bind as <- <-. simpl. auto.
Qed.

Definition dre_split_caller_check ep split values entries :=
  drg_split_caller_layout true split values entries && dre_caller_check ep values entries &&
  match wgn_view_bytes entries values (drgs_workspace split) (gfr_split_words (drgs_shape split)),
        wgn_pointer_ranges entries values (map gfw_view_argument (dre_reads ep)) (map gfw_view_words (dre_reads ep)) with
  | Some ws,Some views=>forallb (wgn_ranges_separate ws) views
  | _,_=>false end.

Definition dre_split_reduce_arguments ep split :=
  (drg_split_reduce_arguments split ++ map (fun v=>PipelineArgument (gfw_view_argument v)) (dre_reads ep))%list.

Definition dre_split_reduce_store ep (sum first ty:string) (lane:nat) :=
  let tag:="sr_ep_"++wg_n lane in let n:=fun suffix=>ww_name (tag++"_"++suffix) in
  match dre_publication 3 ep tag (n "acc") (n "row") (n "col") (n "idx") with
  | None=>None
  | Some (body,value)=>Some (
    wg_line (n "acc"++" = vector.extract "++sum++"["++wg_n lane++"] : f32 from vector<4xf32>")++
    wg_line (n "offset"++" = arith.constant "++wg_n lane++" : index")++
    ww_idx "addi" (n "idx") first (n "offset")++
    ww_idx "divui" (n "row") (n "idx") (ww_name "sr_columns")++
    ww_idx "remui" (n "col") (n "idx") (ww_name "sr_columns")++
    body++wg_line ("memref.store "++value++", "++normalized_ssa 1++"["++n "idx"++"] : "++ty))
  end.

Definition dre_split_reduce_native ep split :=
  let shape:=drgs_shape split in let rows:=gss_M shape in let cols:=gss_N shape in
  let recipe:=dre_recipe ep in let syntax:=gmr_syntax (ger_gemm recipe) in let count:=rows*cols in
  let n:=fun tag=>ww_name ("sr_"++tag) in
  match ge_literal_lines_for (wf_root syntax) (ger_epilogue recipe),
        normalized_options (map (dre_split_reduce_store ep (n "sum") (n "i")
          ("memref<"++wg_n count++"xf32>")) (seq 0 4)) with
  | Some literals,Some stores=>
    let args:=[wgn_fp32_argument (normalized_ssa 0) (gfr_split_words shape);
               wgn_fp32_argument (normalized_ssa 1) count;normalized_ssa 2++": index"] in
    let reads:=map (fun '(view,p)=>normalized_ssa p++": "++gfw_view_type view)
      (combine (dre_reads ep) (seq 3 (List.length (dre_reads ep)))) in
    Some (wgn_native_module drg_split_reduce_entry (args++reads)%list (drg_split_reduce_grid split) 256 ""
      (dre_software_prefix recipe++tc_join literals++wg_line (n "columns"++" = arith.constant "++wg_n cols++" : index")++
       wd_split_reduce_with_store count (gss_S shape) (fun _ _ _=>tc_join stores)))
  | _,_=>None end.

Lemma dre_split_epilogue_lane : forall row col width lane,
  0<width -> col+lane<width ->
  (row*width+col+lane)/width=row /\ (row*width+col+lane) mod width=col+lane.
Proof.
  intros * Positive Bound. replace (row*width+col+lane) with (col+lane+row*width) by lia.
  rewrite Nat.div_add, Nat.mod_add by lia.
  rewrite Nat.div_small, Nat.mod_small by assumption. lia.
Qed.

(** The checked epilogue consumes the source coordinates even when NN swaps
    X and Y and publishes the register accumulator tile transposed. *)
Record drg_rs_epilogue_plan := {
  drer_tail:drg_epilogue_plan; drer_swap:bool
}.
Definition drer_source_dims shape (swap:bool) :=
  if swap then (gt_columns shape,gt_rows_cap shape) else (gt_rows_cap shape,gt_columns shape).
Definition drer_source_plan target (component:source_pipeline_component target) grid :=
  let session:=pipeline_session _ component in
  let original:=source_api_native_origin target session in
  let params:=subgroup_origin_parameters original in let schema:=session_schema _ session in
  let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
  if wp_pipeline_targetb target then
    match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
    | Some sites,Some function=>match ge_check_recipe function with
      | Some recipe=>match gfr_make_plan_rs_recipe original (tc_pipeline_bits target)
          (native_noalias_mask (map snd params) schema) sites function grid (Some (ger_gemm recipe)) with
        | Some (wide,swap)=>match gt_mask (wwp_shape wide) with
          | GtMaskNone=>let '(rows,cols):=drer_source_dims (wwp_shape wide) swap in
            match ge_view_extents function (gmr_syntax (ger_gemm recipe))
                    (tc_fast_z rows) (tc_fast_z cols) (ger_views recipe) (ger_epilogue recipe) with
            | Some extents=>Some (wide,swap,recipe,extents) | None=>None end
          | _=>None end
        | None=>None end
      | None=>None end
    | _,_=>None end
  else None.

Definition drer_bind target component powers normals grid :=
  match drer_source_plan target component grid with
  | Some (wide,swap,recipe,extents)=>
    if gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide) then
      let args:=pipeline_arguments _ component in
      match drg_link args wide,dre_link_views args (ger_views recipe) extents with
      | Some base,Some reads=>Some {|drer_tail:={|dre_gemm:=base;dre_recipe:=recipe;dre_reads:=reads|};
                                     drer_swap:=swap|}
      | _,_=>None end
    else None
  | None=>None end.
Definition drer_register_plan plan :=
  {|drgr_base:=dre_gemm (drer_tail plan);drgr_swap:=drer_swap plan|}.
Definition drer_read_regions plan values entries :=
  let tail:=drer_tail plan in let base:=dre_gemm tail in
  match wgn_view_bytes entries values (drg_c base) (Z.to_nat (wwp_c_extent (drg_wide base))),
        wgn_pointer_ranges entries values (map gfw_view_argument (dre_reads tail)) (map gfw_view_words (dre_reads tail)) with
  | Some out,Some reads=>forallb (wgn_ranges_separate out) reads
  | _,_=>false end.
Definition drer_caller_check plan values entries :=
  drg_rs_caller_check (drer_register_plan plan) values entries && drer_read_regions plan values entries.
Definition drer_entry := "wide_tma_rne_gemm_rs_epilogue".

Theorem drer_bound_tail target component powers normals grid plan :
  drer_bind target component powers normals grid=Some plan ->
  exists extents, let tail:=drer_tail plan in let wide:=drg_wide (dre_gemm tail) in
    drer_source_plan target component grid=Some (wide,drer_swap plan,dre_recipe tail,extents) /\
    dre_link_views (pipeline_arguments _ component) (ger_views (dre_recipe tail)) extents=Some (dre_reads tail) /\
    gfr_has_domain powers normals (wwp_a_position wide)=true /\
    gfr_has_domain powers normals (wwp_b_position wide)=true.
Proof.
  unfold drer_bind. destruct (drer_source_plan target component grid) as [[[[wide swap] recipe] extents]|] eqn:S;[|discriminate].
  destruct (_ && _) eqn:D;[|discriminate]. apply andb_true_iff in D as [A B].
  destruct (drg_link _ wide) as [base|] eqn:L;[|discriminate].
  destruct (dre_link_views _ _ _) as [reads|] eqn:V;[|discriminate].
  intros E;injection E as <-. destruct (drg_link_sound _ _ _ L) as [Layout _].
  exists extents;cbn;rewrite Layout;auto.
Qed.

Theorem drer_checked_source target component grid wide swap recipe extents :
  drer_source_plan target component grid=Some (wide,swap,recipe,extents) ->
  exists function, normalized_single_function (stage_source _ _ _ _ _ (pipeline_handle _ component))=Some function /\
    ge_check_recipe function=Some recipe /\ gt_mask (wwp_shape wide)=GtMaskNone /\
    ge_view_extents function (gmr_syntax (ger_gemm recipe))
      (tc_fast_z (fst (drer_source_dims (wwp_shape wide) swap)))
      (tc_fast_z (snd (drer_source_dims (wwp_shape wide) swap))) (ger_views recipe) (ger_epilogue recipe)=Some extents.
Proof.
  unfold drer_source_plan. destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _);[|discriminate].
  destruct (normalized_single_function _) as [f|] eqn:F;[|discriminate].
  destruct (ge_check_recipe f) as [r|] eqn:R;[|discriminate].
  destruct (gfr_make_plan_rs_recipe _ _ _ _ _ _ _) as [[w sw]|];[|discriminate].
  destruct (gt_mask (wwp_shape w)) eqn:M;try discriminate.
  destruct (drer_source_dims (wwp_shape w) sw) as [nr nc] eqn:D.
  destruct (ge_view_extents _ _ _ _ _ _) eqn:V;[|discriminate].
  intros E;injection E as <- <- <- <-;exists f;rewrite D;auto.
Qed.

Theorem drer_caller_regions plan values entries :
  drer_caller_check plan values entries=true ->
  let tail:=drer_tail plan in let base:=dre_gemm tail in
  exists out reads,
    wgn_view_bytes entries values (drg_c base) (Z.to_nat (wwp_c_extent (drg_wide base)))=Some out /\
    wgn_pointer_ranges entries values (map gfw_view_argument (dre_reads tail)) (map gfw_view_words (dre_reads tail))=Some reads /\
    (forall r, In r reads -> wgn_ranges_separate out r=true) /\
    drg_rs_caller_check (drer_register_plan plan) values entries=true.
Proof.
  unfold drer_caller_check,drer_read_regions;rewrite andb_true_iff;intros [Caller Bounds].
  destruct (wgn_view_bytes _ _ _ _) as [out|];[|discriminate].
  destruct (wgn_pointer_ranges _ _ _ _) as [reads|];[|discriminate].
  rewrite forallb_forall in Bounds. exists out,reads;auto.
Qed.

(** [p,q] is the fragment's first word in D. The physical store always
    publishes two adjacent source columns. The source row and the source
    result index used by the two epilogue evaluations agree with that store. *)
Definition drer_pair_source (swap:bool) (p q:nat) := if swap then (q,p) else (p,q).
Lemma drer_publication_pair (swap:bool) (P Q p q:nat) :
  let '(rows,cols):=if swap then (Q,P) else (P,Q) in
  let '(r,c):=drer_pair_source swap p q in
  r<rows -> S c<cols ->
  r*cols+c < rows*cols /\ r*cols+S c < rows*cols /\ r*cols+S c=S (r*cols+c) /\
  drer_pair_source swap (if swap then S p else p) (if swap then q else S q)=(r,S c).
Proof. destruct swap;cbn;intros;repeat split;try nia. Qed.

Lemma drer_checked_layout original bits flags sites function grid recipe wide swap :
  gfr_make_plan_rs_recipe original bits flags sites function grid (Some recipe)=Some (wide,swap) ->
  gm_origin_matchesb original recipe=true /\ gfr_rs_recipeb recipe=true /\
  swap=gfr_rs_swap recipe /\
  wwp_a_position wide=(if swap then gpos_b (gmr_positions recipe) else gpos_a (gmr_positions recipe)) /\
  wwp_b_position wide=(if swap then gpos_a (gmr_positions recipe) else gpos_b (gmr_positions recipe)).
Proof.
  unfold gfr_make_plan_rs_recipe. destruct (Z.eqb bits 64);[|discriminate].
  destruct (_ && _ && _) eqn:Origin;[|discriminate].
  repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end] => destruct x;[|discriminate] end.
  match goal with |- context[if ?check then Some _ else None] => destruct check;[|discriminate] end.
  intros E;injection E as <- <-. repeat rewrite andb_true_iff in Origin.
  split;[tauto|split;[tauto|repeat split;reflexivity]].
Qed.

From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueWord.

(** Publishing the source tail at a physical pair of C words recovers its
    original (row,column) twice, including the second residual/bias load. *)
Lemma drer_words_at_pair root tail dot row column cols load r c acc0 acc1 :
  S c < cols ->
  let i:=r*cols+c in
  ge_word root tail dot row column cols load (i/cols) (i mod cols) acc0 =
    ge_word root tail dot row column cols load r c acc0 /\
  ge_word root tail dot row column cols load (S i/cols) (S i mod cols) acc1 =
    ge_word root tail dot row column cols load r (S c) acc1.
Proof.
  intros C i.
  assert (A:i/cols=r) by (symmetry;apply Nat.div_unique with (r:=c);unfold i;nia).
  assert (B:i mod cols=c) by (symmetry;apply Nat.mod_unique with (q:=r);unfold i;nia).
  assert (D:S i/cols=r) by (symmetry;apply Nat.div_unique with (r:=S c);unfold i;nia).
  assert (E:S i mod cols=S c) by (symmetry;apply Nat.mod_unique with (q:=r);unfold i;nia).
  rewrite A,B,D,E;auto.
Qed.

Theorem drer_source_orientation target component grid wide swap recipe extents :
  drer_source_plan target component grid=Some (wide,swap,recipe,extents) ->
  let gm:=ger_gemm recipe in
  gfr_rs_recipeb gm=true /\ swap=gfr_rs_swap gm /\
  wwp_a_position wide=(if swap then gpos_b (gmr_positions gm) else gpos_a (gmr_positions gm)) /\
  wwp_b_position wide=(if swap then gpos_a (gmr_positions gm) else gpos_b (gmr_positions gm)).
Proof.
  unfold drer_source_plan. destruct (wp_pipeline_targetb target);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _);[|discriminate].
  destruct (normalized_single_function _) as [f|];[|discriminate].
  destruct (ge_check_recipe f) as [r|];[|discriminate].
  destruct (gfr_make_plan_rs_recipe _ _ _ _ _ _ _) as [[w sw]|] eqn:Layout;[|discriminate].
  destruct (gt_mask (wwp_shape w));try discriminate.
  destruct (drer_source_dims (wwp_shape w) sw).
  destruct (ge_view_extents _ _ _ _ _ _);[|discriminate].
  intros E;injection E as <- <- <- <-.
  exact (proj2 (drer_checked_layout _ _ _ _ _ _ _ _ _ Layout)).
Qed.
