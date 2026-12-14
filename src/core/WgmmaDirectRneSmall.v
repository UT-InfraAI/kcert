(** Small Hopper direct TN tiles and dense batched B. Both operands use
    K-contiguous TF32-RNE TMA maps. A B batch is a group of N planes in
    the second map. A cluster shares A across columns when N has a pair
    of tiles, and shares B across two CTA rows on an odd-width tile grid. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Framework Require Import SourceApi SourcePipeline SourcePass.
From Kcert.Core Require Import MixedSourcePipeline WgmmaDirectRneGemm WgmmaTmaRnePointwise WgmmaOrderedRowPlan
  WgmmaWidePointwiseFusion.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter.
Import ListNotations.
Local Open Scope nat_scope.

Definition small_tn_mode rows cols : option Z :=
  if Nat.eqb rows 64 && Nat.eqb cols 128 then Some 7%Z else
  if Nat.eqb rows 64 && Nat.eqb cols 64 then Some 8%Z else
  if Nat.eqb rows 128 && Nat.eqb cols 64 then Some 9%Z else None.

Definition small_tn_recipeb recipe :=
  match gmr_arith recipe,gm_mask_of (gmr_syntax recipe) with
  | GtFma,GtMaskNone=>let form:=gm_form_of (gmr_syntax recipe) in
    negb (gf_at form) && gf_bt form && negb (gf_ab form)
  | _,_=>false end.

Definition small_tn_batchb shape bm bn :=
  let ops:=gt_operands shape in let n:=gt_columns shape in let k:=gt_pitch shape in
  match gt_batch_rows ops with
  | 0=>true
  | rb=>Nat.eqb (gt_rows_cap shape mod rb) 0 && Nat.eqb (gt_batch_stride ops) (n*k) &&
        Nat.eqb (rb mod (if Nat.eqb (n mod (2*bn)) 0 then bm else 2*bm)) 0
  end.

Definition small_tn_geometryb shape bm bn grid a b c :=
  let ops:=gt_operands shape in let m:=gt_rows_cap shape in let n:=gt_columns shape in let k:=gt_pitch shape in
  let images:=match gt_batch_rows ops with 0=>1 | rb=>m/rb end in
  negb (gt_a_transposed ops) && negb (gt_a_batched ops) && gt_b_transposed ops &&
  Nat.eqb (gt_b_pitch ops) k && small_tn_batchb shape bm bn &&
  (0<?m) && (0<?n) && Nat.eqb (n mod bn) 0 && (0<?k) && (k<=?16384) && Nat.eqb (k mod 32) 0 &&
  Nat.ltb m (Nat.pow 2 31) && Nat.ltb (images*n) (Nat.pow 2 31) &&
  (0<?grid) && (grid<=?65534) && Nat.even grid &&
  Z.eqb a (tc_fast_z m*tc_fast_z k) && Z.eqb b (tc_fast_z images*tc_fast_z n*tc_fast_z k) &&
  Z.eqb c (tc_fast_z m*tc_fast_z n).

Definition small_tn_make_plan (original:subgroup_native_origin) bits flags sites function grid bm bn :=
  match small_tn_mode bm bn,gm_check_recipe function with
  | Some mode,Some recipe=>
    let p:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
    if Z.eqb bits 64 && gm_origin_matchesb original recipe && small_tn_recipeb recipe && nth (gpos_c p) flags false then
    match gt_parameter_extent function (gpos_a p),gt_parameter_extent function (gpos_b p),
          gt_parameter_extent function (gpos_c p),gt_site_upper (gpos_rows p) (wf_rows syntax) sites,
          gt_site_upper (gpos_count p) (wf_count syntax) sites with
    | Some a,Some b,Some c,Some rows,Some depth=>
      let shape:=gfr_shape recipe (Z.to_nat (rows-1)) in
      if small_tn_geometryb shape bm bn grid a b c &&
         Z.eqb (depth-1) (tc_fast_z (gt_pitch shape)) && gt_extents_validb shape (rows-1) (depth-1) a b c then
        let id:=fun pos=>fst (nth pos (subgroup_origin_parameters original) (0,ScalarType Index)) in
        Some ({|wwp_split:=false;wwp_mode:=mode;wwp_shape:=shape;wwp_grid:=grid;
          wwp_a:=id (gpos_a p);wwp_b:=id (gpos_b p);wwp_c:=id (gpos_c p);
          wwp_rows:=id (gpos_rows p);wwp_count:=id (gpos_count p);
          wwp_a_extent:=a;wwp_b_extent:=b;wwp_c_extent:=c;
          wwp_a_position:=gpos_a p;wwp_b_position:=gpos_b p;wwp_c_position:=gpos_c p;
          wwp_rows_position:=gpos_rows p;wwp_count_position:=gpos_count p|},recipe)
      else None
    | _,_,_,_,_=>None end else None
  | _,_=>None end.

Definition small_tn_source target (component:source_pipeline_component target) grid bm bn :=
  if wp_pipeline_targetb target then
    let session:=pipeline_session _ component in
    let original:=source_api_native_origin target session in
    let params:=subgroup_origin_parameters original in let schema:=session_schema _ session in
    let source:=stage_source _ _ _ _ _ (pipeline_handle _ component) in
    match contract_native_bound_plan Index64 params schema source,normalized_single_function source with
    | Some sites,Some function=>small_tn_make_plan original (tc_pipeline_bits target)
        (native_noalias_mask (map snd params) schema) sites function grid bm bn
    | _,_=>None end
  else None.

Definition small_tn_bind target component powers normals grid bm bn :=
  drg_bind_planned target component powers normals (small_tn_source target component grid bm bn).
Definition small_tn_maps plan := wd_tma_maps_with (gfw_rebind (drg_wide plan)) false false true.
Definition small_tn_threads plan := wd_ring64_threads (drg_wide plan).

Theorem small_tn_admitted : forall original bits flags sites function grid bm bn wide recipe,
  small_tn_make_plan original bits flags sites function grid bm bn=Some (wide,recipe) ->
  small_tn_mode bm bn=Some (wwp_mode wide) /\ gm_check_recipe function=Some recipe /\
  gm_origin_matchesb original recipe=true /\ small_tn_recipeb recipe=true /\
  small_tn_geometryb (wwp_shape wide) bm bn grid (wwp_a_extent wide) (wwp_b_extent wide) (wwp_c_extent wide)=true.
Proof.
  intros * H. unfold small_tn_make_plan in H.
  destruct (small_tn_mode bm bn);[|discriminate].
  destruct (gm_check_recipe function);[|discriminate].
  destruct (_ && _ && _ && _) eqn:Gate;[|discriminate].
  repeat rewrite andb_true_iff in Gate.
  repeat match type of H with context[match ?x with Some _=>_ | None=>_ end]=>destruct x;[|discriminate] end.
  destruct (_ && _ && _) eqn:Geom;[|discriminate].
  repeat rewrite andb_true_iff in Geom.
  injection H as <- <-. cbn. tauto.
Qed.

(** A row group can multicast its B tile to either CTA: all rows of
    this group select the same original batch. *)
Theorem small_tn_row_group_batch : forall groups per group r,
  0<groups -> 0<per -> r<per ->
  (group*per+r)/(groups*per)=group/groups.
Proof.
  intros groups per group r G P R.
  pose proof (Nat.div_mod group groups ltac:(lia)).
  pose proof (Nat.mod_upper_bound group groups ltac:(lia)).
  symmetry. apply Nat.div_unique with (r:=(group mod groups)*per+r);nia.
Qed.

Theorem small_tn_fragment_layout : forall wide bm bn,
  small_tn_mode bm bn=Some (wwp_mode wide) ->
  wd_tile_rows wide=bm /\ wd_width wide=bn /\
  Nat.leb (wd_tile_stage_bytes wide*8+8*16+1024) 227328=true /\
  (bm=64 \/ bm=128) /\ (bn=64 \/ bn=128).
Proof.
  intros wide bm bn H. unfold small_tn_mode in H.
  repeat match type of H with context[if ?g then _ else _]=>destruct g eqn:?;[|] end;
    try discriminate; injection H as Mode;
    repeat match goal with H': _ && _=true |- _=>apply andb_true_iff in H';destruct H' end;
    repeat match goal with H':Nat.eqb _ _=true |- _=>apply Nat.eqb_eq in H';subst end;
    unfold wd_tile_stage_bytes,wd_tile_rows,wd_ring64,wd_width,ww_n64,wwp_narrow;
    rewrite <- Mode;vm_compute; intuition discriminate.
Qed.

Theorem small_tn_b_map_address : forall images n k image col inner,
  image<images -> col<n -> inner<k ->
  (image*n+col)*k+inner=image*(n*k)+(col*k+inner) /\
  (image*n+col)*k+inner<images*n*k.
Proof.
  intros images n k image col inner I C K. split;[nia|].
  assert (Plane:image*n+col<images*n) by nia.
  assert ((image*n+col+1)*k<=images*n*k) by (apply Nat.mul_le_mono_r;lia).
  nia.
Qed.

(** The row-major cluster coordinates from [wd_coord]. Each in-range CTA row
    and column has a unique work item, including paired columns and the
    paired-row layout for an odd number of column tiles. *)
Definition small_tn_coordinates (column_cluster:bool) groups item :=
  let pair:=item/2 in let rank:=item mod 2 in
  if column_cluster then (pair/groups,2*(pair mod groups)+rank)
  else (2*(pair/groups)+rank,pair mod groups).

Definition small_tn_item (column_cluster:bool) groups row col :=
  if column_cluster then 2*(row*groups+col/2)+col mod 2
  else 2*((row/2)*groups+col)+row mod 2.

Lemma small_tn_div_pair : forall d q r, r<d ->
  (q*d+r)/d=q /\ (q*d+r) mod d=r.
Proof.
  intros * Bound. split.
  - symmetry. apply Nat.div_unique with (r:=r);nia.
  - symmetry. apply Nat.mod_unique with (q:=q);nia.
Qed.

Theorem small_tn_coordinates_cover : forall (columns:bool) groups row col,
  0<groups -> col<(if columns then 2*groups else groups) ->
  small_tn_coordinates columns groups (small_tn_item columns groups row col)=(row,col).
Proof.
  intros [|] * Pos Bound;unfold small_tn_coordinates, small_tn_item.
  - pose proof (Nat.mod_upper_bound col 2 ltac:(lia)) as Rank.
    pose proof (Nat.div_mod col 2 ltac:(lia)) as Col.
    replace (2*(row*groups+col/2)) with ((row*groups+col/2)*2) by lia.
    destruct (small_tn_div_pair 2 (row*groups+col/2) _ Rank) as [Pair Low]. rewrite Pair,Low.
    destruct (small_tn_div_pair groups row (col/2) ltac:(nia)) as [Quo Rem].
    rewrite Quo,Rem. f_equal;lia.
  - pose proof (Nat.mod_upper_bound row 2 ltac:(lia)) as Rank.
    pose proof (Nat.div_mod row 2 ltac:(lia)) as Row.
    replace (2*(row/2*groups+col)) with ((row/2*groups+col)*2) by lia.
    destruct (small_tn_div_pair _ (row/2*groups+col) _ Rank) as [Pair Low]. rewrite Pair,Low.
    destruct (small_tn_div_pair groups (row/2) col Bound) as [Quo Rem].
    rewrite Quo,Rem. f_equal;lia.
Qed.

Theorem small_tn_coordinates_unique : forall columns groups item,
  0<groups -> let '(row,col):=small_tn_coordinates columns groups item in
  small_tn_item columns groups row col=item.
Proof.
  intros [|] * Pos;unfold small_tn_coordinates,small_tn_item.
  all: pose proof (Nat.mod_upper_bound item 2 ltac:(lia)) as Rank;
    pose proof (Nat.div_mod item 2 ltac:(lia)) as Item;
    pose proof (Nat.div_mod (item/2) groups ltac:(lia)) as Pair.
  - replace (2*(item/2 mod groups)) with ((item/2 mod groups)*2) by lia.
    destruct (small_tn_div_pair 2 (item/2 mod groups) _ Rank) as [Quo Rem].
    rewrite Quo,Rem. nia.
  - replace (2*(item/2/groups)) with ((item/2/groups)*2) by lia.
    destruct (small_tn_div_pair 2 (item/2/groups) _ Rank) as [Quo Rem].
    rewrite Quo,Rem. nia.
Qed.
