(** * Launch plans, geometry selectors, and non-synchronizing text helpers for
      TF32 Conv1d, generalized TF32 convolution, premised convolution, and
      split-TF32 convolution (#1706 Wave 2).

    Extracted from the retired legacy printers (emit/Tf32MmaPrinter.v,
    emit/Tf32ConvPrinter.v, emit/Tf32PremisedPrinter.v,
    emit/SplitTf32ConvPrinter.v). This module prints no synchronization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction SplitTf32Conv.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldNative.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvDischarge Tf32ConvPeriodic.
Import ListNotations.
Open Scope string_scope.


Fixpoint tc_dedup (seen:list nat) (values:list nat) : list nat := match values with
  | []=>[] | v::rest=>if existsb (Nat.eqb v) seen then tc_dedup seen rest else v::tc_dedup (v::seen) rest end.


Definition tc_parameter_extent (function:normalized_function) position : option Z :=
  match nth_error (function_parameters function) position with
  | Some (_,NormalizedFloatingMemref Binary32 _ [Some extent] _)=>Some extent
  | _=>None end.

(** ** Conv1d launch plan (formerly Tf32MmaPrinter) *)
Record tc_print_plan := {
  tcp_shape:tc_shape;
  tcp_grid:nat;
  tcp_input:nat; tcp_weight:nat; tcp_output:nat; tcp_rows:nat;
  tcp_input_extent:Z; tcp_weight_extent:Z; tcp_output_extent:Z
}.

Definition tc_sizes_boundb s (upper:Z) :=
  ((upper-1)*tc_fast_z (tc_in_channels s*tc_length s)+tc_fast_z (tc_out_channels s)*tc_fast_z (tc_terms s)+
   (upper-1)*tc_fast_z (tc_out_length s)+tc_fast_z (tc_terms s)*tc_fast_z (tc_length s)+tc_fast_z (tc_length s)+
   tc_fast_z (tc_terms s)<?4611686018427387904)%Z.
Definition tc_bound_siteb (recipe:tc_recipe) (input_extent weight_extent output_extent:Z) (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  let s:=tcr_shape recipe in
  Nat.eqb position (tcr_rows_position recipe) && Nat.eqb identity (wf_rows (tcr_syntax recipe)) && (0<?upper)%Z &&
  ((upper-1)*tc_fast_z (tc_out_length s)<=?output_extent)%Z &&
  tc_sizes_boundb s upper &&
  (tc_fast_z (tc_active_batches s (Z.to_nat (upper-1))*tc_in_channels s*tc_length s)<=?input_extent)%Z &&
  (tc_fast_z (tc_out_channels s*tc_terms s)<=?weight_extent)%Z &&
  (tc_fast_z (tc_in_channels s*tc_length s)<=?input_extent)%Z.
Definition tc_native_plan_of origin (bits:Z) (flags:list bool) sites function : option tc_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tc_check_recipe function with
    | Some recipe=>
      let s:=tcr_shape recipe in
      let parameters:=decoded_function_parameters (tcr_decoded recipe) in
      if tc_origin_matchesb original recipe && nth (tcr_output_position recipe) flags false then
      match wf_launch_dimensions function,tc_parameter_extent function (tcr_input_position recipe),
        tc_parameter_extent function (tcr_weight_position recipe),tc_parameter_extent function (tcr_output_position recipe) with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent=>
        if Z.eqb block (Z.of_nat (32*tc_warps s)) && (0<?grid)%Z &&
          existsb (tc_bound_siteb recipe input_extent weight_extent output_extent) sites then
          Some {|tcp_shape:=s;tcp_grid:=Z.to_nat grid;
            tcp_input:=fst (nth (tcr_input_position recipe) parameters (0%nat,ScalarType Index));
            tcp_weight:=fst (nth (tcr_weight_position recipe) parameters (0%nat,ScalarType Index));
            tcp_output:=fst (nth (tcr_output_position recipe) parameters (0%nat,ScalarType Index));
            tcp_rows:=fst (nth (tcr_rows_position recipe) parameters (0%nat,ScalarType Index));
            tcp_input_extent:=input_extent;tcp_weight_extent:=weight_extent;tcp_output_extent:=output_extent|}
        else None
      | _,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Theorem tc_native_plan_requires_recipe : forall origin bits flags sites function plan,
  tc_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tc_check_recipe function=Some recipe /\
  tc_origin_matchesb original recipe=true /\ nth (tcr_output_position recipe) flags false=true /\
  tcp_shape plan=tcr_shape recipe /\
  exists block grid input_extent weight_extent output_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat (32*tc_warps (tcr_shape recipe)) /\ (0<grid)%Z /\
  tcp_grid plan=Z.to_nat grid /\
  tc_parameter_extent function (tcr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (tcr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (tcr_output_position recipe)=Some output_extent /\
  existsb (tc_bound_siteb recipe input_extent weight_extent output_extent) sites=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold tc_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tc_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (tc_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tcr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tcr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tcr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  destruct (_ && _ && _) eqn:Gate;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[Block Grid] Site].
  injection Selected as <-.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe;repeat split;try assumption;try reflexivity.
  - apply Z.eqb_eq;exact Block.
  - apply Z.ltb_lt;exact Grid.
Qed.

(** ** Generalized TF32 convolution plan and geometry (formerly Tf32ConvPrinter) *)
Record tg_print_plan := {
  tgp_shape:tg_shape;
  tgp_geometry:tg_geometry;
  tgp_grid:nat;
  tgp_input:nat; tgp_weight:nat; tgp_output:nat; tgp_rows:nat; tgp_bias:nat;
  tgp_input_extent:Z; tgp_weight_extent:Z; tgp_output_extent:Z; tgp_bias_extent:Z;
  tgp_guard_free:bool;
  tgp_dynamic_smem:bool;
  tgp_prerounded:bool;
  tgp_periodic:bool
}.

Definition tg_threads := 128%nat.
Definition tg_stages := 3%nat.
Definition tg_ceil (a b:nat) := ((a+b-1)/b)%nat.
Definition tg_partialb s := negb (Nat.eqb (tg_out_channels s mod 16) 0).
Definition tg_blockedb s := Nat.ltb 128 (tg_out_channels s).
Definition tg_block_channels s :=
  if tg_blockedb s then (if Nat.eqb (tg_out_channels s mod 128) 0 then 128%nat else 64%nat)
  else if tg_partialb s then (16*tg_ceil (tg_out_channels s) 16)%nat else tg_out_channels s.
Definition tg_warps_n s := if Nat.leb (tg_block_channels s) 64 then 4%nat else 2%nat.
Definition tg_warps_m s := (4/tg_warps_n s)%nat.
Definition tg_wm s g := (tg_mblock g/tg_warps_m s)%nat.
Definition tg_mt s g := (tg_wm s g/16)%nat.
Definition tg_wn s g := (tg_slots g/tg_warps_n s)%nat.
Definition tg_ntl s g := (tg_wn s g/8)%nat.
Definition tg_chunks s := tg_ceil (tg_steps s) 2.
Definition tg_ks_last s := (tg_steps s-2*(tg_chunks s-1))%nat.
Definition tg_kp s := (16*tg_chunks s)%nat.
Definition tg_paddedb s := negb (Nat.eqb (tg_pad_d s) 0 && Nat.eqb (tg_pad_h s) 0 && Nat.eqb (tg_pad_w s) 0).
Definition tg_affineb s :=
  negb (Nat.eqb (tg_stride_d s) 1 && Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_stride_w s) 1 &&
    Nat.eqb (tg_dilation_d s) 1 && Nat.eqb (tg_dilation_h s) 1 && Nat.eqb (tg_dilation_w s) 1) || tg_paddedb s.
Definition tg_splitb s := negb (tg_weight_flipped s) && tg_paddedb s &&
  Nat.eqb (tg_stride_d s) 1 && Nat.eqb (tg_stride_h s) 1 && Nat.eqb (tg_stride_w s) 1 &&
  Nat.eqb (tg_dilation_d s) 1 && Nat.eqb (tg_dilation_h s) 1 && Nat.eqb (tg_dilation_w s) 1.
Definition tg_xalignb s := (tg_weight_flipped s || tg_splitb s) && tg_paddedb s && Nat.eqb (tg_width s mod 4) 0 &&
  negb (Nat.eqb (tg_pad_w s mod 4) 0).
Definition tg_xshift s := if tg_xalignb s then (4-tg_pad_w s mod 4)%nat else 0%nat.
Definition tg_tail_span s := ((tg_kernel_w s-1)*tg_dilation_w s+1)%nat.
Definition tg_span s g := ((tg_cols g-1)*tg_stride_w s+tg_tail_span s+tg_xshift s)%nat.
Definition tg_cs s g := (tg_ceil (tg_span s g) 4*4)%nat.
Definition tg_rs0 s g := (tg_trows g*tg_cs s g)%nat.
Definition tg_rstride s g :=
  let target:=if Nat.eqb (tg_kernel_w s) 1 then 8%nat else 16%nat in
  (tg_rs0 s g+(target+32-tg_rs0 s g mod 32) mod 32)%nat.
Definition tg_srows s := (15/tg_kernel_w s+2)%nat.
Definition tg_bvec s g := tg_ceil (tg_srows s*tg_rstride s g) 4.
Definition tg_bvp s g := tg_ceil (tg_bvec s g) tg_threads.
Definition tg_ttab s := (tg_ceil (tg_kp s) (tg_kernel_w s)+tg_srows s)%nat.
Definition tg_offset_words (periodic:bool) s :=
  if periodic then tg_koff_period (tg_kernel_w s) else tg_kp s.
Definition tg_table_words periodic s := (tg_offset_words periodic s+(if tg_paddedb s then 3 else 1)*tg_ttab s)%nat.
Definition tg_tab_words := tg_table_words false.
Definition tg_astage g := (tg_mblock g*16)%nat.
Definition tg_bstage s g := (tg_bvec s g*4)%nat.
Definition tg_avec g := (tg_mblock g*4)%nat.
Definition tg_avp g := tg_ceil (tg_avec g) tg_threads.
Definition tg_pr s g := (tg_wn s g/2)%nat.
Definition tg_pipeb s := tg_splitb s && negb (tg_bias s) && Nat.ltb 64 (tg_block_channels s) && Nat.leb 1024 (tg_terms s).
Definition tg_stages_of s := if tg_pipeb s then 4%nat else tg_stages.
Definition tg_er s g := if Nat.leb (4*16*tg_wn s g) (tg_astage g*tg_stages_of s) then 16%nat else 8%nat.
Definition tg_rows_tab s := (tg_in_channels s*tg_kernel_d s*tg_kernel_h s)%nat.
Definition tg_stage_words s g := (tg_stages_of s*tg_astage g+tg_stages_of s*tg_bstage s g)%nat.
Definition tg_layout_words periodic s g := (tg_stage_words s g+tg_table_words periodic s+8)%nat.
Definition tg_words := tg_layout_words false.
Definition tg_tab_byte_offset s g := (4*tg_stage_words s g)%nat.
Definition tg_layout_flags_offset periodic s g := (tg_tab_byte_offset s g+4*tg_table_words periodic s)%nat.
Definition tg_layout_bytes periodic s g := (4*tg_layout_words periodic s g)%nat.
Definition tg_flags_byte_offset := tg_layout_flags_offset false.
Definition tg_smem_bytes := tg_layout_bytes false.

Lemma tg_dynamic_layout : forall s g,
  tg_tab_byte_offset s g = (4*tg_stage_words s g)%nat /\
  tg_flags_byte_offset s g = (tg_tab_byte_offset s g+4*tg_tab_words s)%nat /\
  tg_smem_bytes s g = (tg_flags_byte_offset s g+4*8)%nat.
Proof.
  intros;repeat split;unfold tg_smem_bytes,tg_layout_bytes,tg_layout_words,tg_flags_byte_offset,tg_layout_flags_offset,tg_tab_byte_offset.
  rewrite !Nat.mul_add_distr_l;reflexivity.
Qed.

Definition tg_periodic_classb s :=
  Nat.eqb (tg_dilation_w s) 1 && Nat.ltb 0 (tg_kernel_w s) &&
  Nat.ltb (tg_koff_period (tg_kernel_w s)) (tg_kp s) &&
  (tc_fast_z (tg_chunks s) <=? 2147483647)%Z.

Lemma tg_periodic_class_spec : forall s, tg_periodic_classb s=true ->
  tg_dilation_w s=1%nat /\ (0<tg_kernel_w s)%nat /\
  (tg_koff_period (tg_kernel_w s)<tg_kp s)%nat /\ (Z.of_nat (tg_chunks s)<=2147483647)%Z.
Proof.
  intros s H;unfold tg_periodic_classb in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[D W] P] C]. apply Nat.eqb_eq in D;apply Nat.ltb_lt in W,P.
  apply Z.leb_le in C;rewrite tc_fast_z_spec in C;auto.
Qed.

Lemma tg_periodic_chunk_casts : forall s ch, tg_periodic_classb s=true -> (ch<tg_chunks s)%nat ->
  let n:=tg_period_chunks (tg_kernel_w s) in
  (0<Z.of_nat n<=2147483647)%Z /\
  (Z.of_nat ch<=2147483647)%Z /\ (Z.of_nat (ch mod n)<=2147483647)%Z.
Proof.
  intros s ch H Ch n. destruct (tg_periodic_class_spec _ H) as [_ [W [P C]]].
  destruct (tg_koff_period_chunks _ W) as [N M];fold n in N,M.
  pose proof (Nat.mod_upper_bound ch n ltac:(lia));unfold tg_kp in P;lia.
Qed.

Theorem tg_periodic_layout : forall s g, tg_periodic_classb s=true ->
  let p:=tg_offset_words true s in let rows:=if tg_paddedb s then 3%nat else 1%nat in
  tg_table_words true s=(p+rows*tg_ttab s)%nat /\
  tg_layout_bytes true s g=(tg_layout_flags_offset true s g+32)%nat /\
  (tg_layout_bytes true s g+4*(tg_kp s-p)=tg_smem_bytes s g)%nat /\
  forall table row, (table<rows)%nat -> (row<tg_ttab s)%nat ->
    (p+table*tg_ttab s <= p+table*tg_ttab s+row < p+(table+1)*tg_ttab s)%nat /\
    (p+(table+1)*tg_ttab s <= tg_table_words true s)%nat.
Proof.
  intros s g H p rows. destruct (tg_periodic_class_spec _ H) as [_ [_ [P _]]].
  unfold tg_smem_bytes, tg_layout_bytes, tg_layout_words, tg_layout_flags_offset, tg_tab_byte_offset,
    tg_table_words, tg_offset_words. fold rows. unfold p, tg_offset_words. cbv beta iota zeta.
  split;[reflexivity|]. split;[lia|]. split;[lia|].
  intros table row T R.
  assert (End:((table+1)*tg_ttab s <= rows*tg_ttab s)%nat)
    by (apply Nat.mul_le_mono_r;lia).
  rewrite Nat.mul_add_distr_r in End |- *. lia.
Qed.

Definition tg_owt s g := tg_ceil (tg_out_w s) (tg_cols g).
Definition tg_oht s g := tg_ceil (tg_out_h s) (tg_trows g).
Definition tg_pt s g := (tg_out_d s*tg_oht s g*tg_owt s g)%nat.
Definition tg_xstatic s g := Nat.eqb (tg_width s mod 4) 0 && Nat.eqb ((tg_pad_w s+tg_xshift s) mod 4) 0 &&
  (Nat.eqb ((tg_cols g*tg_stride_w s) mod 4) 0 || Nat.eqb (tg_owt s g) 1).
Definition tg_wstatic s := Nat.eqb (tg_terms s mod 4) 0 && negb (tg_weight_flipped s).
Definition tg_pad_offset s := (tg_pad_d s*(tg_height s*tg_width s)+tg_pad_h s*tg_width s+tg_pad_w s)%nat.
Definition tg_interior_d s := (tg_pad_d s+tg_depth s+1-tg_kernel_d s)%nat.
Definition tg_interior_h s g := (tg_pad_h s+tg_height s+2-tg_kernel_h s-tg_trows g)%nat.

Definition tg_geometry_of s slots : tg_geometry :=
  if Nat.leb slots (tg_out_w s) then {|tg_mblock:=tg_block_channels s;tg_slots:=slots;tg_cols:=slots;tg_trows:=1|}
  else {|tg_mblock:=tg_block_channels s;tg_slots:=slots;tg_cols:=tg_out_w s;tg_trows:=slots/tg_out_w s|}.
Definition tg_geometry_fitsb (limit:nat) s g :=
  Nat.leb (tg_words s g*4) limit && Nat.leb (4*tg_er s g*tg_wn s g) (tg_stages_of s*tg_astage g) &&
  Nat.leb 16 (tg_pr s g) && tg_geometry_validb s g.
Definition tg_fit_slots s slots :=
  let ow:=tg_out_w s in
  if Nat.leb slots ow then (32*tg_ceil (tg_ceil ow (tg_ceil ow slots)) 32)%nat
  else (32*tg_ceil (slots/ow*ow) 32)%nat.
Definition tg_balance_slots s slots :=
  let ow:=tg_out_w s in let oh:=tg_out_h s in
  if Nat.leb slots ow then slots
  else (16*tg_ceil (tg_ceil oh (tg_ceil oh (slots/ow))*ow) 16)%nat.
Definition tg_candidates s :=
  let base:=if Nat.leb (tg_block_channels s) 64 then [256%nat;128%nat] else if tg_affineb s then [128%nat;64%nat] else [128%nat] in
  if tg_splitb s then
    (if Nat.leb (tg_block_channels s) 64 then map (tg_fit_slots s) base else map (tg_balance_slots s) base)
  else base.
Definition tg_geometry_fits_wideb (limit:nat) s g :=
  Nat.leb (tg_words s g*4) limit && Nat.leb (4*tg_er s g*tg_wn s g) (tg_stages_of s*tg_astage g+tg_stages_of s*tg_bstage s g) &&
  Nat.leb 16 (tg_pr s g) && tg_geometry_validb s g.
Definition tg_select_geometry (limit:nat) s : option tg_geometry :=
  let oc:=tg_out_channels s in
  if (Nat.eqb (oc mod 16) 0 || (Nat.eqb (oc mod 8) 0 && Nat.leb oc 64 && negb (tg_weight_flipped s) && negb (tg_bias s))) &&
    Nat.ltb 0 oc && (Nat.leb oc 64 || (Nat.leb oc 128 && Nat.eqb (oc mod 32) 0) ||
      (tg_blockedb s && Nat.eqb (oc mod 64) 0 && negb (tg_weight_flipped s))) then
    match filter (tg_geometry_fitsb limit s) (map (tg_geometry_of s) (tg_candidates s)) with
    | g::_=>Some g
    | []=>match filter (tg_geometry_fits_wideb limit s) (map (tg_geometry_of s) (tg_candidates s)) with g::_=>Some g | []=>None end end
  else None.

Definition tg_native_workgroup_limit original s :=
  let static:=subgroup_origin_workgroup_bytes original in
  match tg_select_geometry static s with
  | Some _=>static
  | None=>if tg_splitb s && negb (tg_bias s)
    then Nat.max static (subgroup_origin_optin_workgroup_bytes original) else static
  end.

Definition tg_map {A} (f:nat->A) n := map f (seq 0 n).
Definition tg_multib (plan:tg_print_plan) := Nat.ltb 1 (tg_mblocks (tgp_shape plan) (tgp_geometry plan)).
Definition tg_aligned_epib (plan:tg_print_plan) :=
  let s:=tgp_shape plan in let gm:=tgp_geometry plan in
  Nat.eqb (tg_trows gm) 1 && Nat.eqb (tg_er s gm) 16 && Nat.eqb (tg_pr s gm) 32 && Nat.eqb (tg_warps_n s) 2 &&
  Nat.eqb (tg_out_w s mod 2) 0 && Nat.eqb (tg_out_plane s mod 4) 0.
Definition tg_sa_classes (plan:tg_print_plan) :=
  if Nat.eqb (tg_out_plane (tgp_shape plan) mod 8) 0 then 1%nat else 2%nat.
Definition tg_sa_values (plan:tg_print_plan) : list nat :=
  let s:=tgp_shape plan in let gm:=tgp_geometry plan in
  if tg_aligned_epib plan then
    [2048;512]%nat ++ tg_map (fun k=>k*tg_out_plane s)%nat (tg_sa_classes plan) ++ tg_map (fun r=>64*r)%nat 8 ++
    flat_map (fun i=>tg_map (fun r=>16*i+r)%nat 8) (seq 0 (tg_mt s gm))
  else [].
Definition tg_affine_values (plan:tg_print_plan) : list nat :=
  let s:=tgp_shape plan in let gm:=tgp_geometry plan in
  let offset_words:=tg_offset_words (tgp_periodic plan) s in
  if tg_affineb s then
    [tg_stride_w s;tg_dilation_w s;tg_stride_h s;tg_dilation_h s;tg_stride_d s;tg_dilation_d s;
     tg_stride_d s*(tg_height s*tg_width s);tg_stride_h s*tg_width s;tg_dilation_d s*(tg_height s*tg_width s);
     tg_dilation_h s*tg_width s;tg_tail_span s;tg_pad_w s;tg_pad_h s;tg_pad_d s;tg_pad_offset s+tg_xshift s;tg_depth s;tg_height s;
     offset_words+tg_ttab s;offset_words+2*tg_ttab s;tg_in_channels s*tg_plane s;tg_out_w s;tg_cols gm]%nat
  else [].
Definition tg_index_values (plan:tg_print_plan) : list nat :=
  let s:=tgp_shape plan in let gm:=tgp_geometry plan in let GRID:=tgp_grid plan in
  let offset_words:=tg_offset_words (tgp_periodic plan) s in
  let pr:=tg_pr s gm in
  tc_dedup [] (seq 0 17 ++
    [32;tg_warps_n s;offset_words;tg_threads;tg_kernel_w s;tg_rstride s gm;tg_ttab s;tg_kernel_h s;tg_kernel_d s;tg_plane s;
     tg_height s*tg_width s;tg_width s;tg_rows_tab s;tg_out_channels s*tg_terms s;tg_wm s gm;tg_wn s gm;tg_cols gm;
     tg_trows gm;tg_cs s gm;tg_avec gm;tg_bvec s gm;tg_rs0 s gm;tg_out_channels s-1;tg_out_channels s;tg_pt s gm;GRID;
     tg_owt s gm;tg_oht s gm;tg_in_channels s*tg_plane s;tg_out_h s;tg_cols gm+tg_kernel_w s-1;tg_chunks s-1;tg_chunks s;
     tg_out_h s*tg_out_w s;tg_astage gm*4;tg_bstage s gm*4;tg_stages_of s*tg_astage gm*4;tg_terms s;tg_astage gm;
     tg_bstage s gm;tg_stages_of s*tg_astage gm;tg_er s gm*pr*2;pr;8*pr;tg_out_plane s;tg_out_w s;
     tg_mblock gm*tg_slots gm;tg_slots gm;tg_taps s]%nat ++
    tg_map (fun i=>16*i)%nat (tg_mt s gm) ++ tg_map (fun j=>8*j)%nat (tg_ntl s gm) ++
    tg_map (fun j=>4*j)%nat (tg_ntl s gm) ++
    tg_map (fun i=>i*tg_threads)%nat (Nat.max (tg_avp gm) (tg_bvp s gm)) ++
    tg_map (fun it=>32*it)%nat (tg_er s gm*pr/32) ++
    flat_map (fun i=>[16*i;16*i+8])%nat (seq 0 (tg_mt s gm)) ++
    flat_map (fun j=>[8*j;8*j+1])%nat (seq 0 (tg_ntl s gm)) ++ tg_affine_values plan ++
    (if tg_weight_flipped s then [tg_out_channels s*tg_taps s;tg_taps s-1;tg_pad_w s+tg_xshift s]%nat++tg_map (fun j=>8*j)%nat (tg_mblock gm/8) else []) ++
    (if tg_splitb s then [tg_pad_w s+tg_xshift s;tg_interior_d s;tg_interior_h s gm;tg_pr s gm/16*16]%nat else []) ++
    tg_sa_values plan ++ (if tg_multib plan then [tg_mblocks s gm;tg_mblock gm]%nat else [])).

Definition tp_requested_mode function := match wf_parse_mapped function with
 | Some mapped=>match primitive_attributes (wfm_outer mapped) with
   | [(key,IntegerLiteral mode (NormalizedInteger width Signless))]=>
     if String.eqb key "kcert.window_prerounded" && Nat.eqb width 32 then mode else 0%Z
   | _=>0%Z end
 | None=>0%Z end.
Definition tp_periodic_requestedb function := Z.eqb (tp_requested_mode function) 2.
Definition tp_requestedb function := let mode:=tp_requested_mode function in Z.eqb mode 1 || Z.eqb mode 2.

Definition tp_flag_x (plan:tg_print_plan) := Z.to_nat (tgp_input_extent plan-1).
Definition tp_flag_w (plan:tg_print_plan) := Z.to_nat (tgp_weight_extent plan-1).

Definition tg_sizes_boundb s (upper:Z) :=
  ((upper-1)*tc_fast_z (tg_in_channels s*tg_plane s)+tc_fast_z (tg_out_channels s)*tc_fast_z (tg_terms s)+
   (upper-1)*tc_fast_z (tg_out_plane s)+tc_fast_z (tg_terms s)*tc_fast_z (tg_plane s)+tc_fast_z (tg_plane s)+
   tc_fast_z (tg_terms s)+tc_fast_z (tg_out_plane s)<?4611686018427387904)%Z.
Definition tg_bound_siteb (recipe:tg_recipe) (input_extent weight_extent output_extent bias_extent:Z) (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  let s:=tgr_shape recipe in
  Nat.eqb position (tgr_rows_position recipe) && Nat.eqb identity (wf_rows (tgr_syntax recipe)) && (0<?upper)%Z &&
  ((upper-1)*tc_fast_z (tg_out_plane s)<=?output_extent)%Z &&
  tg_sizes_boundb s upper &&
  (tc_fast_z (tg_active_batches s (Z.to_nat (upper-1))*tg_in_channels s*tg_plane s)<=?input_extent)%Z &&
  (tc_fast_z (tg_out_channels s*tg_terms s)<=?weight_extent)%Z &&
  (tc_fast_z (tg_in_channels s*tg_plane s)<=?input_extent)%Z &&
  (if tg_bias s then (tc_fast_z (tg_out_channels s)<=?bias_extent)%Z else true).
Definition tg_base_plan_of origin (bits:Z) (flags:list bool) sites function : option tg_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tg_check_recipe function with
    | Some recipe=>
      let s:=tgr_shape recipe in
      let parameters:=decoded_function_parameters (tgr_decoded recipe) in
      if tg_origin_matchesb original recipe && nth (tgr_output_position recipe) flags false then
      match tg_select_geometry (tg_native_workgroup_limit original s) s,wf_launch_dimensions function,tc_parameter_extent function (tgr_input_position recipe),
        tc_parameter_extent function (tgr_weight_position recipe),tc_parameter_extent function (tgr_output_position recipe),
        (if tg_bias s then tc_parameter_extent function (tgr_bias_position recipe) else Some 0%Z) with
      | Some g,Some (block,grid),Some input_extent,Some weight_extent,Some output_extent,Some bias_extent=>
        if Z.eqb block (Z.of_nat tg_threads) && (0<?grid)%Z &&
          existsb (tg_bound_siteb recipe input_extent weight_extent output_extent bias_extent) sites then
          Some {|tgp_shape:=s;tgp_geometry:=g;tgp_grid:=Z.to_nat grid;
            tgp_input:=fst (nth (tgr_input_position recipe) parameters (0%nat,ScalarType Index));
            tgp_weight:=fst (nth (tgr_weight_position recipe) parameters (0%nat,ScalarType Index));
            tgp_output:=fst (nth (tgr_output_position recipe) parameters (0%nat,ScalarType Index));
            tgp_rows:=fst (nth (tgr_rows_position recipe) parameters (0%nat,ScalarType Index));
            tgp_bias:=fst (nth (tgr_bias_position recipe) parameters (0%nat,ScalarType Index));
            tgp_input_extent:=input_extent;tgp_weight_extent:=weight_extent;tgp_output_extent:=output_extent;
            tgp_bias_extent:=bias_extent;tgp_guard_free:=false;
            tgp_dynamic_smem:=Nat.ltb (subgroup_origin_workgroup_bytes original) (tg_smem_bytes s g);
            tgp_prerounded:=false;tgp_periodic:=false|}
        else None
      | _,_,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Definition tg_native_plan_of origin (bits:Z) (flags:list bool) sites function : option tg_print_plan :=
  if tp_requestedb function then None else tg_base_plan_of origin bits flags sites function.
Definition tp_classb (plan:tg_print_plan) :=
  let s:=tgp_shape plan in
  tg_splitb s && negb (tg_weight_flipped s) && negb (tg_bias s) && negb (tgp_guard_free plan) && negb (tgp_prerounded plan) &&
  (0<?tgp_input_extent plan)%Z && (0<?tgp_weight_extent plan)%Z.
Definition tp_native_plan_of origin (bits:Z) (flags:list bool) sites function : option tg_print_plan :=
  if tp_requestedb function then
    match tg_base_plan_of origin bits flags sites function with
    | Some plan=>if tp_classb plan && (negb (tp_periodic_requestedb function) || tg_periodic_classb (tgp_shape plan)) then Some plan else None
    | None=>None end
  else None.

Definition tg_narrow_requestedb function := match wf_parse_mapped function with
 | Some mapped=>match primitive_attributes (wfm_outer mapped) with
   | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
     String.eqb key "kcert.window_narrow" && Z.eqb value 1 && Nat.eqb width 32
   | _=>false end
 | None=>false end.
Definition tg_narrow_limit := 1073741824%Z.
Definition tg_narrow_input_room s g rows :=
  ((tg_active_batches s rows+2)*(tg_in_channels s*tg_plane s)+
   (tg_out_d s*tg_stride_d s+tg_kernel_d s*tg_dilation_d s+1)*(tg_height s*tg_width s)+
   ((tg_oht s g+1)*tg_trows g*tg_stride_h s+tg_srows s*tg_stride_h s+tg_kernel_h s*tg_dilation_h s+1)*tg_width s+
   (tg_owt s g+1)*tg_cols g*tg_stride_w s+tg_cs s g+tg_kernel_w s*tg_dilation_w s+tg_pad_offset s+tg_xshift s+16)%nat.
Definition tg_narrow_output_room s g rows :=
  ((tg_active_batches s rows+1)*Nat.max (tg_out_channels s) (tg_mblock g)*tg_out_plane s+
   (tg_out_d s+1)*((tg_oht s g+1)*tg_trows g+1)*((tg_owt s g+1)*tg_cols g+1))%nat.
Definition tg_narrow_weight_room s g := ((Nat.max (tg_out_channels s) (tg_mblock g)+1)*tg_terms s+tg_kp s+16)%nat.
Definition tg_narrow_tiles s g rows grid := (tg_active_batches s rows*tg_pt s g*tg_mblocks s g+grid)%nat.
Definition tg_narrow_site_roomb plan (site:nat*nat*Z) :=
  let '(_,_,upper):=site in let rows:=Z.to_nat (upper-1) in let s:=tgp_shape plan in let g:=tgp_geometry plan in
  (0<?upper)%Z && (tc_fast_z (rows+tg_out_channels s) <? tg_narrow_limit)%Z &&
  (tc_fast_z (tg_narrow_input_room s g rows) <? tg_narrow_limit)%Z &&
  (tc_fast_z (tg_narrow_output_room s g rows) <? tg_narrow_limit)%Z &&
  (tc_fast_z (tg_narrow_tiles s g rows (tgp_grid plan)) <? tg_narrow_limit)%Z.
Definition tg_narrow_classb plan :=
  let s:=tgp_shape plan in let g:=tgp_geometry plan in
  tg_splitb s && negb (tg_weight_flipped s) && negb (tg_bias s) && Nat.ltb 1 (tg_trows g) &&
  negb (tgp_guard_free plan) && Nat.leb (tgp_grid plan) 65535 &&
  (tc_fast_z (tg_narrow_weight_room s g) <? tg_narrow_limit)%Z &&
  forallb (fun value=>(tc_fast_z value <? tg_narrow_limit)%Z) (tg_index_values plan).
Definition tg_narrow_eligibleb origin bits flags sites function :=
  match tc_native_plan_of origin bits flags sites function,tg_native_plan_of origin bits flags sites function with
  | None,Some plan=>tg_narrow_classb plan && existsb (tg_narrow_site_roomb plan) sites
  | _,_=>false end.
Definition tg_narrow_selectedb origin bits flags sites function :=
  tg_narrow_requestedb function && tg_narrow_eligibleb origin bits flags sites function.

Theorem tg_narrow_selection_is_explicit : forall origin bits flags sites function,
  tg_narrow_selectedb origin bits flags sites function=true ->
  tg_narrow_requestedb function=true /\ tc_native_plan_of origin bits flags sites function=None /\
  exists plan,tg_native_plan_of origin bits flags sites function=Some plan /\ tg_narrow_classb plan=true /\
  existsb (tg_narrow_site_roomb plan) sites=true.
Proof.
  intros origin bits flags sites function Selected;unfold tg_narrow_selectedb,tg_narrow_eligibleb in Selected.
  apply Bool.andb_true_iff in Selected as [Requested Eligible];split;[exact Requested|].
  destruct (tc_native_plan_of origin bits flags sites function);[discriminate|].
  destruct (tg_native_plan_of origin bits flags sites function) as [plan|];[|discriminate].
  apply Bool.andb_true_iff in Eligible as [Class Room].
  split;[reflexivity|exists plan;auto].
Qed.
Theorem tg_narrow_site_has_headroom : forall plan position identity upper,
  tg_narrow_site_roomb plan (position,identity,upper)=true ->
  let rows:=Z.to_nat (upper-1) in let s:=tgp_shape plan in let g:=tgp_geometry plan in
  (0<upper)%Z /\ (tc_fast_z (rows+tg_out_channels s)<tg_narrow_limit)%Z /\
  (tc_fast_z (tg_narrow_input_room s g rows)<tg_narrow_limit)%Z /\
  (tc_fast_z (tg_narrow_output_room s g rows)<tg_narrow_limit)%Z /\
  (tc_fast_z (tg_narrow_tiles s g rows (tgp_grid plan))<tg_narrow_limit)%Z.
Proof.
  intros plan position identity upper Room;unfold tg_narrow_site_roomb in Room;cbv zeta in *.
  repeat rewrite Bool.andb_true_iff in Room;destruct Room as [[[[U R] I] O] T].
  repeat split;apply Z.ltb_lt;assumption.
Qed.

Theorem tg_base_plan_requires_recipe : forall origin bits flags sites function plan,
  tg_base_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tg_check_recipe function=Some recipe /\
  tg_origin_matchesb original recipe=true /\ nth (tgr_output_position recipe) flags false=true /\
  tgp_shape plan=tgr_shape recipe /\ tg_select_geometry (tg_native_workgroup_limit original (tgr_shape recipe)) (tgr_shape recipe)=Some (tgp_geometry plan) /\
  exists block grid input_extent weight_extent output_extent bias_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat tg_threads /\ (0<grid)%Z /\
  tgp_grid plan=Z.to_nat grid /\
  tc_parameter_extent function (tgr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (tgr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (tgr_output_position recipe)=Some output_extent /\
  (if tg_bias (tgr_shape recipe) then tc_parameter_extent function (tgr_bias_position recipe) else Some 0%Z)=Some bias_extent /\
  existsb (tg_bound_siteb recipe input_extent weight_extent output_extent bias_extent) sites=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold tg_base_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tg_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (tg_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (tg_select_geometry (tg_native_workgroup_limit original (tgr_shape recipe)) (tgr_shape recipe)) as [g|] eqn:Geometry;[|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tgr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tgr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tgr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  destruct (if tg_bias (tgr_shape recipe) then _ else _) as [be|] eqn:Be;[|discriminate].
  destruct (_ && _ && _) eqn:Gate;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[Block Grid] Site].
  injection Selected as <-.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe,be;repeat split;try assumption;try reflexivity.
  - apply Z.eqb_eq;exact Block.
  - apply Z.ltb_lt;exact Grid.
Qed.
Theorem tg_native_plan_requires_recipe : forall origin bits flags sites function plan,
  tg_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tg_check_recipe function=Some recipe /\
  tg_origin_matchesb original recipe=true /\ nth (tgr_output_position recipe) flags false=true /\
  tgp_shape plan=tgr_shape recipe /\ tg_select_geometry (tg_native_workgroup_limit original (tgr_shape recipe)) (tgr_shape recipe)=Some (tgp_geometry plan) /\
  exists block grid input_extent weight_extent output_extent bias_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat tg_threads /\ (0<grid)%Z /\
  tgp_grid plan=Z.to_nat grid /\
  tc_parameter_extent function (tgr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (tgr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (tgr_output_position recipe)=Some output_extent /\
  (if tg_bias (tgr_shape recipe) then tc_parameter_extent function (tgr_bias_position recipe) else Some 0%Z)=Some bias_extent /\
  existsb (tg_bound_siteb recipe input_extent weight_extent output_extent bias_extent) sites=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold tg_native_plan_of in Selected.
  destruct (tp_requestedb function);[discriminate|exact (tg_base_plan_requires_recipe _ _ _ _ _ _ Selected)].
Qed.
Theorem tg_native_plan_base : forall origin bits flags sites function,
  tp_requestedb function=false -> tg_native_plan_of origin bits flags sites function=tg_base_plan_of origin bits flags sites function.
Proof. intros origin bits flags sites function Unrequested;unfold tg_native_plan_of;rewrite Unrequested;reflexivity. Qed.
Theorem tg_native_plan_requested : forall origin bits flags sites function,
  tp_requestedb function=true -> tg_native_plan_of origin bits flags sites function=None.
Proof. intros origin bits flags sites function Requested;unfold tg_native_plan_of;rewrite Requested;reflexivity. Qed.
Theorem tp_native_plan_base : forall origin bits flags sites function plan,
  tp_native_plan_of origin bits flags sites function=Some plan ->
  tp_requestedb function=true /\ tg_base_plan_of origin bits flags sites function=Some plan /\ tp_classb plan=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold tp_native_plan_of in Selected.
  destruct (tp_requestedb function);[|discriminate].
  destruct (tg_base_plan_of origin bits flags sites function) as [base|];[|discriminate].
  destruct (tp_classb base && _) eqn:Gate;[|discriminate].
  apply Bool.andb_true_iff in Gate as [Class _].
  injection Selected as <-;repeat split;assumption.
Qed.
Theorem tp_periodic_plan_eligible : forall origin bits flags sites function plan,
  tp_native_plan_of origin bits flags sites function=Some plan -> tp_periodic_requestedb function=true ->
  tg_periodic_classb (tgp_shape plan)=true.
Proof.
  intros origin bits flags sites function plan H P;unfold tp_native_plan_of in H.
  destruct (tp_requestedb function);[|discriminate].
  destruct (tg_base_plan_of origin bits flags sites function) as [base|];[|discriminate].
  destruct (tp_classb base && _) eqn:Gate;[|discriminate].
  injection H as <-. apply Bool.andb_true_iff in Gate as [_ S]. rewrite P in S;exact S.
Qed.
Theorem tp_periodic_fragment_lookup : forall origin bits flags sites function plan,
  tp_native_plan_of origin bits flags sites function=Some plan -> tp_periodic_requestedb function=true ->
  let s:=tgp_shape plan in let kw:=tg_kernel_w s in let rs:=tg_rstride s (tgp_geometry plan) in
  forall ch ks lane half, (ch<tg_chunks s)%nat -> (ks<2)%nat -> (half<2)%nat ->
    let i:=(8*ks+lane mod 4+4*half)%nat in
    (ch*16+i < tg_kp s)%nat /\ (tg_periodic_index kw ch i < tg_offset_words true s)%nat /\
    tg_window_koff kw rs (tg_periodic_index kw ch i)=tg_window_koff kw rs (ch*16+i).
Proof.
  intros origin bits flags sites function plan Selected Mode s kw rs ch ks lane half Ch K H i.
  destruct (tg_periodic_class_spec _ (tp_periodic_plan_eligible _ _ _ _ _ _ Selected Mode)) as [_ [W _]].
  split.
  - unfold tg_kp,i;pose proof (Nat.mod_upper_bound lane 4 ltac:(lia));lia.
  - apply tg_fragment_koff_equal;assumption.
Qed.
Theorem tg_native_plan_some_base : forall origin bits flags sites function plan,
  tg_native_plan_of origin bits flags sites function=Some plan -> tg_base_plan_of origin bits flags sites function=Some plan.
Proof. intros origin bits flags sites function plan Selected;unfold tg_native_plan_of in Selected;destruct (tp_requestedb function);[discriminate|exact Selected]. Qed.

(** ** Premised guard-free convolution plan (formerly Tf32PremisedPrinter) *)
Definition tg_free_plan (plan:tg_print_plan) : tg_print_plan :=
  {|tgp_shape:=tgp_shape plan;tgp_geometry:=tgp_geometry plan;tgp_grid:=tgp_grid plan;
    tgp_input:=tgp_input plan;tgp_weight:=tgp_weight plan;tgp_output:=tgp_output plan;tgp_rows:=tgp_rows plan;
    tgp_bias:=tgp_bias plan;tgp_input_extent:=tgp_input_extent plan;tgp_weight_extent:=tgp_weight_extent plan;
    tgp_output_extent:=tgp_output_extent plan;tgp_bias_extent:=tgp_bias_extent plan;tgp_guard_free:=true;tgp_dynamic_smem:=tgp_dynamic_smem plan;tgp_prerounded:=false;tgp_periodic:=false|}.
Definition tg_free_window_classb origin bits flags sites function :=
  match tc_native_plan_of origin bits flags sites function,tg_native_plan_of origin bits flags sites function with
  | None,Some plan=>tg_splitb (tgp_shape plan) && negb (tg_weight_flipped (tgp_shape plan))
  | _,_=>false end.
Definition tg_free_window_requestedb origin bits flags sites function :=
  tg_narrow_selectedb origin bits flags sites function ||
  (tg_narrow_requestedb function && tg_free_window_classb origin bits flags sites function).
Definition tg_premised_plan_of premises origin bits flags sites function :=
  if tg_premises_dischargeb premises function then
    match tg_native_plan_of origin bits flags sites function with
    | Some plan=>if (tg_splitb (tgp_shape plan) || tg_weight_flipped (tgp_shape plan)) &&
        negb (tg_free_window_requestedb origin bits flags sites function) then None else Some (tg_free_plan plan)
    | None=>None end
  else None.

Theorem tg_premised_plan_base : forall premises origin bits flags sites function plan,
  tg_premised_plan_of premises origin bits flags sites function=Some plan ->
  tg_premises_dischargeb premises function=true /\
  exists base,tg_native_plan_of origin bits flags sites function=Some base /\ plan=tg_free_plan base.
Proof.
  intros premises origin bits flags sites function plan Selected;unfold tg_premised_plan_of in Selected.
  destruct (tg_premises_dischargeb premises function);[|discriminate].
  destruct (tg_native_plan_of origin bits flags sites function) as [base|];[|discriminate].
  destruct (_ && _);[discriminate|].
  injection Selected as <-;split;[reflexivity|exists base;split;reflexivity].
Qed.
Theorem tg_free_window_requires_request : forall origin bits flags sites function,
  tg_free_window_requestedb origin bits flags sites function=true -> tg_narrow_requestedb function=true.
Proof.
  intros origin bits flags sites function Requested;unfold tg_free_window_requestedb in Requested.
  apply Bool.orb_true_iff in Requested as [Narrow|[Marked _]%Bool.andb_true_iff];[|exact Marked].
  exact (proj1 (tg_narrow_selection_is_explicit _ _ _ _ _ Narrow)).
Qed.
Theorem tg_free_window_unmarked : forall origin bits flags sites function,
  tg_narrow_requestedb function=false -> tg_free_window_requestedb origin bits flags sites function=false.
Proof.
  intros origin bits flags sites function Unmarked.
  destruct (tg_free_window_requestedb origin bits flags sites function) eqn:Requested;[|reflexivity].
  rewrite (tg_free_window_requires_request _ _ _ _ _ Requested) in Unmarked;discriminate.
Qed.
Theorem tg_free_window_narrow_selected : forall origin bits flags sites function,
  tg_narrow_selectedb origin bits flags sites function=true -> tg_free_window_requestedb origin bits flags sites function=true.
Proof. intros origin bits flags sites function Narrow;unfold tg_free_window_requestedb;rewrite Narrow;reflexivity. Qed.
Theorem tg_premised_plan_unmarked : forall premises origin bits flags sites function,
  tg_narrow_requestedb function=false ->
  tg_premised_plan_of premises origin bits flags sites function=
  if tg_premises_dischargeb premises function then
    match tg_native_plan_of origin bits flags sites function with
    | Some plan=>if tg_splitb (tgp_shape plan) || tg_weight_flipped (tgp_shape plan) then None else Some (tg_free_plan plan)
    | None=>None end
  else None.
Proof.
  intros premises origin bits flags sites function Unmarked;unfold tg_premised_plan_of.
  rewrite (tg_free_window_unmarked _ _ _ _ _ Unmarked);cbn [negb].
  destruct (tg_premises_dischargeb premises function);[|reflexivity].
  destruct (tg_native_plan_of origin bits flags sites function) as [plan|];[|reflexivity].
  rewrite Bool.andb_true_r;reflexivity.
Qed.
Theorem tg_premised_plan_narrow_selected : forall premises origin bits flags sites function,
  tg_narrow_selectedb origin bits flags sites function=true ->
  tg_premised_plan_of premises origin bits flags sites function=
  if tg_premises_dischargeb premises function then
    match tg_native_plan_of origin bits flags sites function with
    | Some plan=>Some (tg_free_plan plan)
    | None=>None end
  else None.
Proof.
  intros premises origin bits flags sites function Narrow;unfold tg_premised_plan_of.
  rewrite (tg_free_window_narrow_selected _ _ _ _ _ Narrow);cbn [negb].
  destruct (tg_premises_dischargeb premises function);[|reflexivity].
  destruct (tg_native_plan_of origin bits flags sites function) as [plan|];[|reflexivity].
  rewrite Bool.andb_false_r;reflexivity.
Qed.

(** ** Explicit three-component split-TF32 convolution plan (formerly SplitTf32ConvPrinter) *)
Definition t3_requested_slots function : option nat := match wf_parse_mapped function with
 | Some mapped=>match primitive_attributes (wfm_outer mapped) with
   | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
     if String.eqb key "kcert.split_tf32_conv" && Nat.eqb width 32 && (Z.eqb value 128 || Z.eqb value 256)
     then Some (Z.to_nat value) else None
   | _=>None end
 | None=>None end.
Definition t3_requestedb function := match t3_requested_slots function with Some _=>true | None=>false end.
Definition t3_with_geometry (base:tg_print_plan) slots : tg_print_plan :=
  {|tgp_shape:=tgp_shape base;tgp_geometry:=tg_geometry_of (tgp_shape base) slots;tgp_grid:=tgp_grid base;
    tgp_input:=tgp_input base;tgp_weight:=tgp_weight base;tgp_output:=tgp_output base;tgp_rows:=tgp_rows base;
    tgp_bias:=tgp_bias base;tgp_input_extent:=tgp_input_extent base;tgp_weight_extent:=tgp_weight_extent base;
    tgp_output_extent:=tgp_output_extent base;tgp_bias_extent:=tgp_bias_extent base;tgp_guard_free:=true;tgp_dynamic_smem:=false;tgp_prerounded:=false;tgp_periodic:=false|}.
Definition t3_candidate_plan_of origin bits flags sites function : option tg_print_plan :=
  match origin,t3_requested_slots function,tg_native_plan_of origin bits flags sites function with
  | Some original,Some slots,Some base=>
    let s:=tgp_shape base in let plan:=t3_with_geometry base slots in let g:=tgp_geometry plan in
    if tg_shape_validb s && t3_classb s && t3_geometryb g && Nat.ltb 0 (tgp_grid plan) && tg_geometry_fitsb (subgroup_origin_workgroup_bytes original) s g &&
      Nat.leb (tgp_grid plan) 65535 &&
      (tc_fast_z (tg_narrow_weight_room s g) <? tg_narrow_limit)%Z &&
      forallb (fun value=>(tc_fast_z value <? tg_narrow_limit)%Z) (tg_index_values plan) &&
      existsb (fun site=>let '(_,argument,_):=site in
        Nat.eqb argument (tgp_rows plan) && tg_narrow_site_roomb plan site) sites then Some plan else None
  | _,_,_=>None end.
Definition t3_native_plan_of premises origin bits flags sites function :=
  if tg_premises_dischargeb premises function then t3_candidate_plan_of origin bits flags sites function else None.

Theorem t3_native_plan_premises : forall premises origin bits flags sites function plan,
  t3_native_plan_of premises origin bits flags sites function=Some plan ->
  tg_premises_dischargeb premises function=true /\
  exists original slots base,origin=Some original /\ t3_requested_slots function=Some slots /\
    tg_native_plan_of origin bits flags sites function=Some base /\ plan=t3_with_geometry base slots /\
    tg_shape_validb (tgp_shape plan)=true /\ t3_classb (tgp_shape plan)=true /\
    t3_geometryb (tgp_geometry plan)=true /\ Nat.ltb 0 (tgp_grid plan)=true /\
    tg_geometry_fitsb (subgroup_origin_workgroup_bytes original) (tgp_shape plan) (tgp_geometry plan)=true.
Proof.
  intros premises origin bits flags sites function plan Planned;unfold t3_native_plan_of in Planned.
  destruct (tg_premises_dischargeb premises function) eqn:Premises;[|discriminate].
  split;[reflexivity|].
  unfold t3_candidate_plan_of in Planned.
  destruct origin as [original|];[|discriminate].
  destruct (t3_requested_slots function) as [slots|] eqn:Slots;[|discriminate].
  destruct (tg_native_plan_of _ _ _ _ _) as [base|] eqn:Base;[|discriminate].
  destruct (_ && _ && _ && _ && _ && _ && _ && _ && _) eqn:Check;[|discriminate].
  injection Planned as <-.
  repeat rewrite Bool.andb_true_iff in Check.
  exists original,slots,base;repeat split;try reflexivity;try assumption;tauto.
Qed.
