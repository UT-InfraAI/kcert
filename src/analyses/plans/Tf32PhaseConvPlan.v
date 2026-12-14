(** * Launch plans, phase geometry, and non-synchronizing helpers for TF32
      phase-decomposed convolution, phase epilogue, and block-tap phase
      convolution (#1706 Wave 2).

    Extracted from the retired legacy printers (emit/Tf32PhaseConvPrinter.v,
    emit/Tf32PhaseConvFreePrinter.v, emit/Tf32PhaseEpiloguePrinter.v,
    emit/Tf32PhaseEpilogueFreePrinter.v, emit/Tf32PhaseBlockTapPrinter.v).
    This module prints no synchronization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingOps
  FloatingConversions FloatingMode.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction
  Tf32PhaseBlockTapContraction.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldNative.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseRecipe Tf32PhaseStaging Tf32PhaseDischarge
  Tf32PhaseEpilogueTemplate Tf32PhaseBlockTapRecipe.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.plans Require Import Tf32ConvPlan.
Import ListNotations.
Open Scope string_scope.

(** ** Phase-decomposed convolution plan (formerly Tf32PhaseConvPrinter) *)
Record tq_print_plan := {
  tqp_shape:tq_shape;
  tqp_geometry:tg_geometry;
  tqp_grid:nat;
  tqp_input:nat; tqp_weight:nat; tqp_output:nat; tqp_rows:nat;
  tqp_input_extent:Z; tqp_weight_extent:Z; tqp_output_extent:Z
}.

Definition tq_tap_step step dilation := (step/Nat.gcd step dilation)%nat.
Definition tq_tap_count pad step dilation kernel r :=
  List.length (filter (tq_tap_phaseb pad step dilation r) (seq 0 kernel)).
Definition tq_first_tap pad step dilation kernel r :=
  match filter (tq_tap_phaseb pad step dilation r) (seq 0 kernel) with k::_=>k | []=>0%nat end.
Definition tq_max_terms s := fold_right Nat.max 0%nat (map (tq_phase_count s) (seq 0 (tq_phases s))).

Definition tq_threads := 128%nat.
Definition tq_dims s := if Nat.ltb 1 (tq_out_d s) || Nat.ltb 1 (tq_depth s) || Nat.ltb 1 (tq_kernel_d s) || Nat.ltb 1 (tq_step_d s)
  then 3%nat else if Nat.ltb 1 (tq_out_h s) || Nat.ltb 1 (tq_height s) || Nat.ltb 1 (tq_kernel_h s) || Nat.ltb 1 (tq_step_h s)
  then 2%nat else 1%nat.
Definition tq_entry s := (2+tq_dims s)%nat.
Definition tq_mt g := (tg_mblock g/16)%nat.
Definition tq_sb s g := tq_sub s g.
Definition tq_wns s g := (tq_sb s g/4)%nat.
Definition tq_nts s g := (tq_wns s g/8)%nat.
Definition tq_as := 20%nat.
Definition tq_bs s g := (tq_sb s g+8)%nat.
Definition tq_astage g := (tg_mblock g*tq_as)%nat.
Definition tq_bstage s g := (16*tq_bs s g)%nat.
Definition tq_stage s g := (tq_astage g+tq_bstage s g)%nat.
Definition tq_crows g := Nat.min (tg_mblock g) 32.
Definition tq_cs g := (tg_slots g+4)%nat.
Definition tq_sm_words s g := Nat.max (3*tq_stage s g) (tq_crows g*tq_cs g).
Definition tq_tab_words s := (Nat.max 1 (tq_max_terms s)*tq_entry s)%nat.
Definition tq_bt s g := (tq_threads/tq_sb s g)%nat.
Definition tq_pt s g := tq_tiles_per_batch s g.
Definition tq_run_cols s g := (tq_step_w s*tg_cols g)%nat.
Definition tq_store_cols s g := (tg_trows g*tq_run_cols s g)%nat.
Definition tq_store_passes s g := ((tq_store_cols s g+tq_threads-1)/tq_threads)%nat.

Definition tq_sub_of s :=
  if Nat.leb (tq_out_channels s) 64 then match tq_step_w s with 1%nat=>128%nat | 2%nat=>64%nat | _=>32%nat end
  else match tq_step_w s with 1%nat=>64%nat | _=>32%nat end.
Definition tq_geometry_of s : tg_geometry :=
  let sub:=tq_sub_of s in
  if Nat.leb sub (tq_qw s) then {|tg_mblock:=tq_out_channels s;tg_slots:=tq_step_w s*sub;tg_cols:=sub;tg_trows:=1|}
  else {|tg_mblock:=tq_out_channels s;tg_slots:=tq_step_w s*sub;tg_cols:=tq_qw s;tg_trows:=sub/tq_qw s|}.
Definition tq_geometry_fitsb (limit:nat) s g :=
  Nat.leb ((tq_sm_words s g+tq_tab_words s+8)*4) limit && Nat.leb (tg_mblock g*tg_slots g) 12288 &&
  Nat.eqb (tq_sub s g mod 32) 0 && tq_geometry_validb s g.
Definition tq_select_geometry (limit:nat) s : option tg_geometry :=
  let oc:=tq_out_channels s in
  if Nat.eqb (oc mod 16) 0 && Nat.ltb 0 oc && Nat.leb oc 128 && Nat.ltb 0 (tq_step_w s) then
    let g:=tq_geometry_of s in if tq_geometry_fitsb limit s g then Some g else None
  else None.

Definition tq_axes_of s : list nat := match tq_dims s with 1%nat=>[2%nat] | 2%nat=>[1%nat;2%nat] | _=>[0%nat;1%nat;2%nat] end.
Definition tq_ax_extent s (a:nat) := match a with O=>tq_depth s | S O=>tq_height s | _=>tq_width s end.
Definition tq_ax_kernel s (a:nat) := match a with O=>tq_kernel_d s | S O=>tq_kernel_h s | _=>tq_kernel_w s end.
Definition tq_ax_step s (a:nat) := match a with O=>tq_step_d s | S O=>tq_step_h s | _=>tq_step_w s end.
Definition tq_ax_dil s (a:nat) := match a with O=>tq_dilation_d s | S O=>tq_dilation_h s | _=>tq_dilation_w s end.
Definition tq_ax_pad s (a:nat) := match a with O=>tq_pad_d s | S O=>tq_pad_h s | _=>tq_pad_w s end.
Definition tq_ax_out s (a:nat) := match a with O=>tq_out_d s | S O=>tq_out_h s | _=>tq_out_w s end.
Definition tq_ax_stride s (a:nat) := match a with O=>(tq_height s*tq_width s)%nat | S O=>tq_width s | _=>1%nat end.
Definition tq_ax_slot s (a:nat) := (2+match tq_dims s,a with 1%nat,_=>0 | 2%nat,S O=>0 | 2%nat,_=>1 | _,_=>a end)%nat.
Definition tq_w_first s (rw:nat) := tq_first_tap (tq_pad_w s) (tq_step_w s) (tq_dilation_w s) (tq_kernel_w s) rw.
Definition tq_w_count s (rw:nat) := tq_tap_count (tq_pad_w s) (tq_step_w s) (tq_dilation_w s) (tq_kernel_w s) rw.

Definition tq_phase_values s : list nat :=
  flat_map (fun a=>(flat_map (fun r=>[tq_first_tap (tq_ax_pad s a) (tq_ax_step s a) (tq_ax_dil s a) (tq_ax_kernel s a) r;
    tq_tap_count (tq_ax_pad s a) (tq_ax_step s a) (tq_ax_dil s a) (tq_ax_kernel s a) r]) (seq 0 (tq_ax_step s a)) ++
    [tq_ax_extent s a;tq_ax_kernel s a;tq_ax_step s a;tq_ax_dil s a;tq_ax_pad s a;tq_ax_out s a;tq_ax_stride s a;
     tq_tap_step (tq_ax_step s a) (tq_ax_dil s a);tq_ax_slot s a])%list) (tq_axes_of s).
Definition tq_index_values (plan:tq_print_plan) : list nat :=
  let s:=tqp_shape plan in let gm:=tqp_geometry plan in let GRID:=tqp_grid plan in
  let MB:=tg_mblock gm in let N:=tg_slots gm in let COLS:=tg_cols gm in let TROWS:=tg_trows gm in
  let OC:=tq_out_channels s in let IC:=tq_in_channels s in let TAPS:=tq_taps s in let TERMS:=tq_terms s in
  let PLANE:=tq_plane s in let E:=tq_entry s in let SW:=tq_step_w s in let SB:=tq_sb s gm in let BT:=tq_bt s gm in
  tc_dedup [] ((seq 0 17 ++ seq 0 (S MB) ++
    [32;tq_threads;MB;N;COLS;TROWS;OC;IC;TAPS;TERMS;PLANE;E;OC*TAPS;TAPS-1;IC*PLANE;OC*TERMS;tq_as;tq_bs s gm;tq_cs gm;
     tq_astage gm;tq_stage s gm;tq_wns s gm;BT;SB;tq_crows gm;tq_pt s gm;GRID;tq_dh_phases s;
     tq_out_plane s;tq_step_w s;tq_step_h s;tq_step_d s;tq_out_w s;tq_out_h s;tq_out_d s;tq_width s;
     tq_height s*tq_width s;tq_out_h s*tq_out_w s;tq_kernel_h s;tq_kernel_w s;tq_kernel_h s*tq_kernel_w s;
     8*tq_as;4*tq_bs s gm;8*tq_bs s gm;tq_col_tiles s gm;tq_row_tiles s gm;MB*SB;tq_run_cols s gm;tq_store_cols s gm]%nat ++
    map (fun i=>16*i)%nat (seq 0 (tq_mt gm)) ++ map (fun i=>(16*i)*tq_as)%nat (seq 0 (tq_mt gm)) ++
    map (fun u=>8*u)%nat (seq 0 (SB/8)) ++ map (fun j=>8*j)%nat (seq 0 (tq_nts s gm)) ++ map (fun i=>8*i)%nat (seq 0 (MB/8)) ++
    map (fun i=>(8*i)*TAPS)%nat (seq 0 (MB/8)) ++ map (fun i=>(8*i)*tq_as)%nat (seq 0 (MB/8)) ++
    map (fun i=>BT*i)%nat (seq 0 16) ++ map (fun i=>(BT*i)*tq_bs s gm)%nat (seq 0 16) ++
    map (fun h=>h*tq_crows gm)%nat (seq 0 (MB/tq_crows gm+1)) ++ map (fun u=>u*tq_threads)%nat (seq 0 (tq_store_passes s gm)) ++
    map (fun rr=>rr*tq_cs gm)%nat (seq 0 32) ++
    flat_map (fun rw=>[rw*SB;tq_w_first s rw;tq_w_count s rw]%nat) (seq 0 SW) ++
    flat_map (fun row=>flat_map (fun rw=>flat_map (fun j=>[row*tq_cs gm+rw*SB+8*j;row*tq_cs gm+rw*SB+8*j+1]%nat)
      (seq 0 (tq_nts s gm))) (seq 0 SW)) [0;8;16;24]%nat ++
    seq 0 (S (Nat.max (tq_step_d s) (Nat.max (tq_step_h s) (tq_step_w s)))) ++
    tq_phase_values s)%list).

Definition tq_sizes_boundb s (upper:Z) :=
  ((upper-1)*tc_fast_z (tq_in_channels s*tq_plane s)+tc_fast_z (tq_out_channels s)*tc_fast_z (tq_terms s)+
   (upper-1)*tc_fast_z (tq_out_plane s)+tc_fast_z (tq_terms s)*tc_fast_z (tq_plane s)+tc_fast_z (tq_plane s)+
   tc_fast_z (tq_terms s)+tc_fast_z (tq_out_plane s)+
   tc_fast_z (tq_step_d s*tq_depth s+tq_pad_d s+tq_out_d s+tq_kernel_d s*tq_dilation_d s)+
   tc_fast_z (tq_step_h s*tq_height s+tq_pad_h s+tq_out_h s+tq_kernel_h s*tq_dilation_h s)+
   tc_fast_z (tq_step_w s*tq_width s+tq_pad_w s+tq_out_w s+tq_kernel_w s*tq_dilation_w s)<?4611686018427387904)%Z.
Definition tq_bound_siteb (recipe:tq_recipe) (input_extent weight_extent output_extent:Z) (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  let s:=tqr_shape recipe in
  Nat.eqb position (tqr_rows_position recipe) && Nat.eqb identity (wf_rows (tqr_syntax recipe)) && (0<?upper)%Z &&
  ((upper-1)*tc_fast_z (tq_out_plane s)<=?output_extent)%Z &&
  tq_sizes_boundb s upper &&
  (tc_fast_z (tq_active_batches s (Z.to_nat (upper-1))*tq_in_channels s*tq_plane s)<=?input_extent)%Z &&
  (tc_fast_z (tq_out_channels s*tq_terms s)<=?weight_extent)%Z &&
  (tc_fast_z (tq_in_channels s*tq_plane s)<=?input_extent)%Z.
Definition tq_native_plan_of origin (bits:Z) (flags:list bool) sites function : option tq_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tq_check_recipe function with
    | Some recipe=>
      let s:=tqr_shape recipe in
      let parameters:=decoded_function_parameters (tqr_decoded recipe) in
      if tq_origin_matchesb original recipe && nth (tqr_output_position recipe) flags false then
      match tq_select_geometry (subgroup_origin_workgroup_bytes original) s,wf_launch_dimensions function,tc_parameter_extent function (tqr_input_position recipe),
        tc_parameter_extent function (tqr_weight_position recipe),tc_parameter_extent function (tqr_output_position recipe) with
      | Some g,Some (block,grid),Some input_extent,Some weight_extent,Some output_extent=>
        if Z.eqb block (Z.of_nat tq_threads) && (0<?grid)%Z &&
          existsb (tq_bound_siteb recipe input_extent weight_extent output_extent) sites then
          Some {|tqp_shape:=s;tqp_geometry:=g;tqp_grid:=Z.to_nat grid;
            tqp_input:=fst (nth (tqr_input_position recipe) parameters (0%nat,ScalarType Index));
            tqp_weight:=fst (nth (tqr_weight_position recipe) parameters (0%nat,ScalarType Index));
            tqp_output:=fst (nth (tqr_output_position recipe) parameters (0%nat,ScalarType Index));
            tqp_rows:=fst (nth (tqr_rows_position recipe) parameters (0%nat,ScalarType Index));
            tqp_input_extent:=input_extent;tqp_weight_extent:=weight_extent;tqp_output_extent:=output_extent|}
        else None
      | _,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.

Definition tq_staged_requestedb function := match wf_parse_mapped function with
 | Some mapped=>match primitive_attributes (wfm_outer mapped) with
   | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
     String.eqb key "kcert.phase_staging" && Z.eqb value 1 && Nat.eqb width 32
   | _=>false end
 | None=>false end.
Definition tq_staged_size s upper :=
  (tc_fast_z (tq_active_batches s (Z.to_nat (upper-1))*tq_in_channels s*tq_plane s)+
   tc_fast_z (tq_out_channels s*tq_terms s)+(upper-1)*tc_fast_z (tq_out_plane s)+
   tc_fast_z (tq_terms s*tq_plane s)+tc_fast_z (tq_plane s)+tc_fast_z (tq_terms s)+tc_fast_z (tq_out_plane s)+
   tc_fast_z (tq_step_d s*tq_depth s+tq_pad_d s+tq_out_d s+tq_kernel_d s*tq_dilation_d s)+
   tc_fast_z (tq_step_h s*tq_height s+tq_pad_h s+tq_out_h s+tq_kernel_h s*tq_dilation_h s)+
   tc_fast_z (tq_step_w s*tq_width s+tq_pad_w s+tq_out_w s+tq_kernel_w s*tq_dilation_w s))%Z.
Definition tq_staged_bound_siteb recipe input_extent weight_extent output_extent site :=
 let '(_,_,upper):=site in
 tq_bound_siteb recipe input_extent weight_extent output_extent site &&
 (tq_staged_size (tqr_shape recipe) upper <? 1073741824)%Z.
Definition tq_staged_input_room s rows :=
 ((tq_active_batches s rows+1)*tq_in_channels s*tq_plane s+
  (tq_out_d s+129*tq_step_d s+tq_pad_d s+tq_kernel_d s*tq_dilation_d s)*tq_height s*tq_width s+
  (tq_out_h s+129*tq_step_h s+tq_pad_h s+tq_kernel_h s*tq_dilation_h s)*tq_width s+
  tq_out_w s+129*tq_step_w s+tq_pad_w s+tq_kernel_w s*tq_dilation_w s)%nat.
Definition tq_staged_output_room s rows :=
 ((rows+tq_out_channels s)*tq_out_plane s+
  (tq_out_d s+tq_step_d s)*(tq_out_h s+129*tq_step_h s)*(tq_out_w s+129*tq_step_w s))%nat.
Definition tq_staged_full_bound_siteb recipe plan site :=
 let '(_,_,upper):=site in let rows:=Z.to_nat(upper-1) in let s:=tqr_shape recipe in
 tq_staged_bound_siteb recipe (tqp_input_extent plan) (tqp_weight_extent plan) (tqp_output_extent plan) site &&
 (tc_fast_z (tq_tiles s (tqp_geometry plan) rows) <? 1073741824)%Z &&
 (tc_fast_z (tq_staged_input_room s rows) <? 1073741824)%Z &&
 (tc_fast_z (tq_staged_output_room s rows) <? 1073741824)%Z.
Definition tq_staged_eligibleb origin bits flags sites function :=
 match tq_native_plan_of origin bits flags sites function,tq_check_recipe function with
 | Some plan,Some recipe=>
   Nat.leb (tqp_grid plan) 65535 && Nat.eqb (tg_cols (tqp_geometry plan) mod 4) 0 &&
   forallb (fun value=>(tc_fast_z value <? 1073741824)%Z) (tq_index_values plan) &&
   existsb (tq_staged_full_bound_siteb recipe plan) sites
 | _,_=>false end.
Definition tq_staged_selectedb origin bits flags sites function :=
 tq_staged_requestedb function && tq_staged_eligibleb origin bits flags sites function.

Theorem tq_staged_bound_has_headroom : forall recipe ie we oe site,
 tq_staged_bound_siteb recipe ie we oe site=true ->
 tq_bound_siteb recipe ie we oe site=true /\
 let '(_,_,upper):=site in (tq_staged_size (tqr_shape recipe) upper<1073741824)%Z.
Proof.
 intros recipe ie we oe [[position identity] upper] Checked.
 unfold tq_staged_bound_siteb in Checked;apply Bool.andb_true_iff in Checked as [Base Bound].
 split;[exact Base|apply Z.ltb_lt;exact Bound].
Qed.
Theorem tq_staged_selection_is_explicit : forall origin bits flags sites function,
 tq_staged_selectedb origin bits flags sites function=true -> tq_staged_requestedb function=true /\
 tq_staged_eligibleb origin bits flags sites function=true.
Proof. intros;apply Bool.andb_true_iff;exact H. Qed.

Theorem tq_native_plan_requires_recipe : forall origin bits flags sites function plan,
  tq_native_plan_of origin bits flags sites function=Some plan ->
  exists original recipe,origin=Some original /\ bits=64%Z /\ tq_check_recipe function=Some recipe /\
  tq_origin_matchesb original recipe=true /\ nth (tqr_output_position recipe) flags false=true /\
  tqp_shape plan=tqr_shape recipe /\ tq_select_geometry (subgroup_origin_workgroup_bytes original) (tqr_shape recipe)=Some (tqp_geometry plan) /\
  exists block grid input_extent weight_extent output_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat tq_threads /\ (0<grid)%Z /\
  tqp_grid plan=Z.to_nat grid /\
  tc_parameter_extent function (tqr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (tqr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (tqr_output_position recipe)=Some output_extent /\
  existsb (tq_bound_siteb recipe input_extent weight_extent output_extent) sites=true.
Proof.
  intros origin bits flags sites function plan Selected;unfold tq_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tq_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (tq_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (tq_select_geometry (subgroup_origin_workgroup_bytes original) (tqr_shape recipe)) as [g|] eqn:Geometry;[|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tqr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tqr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tqr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  destruct (_ && _ && _) eqn:Gate;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[Block Grid] Site].
  injection Selected as <-.
  exists original,recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe;repeat split;try assumption;try reflexivity.
  - apply Z.eqb_eq;exact Block.
  - apply Z.ltb_lt;exact Grid.
Qed.

(** ** Guard-free phase convolution plan (formerly Tf32PhaseConvFreePrinter) *)
Definition tqf_native_plan_of premises origin bits flags sites function : option tq_print_plan :=
  if tq_premises_dischargeb premises function then tq_native_plan_of origin bits flags sites function else None.
Theorem tqf_native_plan_base : forall premises origin bits flags sites function plan,
  tqf_native_plan_of premises origin bits flags sites function=Some plan ->
  tq_premises_dischargeb premises function=true /\ tq_native_plan_of origin bits flags sites function=Some plan.
Proof.
  intros premises origin bits flags sites function plan Selected;unfold tqf_native_plan_of in Selected.
  destruct (tq_premises_dischargeb premises function);[split;[reflexivity|exact Selected]|discriminate].
Qed.
Theorem tqf_native_plan_of_other : forall premises origin bits flags sites function,
  tq_premises_dischargeb premises function=false -> tqf_native_plan_of premises origin bits flags sites function=None.
Proof. intros;unfold tqf_native_plan_of;rewrite H;reflexivity. Qed.

(** ** Phase-convolution epilogue plan and scalar text helpers (formerly Tf32PhaseEpiloguePrinter) *)
Record tqe_print_plan := {
  tqep_phase:tq_print_plan;
  tqep_epilogue:list structured_instruction; tqep_root:list structured_instruction;
  tqep_dot:nat; tqep_row:nat; tqep_column:nat; tqep_channel:nat;
  tqep_views:list (nat*Z)
}.

Definition tqe_load_need syntax ids s (rows_cap:Z) (instruction:structured_instruction) : Z :=
  let plane:=Z.of_nat (tq_out_plane s) in
  match instruction with
  | LoadInstruction _ _ [index]=>
    if Nat.eqb index (wf_column syntax) then plane
    else if Nat.eqb index (wf_row syntax) then rows_cap
    else if Nat.eqb index (tid_channel (tqi_base ids)) then Z.of_nat (tq_out_channels s)
    else (rows_cap*plane)%Z
  | _=>0%Z end.
Fixpoint tqe_view_extents function syntax ids s rows_cap (positions:list (nat*nat))
  (epilogue:list structured_instruction) : option (list (nat*Z)) :=
  match positions with
  | []=>Some []
  | (view,position)::rest=>
    match tc_parameter_extent function position,tqe_view_extents function syntax ids s rows_cap rest epilogue with
    | Some extent,Some others=>
      let need:=fold_right Z.max 0%Z (map (tqe_load_need syntax ids s rows_cap)
        (filter (fun instruction=>match instruction with LoadInstruction _ v _=>Nat.eqb v view | _=>false end) epilogue)) in
      if (Z.max 1 need<=?extent)%Z then Some ((view,extent)::others) else None
    | _,_=>None end end.
Definition tqe_rows_upper recipe input_extent weight_extent output_extent (sites:list (nat*nat*Z)) : option Z :=
  match find (tq_bound_siteb recipe input_extent weight_extent output_extent) sites with
  | Some (_,_,upper)=>Some upper | None=>None end.
Definition tqe_native_plan_of origin (bits:Z) (flags:list bool) sites function : option tqe_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tqe_check_recipe function with
    | Some erecipe=>
      let recipe:=tqer_phase erecipe in
      let s:=tqr_shape recipe in let syntax:=tqr_syntax recipe in let ids:=tqr_ids recipe in
      let parameters:=decoded_function_parameters (tqr_decoded recipe) in
      if tq_origin_matchesb original recipe && nth (tqr_output_position recipe) flags false then
      match tq_select_geometry (subgroup_origin_workgroup_bytes original) s,wf_launch_dimensions function,
        tc_parameter_extent function (tqr_input_position recipe),
        tc_parameter_extent function (tqr_weight_position recipe),tc_parameter_extent function (tqr_output_position recipe) with
      | Some g,Some (block,grid),Some input_extent,Some weight_extent,Some output_extent=>
        match tqe_rows_upper recipe input_extent weight_extent output_extent sites with
        | Some upper=>
          match tqe_view_extents function syntax ids s (upper-1) (tqer_views erecipe) (tqer_epilogue erecipe) with
          | Some views=>
            if Z.eqb block (Z.of_nat tq_threads) && (0<?grid)%Z then
              Some {|tqep_phase:={|tqp_shape:=s;tqp_geometry:=g;tqp_grid:=Z.to_nat grid;
                  tqp_input:=fst (nth (tqr_input_position recipe) parameters (0%nat,ScalarType Index));
                  tqp_weight:=fst (nth (tqr_weight_position recipe) parameters (0%nat,ScalarType Index));
                  tqp_output:=fst (nth (tqr_output_position recipe) parameters (0%nat,ScalarType Index));
                  tqp_rows:=fst (nth (tqr_rows_position recipe) parameters (0%nat,ScalarType Index));
                  tqp_input_extent:=input_extent;tqp_weight_extent:=weight_extent;tqp_output_extent:=output_extent|};
                tqep_epilogue:=tqer_epilogue erecipe;tqep_root:=wf_root syntax;tqep_dot:=tqe_dot syntax;
                tqep_row:=wf_row syntax;tqep_column:=wf_column syntax;tqep_channel:=tid_channel (tqi_base ids);
                tqep_views:=views|}
            else None
          | None=>None end
        | None=>None end
      | _,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.


Definition tqe_output_indices (epilogue:list structured_instruction) :=
  flat_map (fun instruction=>match instruction with ScalarInstruction id _ _=>[id] | _=>[] end) epilogue.

Theorem tqe_native_plan_requires_recipe : forall origin bits flags sites function plan,
  tqe_native_plan_of origin bits flags sites function=Some plan ->
  exists original erecipe,origin=Some original /\ bits=64%Z /\ tqe_check_recipe function=Some erecipe /\
  tq_origin_matchesb original (tqer_phase erecipe)=true /\ nth (tqr_output_position (tqer_phase erecipe)) flags false=true /\
  tqp_shape (tqep_phase plan)=tqr_shape (tqer_phase erecipe) /\
  tq_select_geometry (subgroup_origin_workgroup_bytes original) (tqr_shape (tqer_phase erecipe))=Some (tqp_geometry (tqep_phase plan)) /\
  tqep_epilogue plan=tqer_epilogue erecipe /\ tqep_root plan=wf_root (tqr_syntax (tqer_phase erecipe)) /\
  tqep_dot plan=tqe_dot (tqr_syntax (tqer_phase erecipe)) /\ tqep_row plan=wf_row (tqr_syntax (tqer_phase erecipe)) /\
  tqep_column plan=wf_column (tqr_syntax (tqer_phase erecipe)) /\
  tqep_channel plan=tid_channel (tqi_base (tqr_ids (tqer_phase erecipe))) /\
  exists block grid input_extent weight_extent output_extent upper,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat tq_threads /\ (0<grid)%Z /\
  tqp_grid (tqep_phase plan)=Z.to_nat grid /\
  tc_parameter_extent function (tqr_input_position (tqer_phase erecipe))=Some input_extent /\
  tc_parameter_extent function (tqr_weight_position (tqer_phase erecipe))=Some weight_extent /\
  tc_parameter_extent function (tqr_output_position (tqer_phase erecipe))=Some output_extent /\
  tqe_rows_upper (tqer_phase erecipe) input_extent weight_extent output_extent sites=Some upper /\
  tqe_view_extents function (tqr_syntax (tqer_phase erecipe)) (tqr_ids (tqer_phase erecipe)) (tqr_shape (tqer_phase erecipe))
    (upper-1) (tqer_views erecipe) (tqer_epilogue erecipe)=Some (tqep_views plan).
Proof.
  intros origin bits flags sites function plan Selected;unfold tqe_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tqe_check_recipe function) as [erecipe|] eqn:Recipe;[|discriminate].
  destruct (tq_origin_matchesb original _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (tq_select_geometry _ _) as [g|] eqn:Geometry;[|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tqr_input_position _)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tqr_weight_position _)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tqr_output_position _)) as [oe|] eqn:Oe;[|discriminate].
  destruct (tqe_rows_upper _ _ _ _ _) as [upper|] eqn:Upper;[|discriminate].
  destruct (tqe_view_extents _ _ _ _ _ _ _) as [views|] eqn:Views;[|discriminate].
  destruct (_ && _) eqn:Gate;[|discriminate].
  apply Bool.andb_true_iff in Gate as [Block Grid].
  injection Selected as <-.
  exists original,erecipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe,upper;repeat split;try assumption;try reflexivity.
  - apply Z.eqb_eq;exact Block.
  - apply Z.ltb_lt;exact Grid.
Qed.

(** ** Guard-free phase epilogue plan (formerly Tf32PhaseEpilogueFreePrinter) *)
Definition tqef_native_plan_of premises origin bits flags sites function : option tqe_print_plan :=
  if tqe_premises_dischargeb premises function then tqe_native_plan_of origin bits flags sites function else None.
Theorem tqef_native_plan_base : forall premises origin bits flags sites function plan,
  tqef_native_plan_of premises origin bits flags sites function=Some plan ->
  tqe_premises_dischargeb premises function=true /\ tqe_native_plan_of origin bits flags sites function=Some plan.
Proof.
  intros premises origin bits flags sites function plan Selected;unfold tqef_native_plan_of in Selected.
  destruct (tqe_premises_dischargeb premises function);[split;[reflexivity|exact Selected]|discriminate].
Qed.
Theorem tqef_native_plan_of_other : forall premises origin bits flags sites function,
  tqe_premises_dischargeb premises function=false -> tqef_native_plan_of premises origin bits flags sites function=None.
Proof. intros;unfold tqef_native_plan_of;rewrite H;reflexivity. Qed.

(** ** Block-tap phase convolution plan (formerly Tf32PhaseBlockTapPrinter) *)
Record tb_print_plan := {
  tbp_shape:tq_shape;
  tbp_geometry:tb_geometry;
  tbp_grid:nat;
  tbp_input:nat; tbp_weight:nat; tbp_output:nat; tbp_rows:nat;
  tbp_input_extent:Z; tbp_weight_extent:Z; tbp_output_extent:Z
}.

Definition tb_k s := tq_kernel_w s.
Definition tb_p s := tq_pad_w s.
Definition tb_low s := (tb_p s/2)%nat.
Definition tb_shift s r k :=
  let v:=(r+k+2*tb_low s)%nat in
  if Nat.leb (tb_p s) v && Nat.eqb ((v-tb_p s) mod 2) 0 then Some ((v-tb_p s)/2)%nat else None.
Definition tb_noff s :=
  S (fold_right Nat.max 0%nat (flat_map (fun r=>flat_map (fun k=>match tb_shift s r k with Some o=>[o] | None=>[] end)
    (seq 0 (tb_k s))) [0;1]%nat)).
Definition tb_axis_tap s r o :=
  let v:=(2*o+tb_p s)%nat in let lo:=(r+2*tb_low s)%nat in
  if Nat.leb lo v && Nat.ltb (v-lo) (tb_k s) then Some (v-lo)%nat else None.
Definition tb_ng s := (tb_noff s*tb_noff s*tb_noff s)%nat.
Definition tb_gz s G := (G/(tb_noff s*tb_noff s))%nat.
Definition tb_gy s G := ((G/tb_noff s) mod tb_noff s)%nat.
Definition tb_gx s G := (G mod tb_noff s)%nat.
Definition tb_phase_tap s ph G :=
  match tb_axis_tap s (ph/4) (tb_gz s G),tb_axis_tap s ((ph/2) mod 2) (tb_gy s G),tb_axis_tap s (ph mod 2) (tb_gx s G) with
  | Some kd,Some kh,Some kw=>Some ((kd*tb_k s+kh)*tb_k s+kw)%nat | _,_,_=>None end.
Definition tb_usedb s G := existsb (fun ph=>match tb_phase_tap s ph G with Some _=>true | None=>false end) (seq 0 8).
Definition tb_used s := filter (tb_usedb s) (seq 0 (tb_ng s)).
Definition tb_prev s ph G : option nat :=
  fold_left (fun acc G'=>match tb_phase_tap s ph G' with Some _=>Some G' | None=>acc end) (seq 0 G) None.

Definition tb_mrows s := (32/tq_width s)%nat.
Definition tb_ct s := (tq_width s/16)%nat.
Definition tb_nit s g := (tb_band g/tb_mrows s)%nat.
Definition tb_win s := (tb_mrows s+tb_noff s-1)%nat.
Definition tb_nslot s := (tb_win s+2*tb_mrows s)%nat.
Definition tb_col0 s := if Nat.eqb (tb_low s) 0 then 0%nat else 4%nat.
Definition tb_rst s := if Nat.eqb (tq_width s) 32 then 40%nat else 24%nat.
Definition tb_slotw s := (tb_noff s*tq_in_channels s*tb_rst s)%nat.
Definition tb_smem_words s := (tb_nslot s*tb_slotw s)%nat.
Definition tb_smem_bytes s := (4*tb_smem_words s)%nat.
Definition tb_ch4 s := (tq_width s/4)%nat.
Definition tb_cnt s := (tb_noff s*tq_in_channels s*tb_ch4 s)%nat.
Definition tb_threads := 256%nat.
Definition tb_smem_limit := 232448%nat.

Definition tb_printableb s g :=
  tb_shape_validb s && tb_geometry_validb s g &&
  Nat.eqb (tq_kernel_d s) (tb_k s) && Nat.eqb (tq_kernel_h s) (tb_k s) && Nat.ltb 0 (tb_k s) &&
  Nat.eqb (tq_pad_d s) (tb_p s) && Nat.eqb (tq_pad_h s) (tb_p s) &&
  (Nat.eqb (tq_width s) 16 || Nat.eqb (tq_width s) 32) &&
  Nat.leb (tb_noff s) 3 && Nat.leb (tb_low s) (tb_col0 s) &&
  Nat.ltb (tb_col0 s+tq_width s+tb_noff s) (tb_rst s+tb_low s+2) &&
  Nat.eqb (tb_cnt s mod tb_threads) 0 && Nat.eqb (tb_band g mod tb_mrows s) 0 &&
  Nat.leb (tb_smem_bytes s) tb_smem_limit.

Definition tb_band_of s := if Nat.eqb (tq_width s) 16 then 4%nat else if Nat.leb (tb_noff s) 2 then 4%nat else 2%nat.
Definition tb_bound_siteb (recipe:tb_recipe) (input_extent weight_extent output_extent:Z) (site:nat*nat*Z) :=
  let '(position,identity,upper):=site in
  let s:=tbr_shape recipe in
  Nat.eqb position (tbr_rows_position recipe) && Nat.eqb identity (wf_rows (tbr_syntax recipe)) && (0<?upper)%Z &&
  ((upper-1)*tc_fast_z (tq_out_plane s)<=?output_extent)%Z &&
  tq_sizes_boundb s upper &&
  (tc_fast_z (tq_active_batches s (Z.to_nat (upper-1))*tq_in_channels s*tq_plane s)<=?input_extent)%Z &&
  (tc_fast_z (tq_out_channels s*tq_terms s)<=?weight_extent)%Z &&
  (tc_fast_z (tq_in_channels s*tq_plane s)<=?input_extent)%Z.
Definition tb_native_plan_core origin (bits:Z) (flags:list bool) sites function : option tb_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match tb_check_recipe function with
    | Some recipe=>
      let s:=tbr_shape recipe in let band:=tb_band_of s in let g:={|tb_band:=band|} in
      let parameters:=decoded_function_parameters (tbr_decoded recipe) in
      if tb_origin_matchesb original recipe && nth (tbr_output_position recipe) flags false && tb_printableb s g then
      match wf_launch_dimensions function,tc_parameter_extent function (tbr_input_position recipe),
        tc_parameter_extent function (tbr_weight_position recipe),tc_parameter_extent function (tbr_output_position recipe) with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent=>
        if Z.eqb block (Z.of_nat tb_threads) && (0<?grid)%Z &&
          existsb (tb_bound_siteb recipe input_extent weight_extent output_extent) sites then
          Some {|tbp_shape:=s;tbp_geometry:=g;tbp_grid:=Z.to_nat grid;
            tbp_input:=fst (nth (tbr_input_position recipe) parameters (0%nat,ScalarType Index));
            tbp_weight:=fst (nth (tbr_weight_position recipe) parameters (0%nat,ScalarType Index));
            tbp_output:=fst (nth (tbr_output_position recipe) parameters (0%nat,ScalarType Index));
            tbp_rows:=fst (nth (tbr_rows_position recipe) parameters (0%nat,ScalarType Index));
            tbp_input_extent:=input_extent;tbp_weight_extent:=weight_extent;tbp_output_extent:=output_extent|}
        else None
      | _,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end.
Definition tb_native_plan_of premises origin bits flags sites function : option tb_print_plan :=
  if tb_premises_dischargeb premises function then tb_native_plan_core origin bits flags sites function else None.

Theorem tb_native_plan_of_other : forall premises origin bits flags sites function,
  tb_premises_dischargeb premises function=false -> tb_native_plan_of premises origin bits flags sites function=None.
Proof. intros;unfold tb_native_plan_of;rewrite H;reflexivity. Qed.
Theorem tb_native_plan_requires_recipe : forall premises origin bits flags sites function plan,
  tb_native_plan_of premises origin bits flags sites function=Some plan ->
  exists original band recipe,origin=Some original /\ bits=64%Z /\ tb_premises_dischargeb premises function=true /\
  band=tb_band_of (tbr_shape recipe) /\ tb_check_recipe function=Some recipe /\
  tb_origin_matchesb original recipe=true /\ nth (tbr_output_position recipe) flags false=true /\
  tbp_shape plan=tbr_shape recipe /\ tbp_geometry plan={|tb_band:=band|} /\ tb_printableb (tbr_shape recipe) {|tb_band:=band|}=true /\
  exists block grid input_extent weight_extent output_extent,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat tb_threads /\ (0<grid)%Z /\
  tbp_grid plan=Z.to_nat grid /\
  tc_parameter_extent function (tbr_input_position recipe)=Some input_extent /\
  tc_parameter_extent function (tbr_weight_position recipe)=Some weight_extent /\
  tc_parameter_extent function (tbr_output_position recipe)=Some output_extent /\
  existsb (tb_bound_siteb recipe input_extent weight_extent output_extent) sites=true.
Proof.
  intros premises origin bits flags sites function plan Selected;unfold tb_native_plan_of in Selected.
  destruct (tb_premises_dischargeb premises function) eqn:Premises;[|discriminate].
  unfold tb_native_plan_core in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tb_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (tb_origin_matchesb original recipe && _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Printable];apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tbr_input_position recipe)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tbr_weight_position recipe)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tbr_output_position recipe)) as [oe|] eqn:Oe;[|discriminate].
  destruct (_ && _ && _) eqn:Gate;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Gate;destruct Gate as [[Block Grid] Site].
  injection Selected as <-.
  exists original,(tb_band_of (tbr_shape recipe)),recipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe;repeat split;try assumption;try reflexivity.
  - apply Z.eqb_eq;exact Block.
  - apply Z.ltb_lt;exact Grid.
Qed.
