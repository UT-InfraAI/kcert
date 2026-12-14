(** * Launch plans, geometry selectors, and non-synchronizing scalar epilogue
      helpers for row-run TF32 convolution, row-run epilogue, and row-run
      phase-interleaved store (#1706 Wave 2).

    Extracted from the retired legacy printers (emit/Tf32RowConvPrinter.v,
    emit/Tf32RowConvEpiloguePrinter.v, emit/Tf32RowConvInterleavePrinter.v).
    This module prints no synchronization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingOps
  FloatingConversions FloatingMode FloatingSoftware FloatingHardware NormalizedSoftware NormalizedSoftwareApprox
  NormalizedSoftwareLog NormalizedSoftwareErf.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldNative.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvDischarge Tf32ConvEpilogueTemplate
  Tf32ConvInterleaveTemplate Tf32ConvInterleaveCrop Tf32ConvInterleaveCropIndex
  Tf32ConvPackedInterleaveIndex Tf32ConvInterleaveIndex.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Open Scope string_scope.

(** ** Row-run TF32 convolution geometry and plan (formerly Tf32RowConvPrinter) *)
From Kcert.Analyses.plans Require Import Tf32ConvPlan Tf32PhaseConvPlan.

Definition tr_windowb (s:tg_shape) : bool :=
  Nat.eqb (tg_in_channels s) 1 && Nat.eqb (tg_dilation_w s) 1 &&
  Nat.eqb (tg_kernel_w s mod 16) 0 && Nat.eqb (tg_stride_w s mod 4) 0 && Nat.eqb (tg_pad_w s mod 4) 0 &&
  Nat.eqb (tg_width s mod 4) 0 && negb (tg_bias s) && negb (tg_weight_flipped s).
Definition tr_legacy_classb (s:tg_shape) : bool :=
  Nat.eqb (tg_out_channels s) 128 && Nat.eqb (tg_depth s) 1 &&
  Nat.eqb (tg_kernel_d s) 1 && Nat.eqb (tg_pad_d s) 0 && tr_windowb s.
Definition tr_classb (s:tg_shape) : bool :=
  tr_legacy_classb s ||
  (negb (Nat.eqb (tg_depth s) 1) &&
   (Nat.eqb (tg_out_channels s) 64 || Nat.eqb (tg_out_channels s) 128) &&
   Nat.eqb (tg_pad_d s) 0 && Nat.eqb (tg_pad_h s) 0 && Nat.eqb (tg_pad_w s) 0 && tr_windowb s).
Definition tr_mblock s := if Nat.eqb (tg_out_channels s) 64 then 64%nat else 128%nat.
Definition tr_vec s := if Nat.eqb (tg_out_w s mod 4) 0 then 4%nat else if Nat.eqb (tg_out_w s mod 2) 0 then 2%nat else 1%nat.
Definition tr_span s := (tg_ceil (tg_out_w s) (tr_vec s)*tr_vec s)%nat.
Definition tr_high s := Nat.min 128 (tr_span s).
Definition tr_low s := Nat.min 16 (tr_span s).
Definition tr_candidate s cols :=
  let trows:=Nat.min (128/cols) (tg_out_h s) in ((tg_ceil (tg_out_h s) trows*tg_ceil (tg_out_w s) cols)%nat,cols,trows).
Definition tr_pick s (best:nat*nat*nat) k :=
  let cols:=(tr_vec s*k)%nat in
  if Nat.ltb cols (tr_low s) then best else
  let c:=tr_candidate s cols in if Nat.leb (fst (fst c)) (fst (fst best)) then c else best.
Definition tr_choice s := fold_left (tr_pick s) (seq 1 (tr_high s/tr_vec s)) (tr_candidate s (tr_high s)).
Definition tr_geometry s : tg_geometry :=
  let '(_,cols,trows):=tr_choice s in {|tg_mblock:=tr_mblock s;tg_slots:=128;tg_cols:=cols;tg_trows:=trows|}.
Definition tr_packed_requestedb (function:normalized_function) := match wf_parse_mapped function with
 | Some mapped=>match primitive_attributes (wfm_outer mapped) with
   | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
     String.eqb key "kcert.row_packed" && Z.eqb value 1 && Nat.eqb width 32
   | _=>false end
 | None=>false end.
Definition tr_small_packedb function s :=
  tr_packed_requestedb function && Nat.leb (tg_out_plane s) 196 && Nat.ltb 4096 (tg_terms s).
Definition tr_selected_geometry function s :=
  if tr_small_packedb function s then
    {|tg_mblock:=tr_mblock s;tg_slots:=64;tg_cols:=1;tg_trows:=1|}
  else tr_geometry s.

Definition tr_native_plan_of premises origin (bits:Z) (flags:list bool) sites function : option tg_print_plan :=
  if tg_premises_dischargeb premises function then
  match origin with
  | Some original=>if Z.eqb bits 64 then match tg_check_recipe function with
    | Some recipe=>
      let s:=tgr_shape recipe in
      let parameters:=decoded_function_parameters (tgr_decoded recipe) in
      if (if tr_packed_requestedb function then tr_classb s else tr_legacy_classb s) && tg_origin_matchesb original recipe && nth (tgr_output_position recipe) flags false then
      match wf_launch_dimensions function,tc_parameter_extent function (tgr_input_position recipe),
        tc_parameter_extent function (tgr_weight_position recipe),tc_parameter_extent function (tgr_output_position recipe),
        (if tg_bias s then tc_parameter_extent function (tgr_bias_position recipe) else Some 0%Z) with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent,Some bias_extent=>
        if Z.eqb block (Z.of_nat tg_threads) && (0<?grid)%Z &&
          existsb (tg_bound_siteb recipe input_extent weight_extent output_extent bias_extent) sites then
          Some {|tgp_shape:=s;tgp_geometry:=tr_selected_geometry function s;tgp_grid:=Z.to_nat grid;
            tgp_input:=fst (nth (tgr_input_position recipe) parameters (0%nat,ScalarType Index));
            tgp_weight:=fst (nth (tgr_weight_position recipe) parameters (0%nat,ScalarType Index));
            tgp_output:=fst (nth (tgr_output_position recipe) parameters (0%nat,ScalarType Index));
            tgp_rows:=fst (nth (tgr_rows_position recipe) parameters (0%nat,ScalarType Index));
            tgp_bias:=fst (nth (tgr_bias_position recipe) parameters (0%nat,ScalarType Index));
            tgp_input_extent:=input_extent;tgp_weight_extent:=weight_extent;tgp_output_extent:=output_extent;
            tgp_bias_extent:=bias_extent;tgp_guard_free:=true;tgp_dynamic_smem:=false;tgp_prerounded:=false;tgp_periodic:=false|}
        else None
      | _,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end
  else None.

(** ** Row-run epilogue plan and scalar epilogue helpers (formerly Tf32RowConvEpiloguePrinter) *)
Record tre_print_plan := {
  trep_conv:tg_print_plan;
  trep_epilogue:list structured_instruction; trep_root:list structured_instruction;
  trep_dot:nat; trep_row:nat; trep_column:nat; trep_channel:nat;
  trep_views:list (nat*Z)
}.

Definition tge_premises_dischargeb premises function :=
  match tge_check_recipe function with
  | Some recipe=>tg_premise_coversb premises (tgr_input_position (tger_conv recipe)) &&
    tg_premise_coversb premises (tgr_weight_position (tger_conv recipe))
  | None=>false end.

Definition tre_load_need syntax ids s (rows_cap:Z) (instruction:structured_instruction) : Z :=
  let plane:=Z.of_nat (tg_out_plane s) in
  match instruction with
  | LoadInstruction _ _ [index]=>
    if Nat.eqb index (wf_column syntax) then plane
    else if Nat.eqb index (wf_row syntax) then rows_cap
    else if Nat.eqb index (tid_channel (tgi_base ids)) then Z.of_nat (tg_out_channels s)
    else (rows_cap*plane)%Z
  | _=>0%Z end.
Fixpoint tre_view_extents function syntax ids s rows_cap (positions:list (nat*nat))
  (epilogue:list structured_instruction) : option (list (nat*Z)) :=
  match positions with
  | []=>Some []
  | (view,position)::rest=>
    match tc_parameter_extent function position,tre_view_extents function syntax ids s rows_cap rest epilogue with
    | Some extent,Some others=>
      let need:=fold_right Z.max 0%Z (map (tre_load_need syntax ids s rows_cap)
        (filter (fun instruction=>match instruction with LoadInstruction _ v _=>Nat.eqb v view | _=>false end) epilogue)) in
      if (Z.max 1 need<=?extent)%Z then Some ((view,extent)::others) else None
    | _,_=>None end end.

Definition tre_rows_upper recipe input_extent weight_extent output_extent (sites:list (nat*nat*Z)) : option Z :=
  match find (tg_bound_siteb recipe input_extent weight_extent output_extent 0%Z) sites with
  | Some (_,_,upper)=>Some upper | None=>None end.

Definition tre_aligned16b position (aligned:list ((nat*nat)*(Z*string))%type) :=
  existsb (fun site=>Nat.eqb position (fst (fst site)) &&
    Z.eqb (fst (snd site) mod 16) 0 && (16<=?fst (snd site))%Z) aligned.

Definition tre_direct_classb s :=
  Nat.eqb (tg_depth s) 1 && Nat.eqb (tg_kernel_d s) 1 &&
  Nat.eqb (tg_kernel_h s) 3 && Nat.eqb (tg_kernel_w s) 3 &&
  negb (tg_bias s) && negb (tg_weight_flipped s) &&
  (tg_splitb s ||
   (Nat.eqb (tg_in_channels s) 8 && Nat.eqb (tg_out_channels s) 64 && negb (tg_affineb s))).

Definition tre_geometry_of original (recipe:tg_recipe) aligned : option tg_geometry :=
  let s:=tgr_shape recipe in
  if tr_legacy_classb s then Some (tr_geometry s)
  else if tre_direct_classb s then
    if tg_splitb s then
      match tg_select_geometry (tg_native_workgroup_limit original s) s with
      | Some g=>if Nat.eqb (tg_trows g) 1 then Some g else None
      | None=>None end
    else
      let g:=tg_geometry_of s 128 in
      if tg_geometry_fitsb (subgroup_origin_workgroup_bytes original) s g &&
        (negb (tg_xstatic s g) || tre_aligned16b (tgr_input_position recipe) aligned) &&
        (negb (tg_wstatic s) || tre_aligned16b (tgr_weight_position recipe) aligned)
      then Some g else None
  else None.

Definition tre_channel_loadb channel (instruction:structured_instruction) :=
  match instruction with
  | LoadInstruction _ _ [i]=>Nat.eqb i channel
  | LoadInstruction _ _ _=>false
  | _=>true end.

Definition tre_native_plan_of premises origin (bits:Z) (flags:list bool) sites aligned function : option tre_print_plan :=
  if tge_premises_dischargeb premises function && negb (tr_packed_requestedb function) then
  match origin with
  | Some original=>if Z.eqb bits 64 then match tge_check_recipe function with
    | Some erecipe=>
      let recipe:=tger_conv erecipe in
      let s:=tgr_shape recipe in let syntax:=tgr_syntax recipe in let ids:=tgr_ids recipe in
      let parameters:=decoded_function_parameters (tgr_decoded recipe) in
      if (negb (tg_splitb s) || forallb (tre_channel_loadb (tid_channel (tgi_base ids))) (tger_epilogue erecipe)) &&
        tg_origin_matchesb original recipe && nth (tgr_output_position recipe) flags false then
      match wf_launch_dimensions function,tc_parameter_extent function (tgr_input_position recipe),
        tc_parameter_extent function (tgr_weight_position recipe),tc_parameter_extent function (tgr_output_position recipe),
        tre_geometry_of original recipe aligned with
      | Some (block,grid),Some input_extent,Some weight_extent,Some output_extent,Some geometry=>
        match tre_rows_upper recipe input_extent weight_extent output_extent sites with
        | Some upper=>
          match tre_view_extents function syntax ids s (upper-1) (tger_views erecipe) (tger_epilogue erecipe) with
          | Some views=>
            if Z.eqb block (Z.of_nat tg_threads) && (0<?grid)%Z then
              Some {|trep_conv:={|tgp_shape:=s;tgp_geometry:=geometry;tgp_grid:=Z.to_nat grid;
                  tgp_input:=fst (nth (tgr_input_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_weight:=fst (nth (tgr_weight_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_output:=fst (nth (tgr_output_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_rows:=fst (nth (tgr_rows_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_bias:=0%nat;
                  tgp_input_extent:=input_extent;tgp_weight_extent:=weight_extent;tgp_output_extent:=output_extent;
                  tgp_bias_extent:=0%Z;tgp_guard_free:=true;
                  tgp_dynamic_smem:=tg_splitb s && Nat.ltb (subgroup_origin_workgroup_bytes original) (tg_smem_bytes s geometry);tgp_prerounded:=false;tgp_periodic:=false|};
                trep_epilogue:=tger_epilogue erecipe;trep_root:=wf_root syntax;trep_dot:=tge_dot syntax;
                trep_row:=wf_row syntax;trep_column:=wf_column syntax;trep_channel:=tid_channel (tgi_base ids);
                trep_views:=views|}
            else None
          | None=>None end
        | None=>None end
      | _,_,_,_,_=>None end else None
    | None=>None end else None
  | None=>None end
  else None.


Fixpoint tre_hardware_profiles_from (seen:list string) (epilogue:list structured_instruction) : list string :=
  match epilogue with
  | []=>[]
  | FloatingInstruction _ operation _::rest=>
    match match operation with
      | FloatHardwareUnary algorithm=>Some (floating_hardware_profile algorithm)
      | FloatHardwareBinary algorithm=>Some (floating_hardware_binary_profile algorithm)
      | _=>None end with
    | Some name=>if existsb (String.eqb name) seen then tre_hardware_profiles_from seen rest
      else name::tre_hardware_profiles_from (name::seen) rest
    | None=>tre_hardware_profiles_from seen rest end
  | _::rest=>tre_hardware_profiles_from seen rest end.
Definition tre_hardware_profiles epilogue := tre_hardware_profiles_from [] epilogue.

Fixpoint tre_software_profiles_from (seen:list string) (epilogue:list structured_instruction) : list string :=
  match epilogue with
  | []=>[]
  | FloatingInstruction _ (FloatSoftwareUnary algorithm) _::rest=>
    let name:=floating_software_profile algorithm in
    if existsb (String.eqb name) seen then tre_software_profiles_from seen rest
    else name::tre_software_profiles_from (name::seen) rest
  | _::rest=>tre_software_profiles_from seen rest end.
Definition tre_software_profiles epilogue := tre_software_profiles_from [] epilogue.

Theorem tre_native_plan_requires_recipe : forall premises origin bits flags sites aligned function plan,
  tre_native_plan_of premises origin bits flags sites aligned function=Some plan ->
  tge_premises_dischargeb premises function=true /\
  exists original erecipe,origin=Some original /\ bits=64%Z /\ tge_check_recipe function=Some erecipe /\
  (tr_legacy_classb (tgr_shape (tger_conv erecipe))=true \/ tre_direct_classb (tgr_shape (tger_conv erecipe))=true) /\
  tg_origin_matchesb original (tger_conv erecipe)=true /\ nth (tgr_output_position (tger_conv erecipe)) flags false=true /\
  tgp_shape (trep_conv plan)=tgr_shape (tger_conv erecipe) /\
  tre_geometry_of original (tger_conv erecipe) aligned=Some (tgp_geometry (trep_conv plan)) /\
  tgp_guard_free (trep_conv plan)=true /\
  trep_epilogue plan=tger_epilogue erecipe /\ trep_root plan=wf_root (tgr_syntax (tger_conv erecipe)) /\
  trep_dot plan=tge_dot (tgr_syntax (tger_conv erecipe)) /\ trep_row plan=wf_row (tgr_syntax (tger_conv erecipe)) /\
  trep_column plan=wf_column (tgr_syntax (tger_conv erecipe)) /\
  trep_channel plan=tid_channel (tgi_base (tgr_ids (tger_conv erecipe))) /\
  exists block grid input_extent weight_extent output_extent upper,
  wf_launch_dimensions function=Some (block,grid) /\ block=Z.of_nat tg_threads /\ (0<grid)%Z /\
  tgp_grid (trep_conv plan)=Z.to_nat grid /\
  tc_parameter_extent function (tgr_input_position (tger_conv erecipe))=Some input_extent /\
  tc_parameter_extent function (tgr_weight_position (tger_conv erecipe))=Some weight_extent /\
  tc_parameter_extent function (tgr_output_position (tger_conv erecipe))=Some output_extent /\
  tre_rows_upper (tger_conv erecipe) input_extent weight_extent output_extent sites=Some upper /\
  tre_view_extents function (tgr_syntax (tger_conv erecipe)) (tgr_ids (tger_conv erecipe)) (tgr_shape (tger_conv erecipe))
    (upper-1) (tger_views erecipe) (tger_epilogue erecipe)=Some (trep_views plan).
Proof.
  intros premises origin bits flags sites aligned function plan Selected;unfold tre_native_plan_of in Selected.
  destruct (tge_premises_dischargeb premises function) eqn:Discharge;[|discriminate].
  destruct (negb (tr_packed_requestedb function));[|discriminate].
  cbn [andb] in Selected.
  split;[reflexivity|].
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tge_check_recipe function) as [erecipe|] eqn:Recipe;[|discriminate].
  destruct (_ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [[Channels Origin]%Bool.andb_true_iff Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (tc_parameter_extent function (tgr_input_position _)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tgr_weight_position _)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tgr_output_position _)) as [oe|] eqn:Oe;[|discriminate].
  destruct (tre_geometry_of original (tger_conv erecipe) aligned) as [geometry|] eqn:Geometry;[|discriminate].
  assert (Class:tr_legacy_classb (tgr_shape (tger_conv erecipe))=true \/
      tre_direct_classb (tgr_shape (tger_conv erecipe))=true).
  { unfold tre_geometry_of in Geometry.
    destruct (tr_legacy_classb _) eqn:Window;[left;reflexivity|].
    destruct (tre_direct_classb _) eqn:Direct;[right;reflexivity|discriminate]. }
  destruct (tre_rows_upper _ _ _ _ _) as [upper|] eqn:Upper;[|discriminate].
  destruct (tre_view_extents _ _ _ _ _ _ _) as [views|] eqn:Views;[|discriminate].
  destruct (_ && _) eqn:Gate;[|discriminate].
  apply Bool.andb_true_iff in Gate as [Block Grid].
  injection Selected as <-.
  exists original,erecipe;repeat split;try assumption;try reflexivity.
  exists block,grid,ie,we,oe,upper;repeat split;try assumption;try reflexivity.
  - apply Z.eqb_eq;exact Block.
  - apply Z.ltb_lt;exact Grid.
Qed.

(** ** Row-run phase-interleaved plan (formerly Tf32RowConvInterleavePrinter) *)
Record tri_print_plan := {trip_epilogue:tre_print_plan;trip_layout:tgi_layout;trip_crop:option tgi_crop}.

Definition tgi_premises_dischargeb premises function :=
  match tgi_check_recipe function with
  | Some recipe=>tg_premise_coversb premises (tgr_input_position (tger_conv (tgir_epilogue recipe))) &&
    tg_premise_coversb premises (tgr_weight_position (tger_conv (tgir_epilogue recipe)))
  | None=>false end.

Definition tri_address_extentb s (l:tgi_layout) (upper output_extent:Z) :=
  (((upper-2)/Z.of_nat (tg_out_channels s)+1)*tgi_span l<=?output_extent)%Z && (output_extent<?4611686018427387904)%Z.
Definition tri_virtual_extent (crop:option tgi_crop) (extent:Z) :=
  match crop with Some _ => 4611686018427387903%Z | None => extent end.
Definition tri_store_extentb s l crop upper output_extent :=
  match crop with
  | None => tri_address_extentb s l upper output_extent
  | Some c =>
    tri_address_extentb s l upper (tri_virtual_extent crop output_extent) &&
    Z.eqb (crop_capacity c) output_extent &&
    (((upper-2)/Z.of_nat (tg_out_channels s)+1)*tgi_output_span l crop <=? output_extent)%Z
  end.

Definition tri_grid_validb (grid:Z) := (0<?grid)%Z && (grid<=?65535)%Z.
Definition tri_native_plan_of premises origin (bits:Z) (flags:list bool) sites (grid:Z) function : option tri_print_plan :=
  if tgi_premises_dischargeb premises function && negb (tr_packed_requestedb function) then
  match origin with
  | Some original=>if Z.eqb bits 64 then match tgi_check_recipe function with
    | Some irecipe=>
      let erecipe:=tgir_epilogue irecipe in
      let recipe:=tger_conv erecipe in
      let s:=tgr_shape recipe in let syntax:=tgr_syntax recipe in let ids:=tgr_ids recipe in
      let parameters:=decoded_function_parameters (tgr_decoded recipe) in
      if tr_legacy_classb s && tg_origin_matchesb original recipe && nth (tgr_output_position recipe) flags false then
      match tc_parameter_extent function (tgr_input_position recipe),
        tc_parameter_extent function (tgr_weight_position recipe),tc_parameter_extent function (tgr_output_position recipe) with
      | Some input_extent,Some weight_extent,Some output_extent=>
        match tre_rows_upper recipe input_extent weight_extent (tri_virtual_extent (tgir_crop irecipe) output_extent) sites with
        | Some upper=>
          match tre_view_extents function syntax ids s (upper-1) (tger_views erecipe) (tger_epilogue erecipe) with
          | Some views=>
            if tri_grid_validb grid &&
              tri_store_extentb s (tgir_layout irecipe) (tgir_crop irecipe) upper output_extent then
              Some {|trip_epilogue:={|trep_conv:={|tgp_shape:=s;tgp_geometry:=tr_geometry s;tgp_grid:=Z.to_nat grid;
                  tgp_input:=fst (nth (tgr_input_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_weight:=fst (nth (tgr_weight_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_output:=fst (nth (tgr_output_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_rows:=fst (nth (tgr_rows_position recipe) parameters (0%nat,ScalarType Index));
                  tgp_bias:=0%nat;
                  tgp_input_extent:=input_extent;tgp_weight_extent:=weight_extent;tgp_output_extent:=output_extent;
                  tgp_bias_extent:=0%Z;tgp_guard_free:=true;tgp_dynamic_smem:=false;tgp_prerounded:=false;tgp_periodic:=false|};
                trep_epilogue:=tger_epilogue erecipe;trep_root:=wf_root syntax;trep_dot:=tge_dot syntax;
                trep_row:=wf_row syntax;trep_column:=wf_column syntax;trep_channel:=tid_channel (tgi_base ids);
                trep_views:=views|};trip_layout:=tgir_layout irecipe;trip_crop:=tgir_crop irecipe|}
            else None
          | None=>None end
        | None=>None end
      | _,_,_=>None end else None
    | None=>None end else None
  | None=>None end
  else None.

Lemma tri_coalesced_address : forall oc op l c batch channel pos residue,
  tgi_layout_facts oc op l -> tgi_crop_validb l (Some c)=true ->
  tgl_oct l=64%Z -> (0<=batch)%Z -> (0<=channel<64)%Z -> (0<=residue<2)%Z ->
  (0<=pos<op)%Z ->
  let row:=(128*batch+64*residue+channel)%Z in
  let h:=(2*(pos/tgl_wq l)+tgl_hp l)%Z in
  let w:=(2*(pos mod tgl_wq l)+residue)%Z in
  tgi_store_address (Some c) (tgi_address oc l row pos) =
    if (h <? crop_h c)%Z && (w <? crop_w c)%Z
    then Some ((((64*batch+channel)*crop_h c+h)*crop_w c+w)%Z) else None.
Proof.
  intros oc op l c batch channel pos residue Layout Crop Channels B C R P; cbv zeta.
  cbn [tgi_store_address].
  rewrite (tgi_crop_scatter oc op l c (128*batch+64*residue+channel)%Z pos Layout Crop ltac:(lia) P).
  unfold packed_interleave_store.
  rewrite Channels.
  replace (128*batch+64*residue+channel)%Z with (batch*128+(residue*64+channel))%Z by ring.
  change (2*64)%Z with 128%Z.
  destruct (tgi_digit batch (residue*64+channel) 128 ltac:(lia)) as [D M].
  destruct (tgi_digit residue channel 64 C) as [DC MC].
  rewrite D, M, DC, MC.
  replace (batch*64)%Z with (64*batch)%Z by ring.
  reflexivity.
Qed.

Theorem tri_native_plan_requires_recipe : forall premises origin bits flags sites grid function plan,
  tri_native_plan_of premises origin bits flags sites grid function=Some plan ->
  tgi_premises_dischargeb premises function=true /\
  exists original irecipe,origin=Some original /\ bits=64%Z /\ tgi_check_recipe function=Some irecipe /\
  let erecipe:=tgir_epilogue irecipe in
  tr_legacy_classb (tgr_shape (tger_conv erecipe))=true /\
  tg_origin_matchesb original (tger_conv erecipe)=true /\ nth (tgr_output_position (tger_conv erecipe)) flags false=true /\
  tgp_shape (trep_conv (trip_epilogue plan))=tgr_shape (tger_conv erecipe) /\
  tgp_geometry (trep_conv (trip_epilogue plan))=tr_geometry (tgr_shape (tger_conv erecipe)) /\
  tgp_guard_free (trep_conv (trip_epilogue plan))=true /\
  trep_epilogue (trip_epilogue plan)=tger_epilogue erecipe /\ trip_layout plan=tgir_layout irecipe /\ trip_crop plan=tgir_crop irecipe /\
  exists input_extent weight_extent output_extent upper,
  (0<grid<=65535)%Z /\
  tgp_grid (trep_conv (trip_epilogue plan))=Z.to_nat grid /\
  tc_parameter_extent function (tgr_input_position (tger_conv erecipe))=Some input_extent /\
  tc_parameter_extent function (tgr_weight_position (tger_conv erecipe))=Some weight_extent /\
  tc_parameter_extent function (tgr_output_position (tger_conv erecipe))=Some output_extent /\
  tgp_output_extent (trep_conv (trip_epilogue plan))=output_extent /\
  tre_rows_upper (tger_conv erecipe) input_extent weight_extent (tri_virtual_extent (tgir_crop irecipe) output_extent) sites=Some upper /\
  tri_store_extentb (tgr_shape (tger_conv erecipe)) (tgir_layout irecipe) (tgir_crop irecipe) upper output_extent=true.
Proof.
  intros premises origin bits flags sites grid function plan Selected;unfold tri_native_plan_of in Selected.
  destruct (tgi_premises_dischargeb premises function) eqn:Discharge;[|discriminate].
  destruct (negb (tr_packed_requestedb function));[|discriminate].
  cbn [andb] in Selected.
  split;[reflexivity|].
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (tgi_check_recipe function) as [irecipe|] eqn:Recipe;[|discriminate].
  destruct (tr_legacy_classb _ && _ && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  apply Bool.andb_true_iff in Origin as [Class Origin].
  destruct (tc_parameter_extent function (tgr_input_position _)) as [ie|] eqn:Ie;[|discriminate].
  destruct (tc_parameter_extent function (tgr_weight_position _)) as [we|] eqn:We;[|discriminate].
  destruct (tc_parameter_extent function (tgr_output_position _)) as [oe|] eqn:Oe;[|discriminate].
  destruct (tre_rows_upper _ _ _ _ _) as [upper|] eqn:Upper;[|discriminate].
  destruct (tre_view_extents _ _ _ _ _ _ _) as [views|] eqn:Views;[|discriminate].
  destruct (tri_grid_validb grid && _) eqn:Gate;[|discriminate].
  apply Bool.andb_true_iff in Gate as [Gate Extent].
  unfold tri_grid_validb in Gate;apply Bool.andb_true_iff in Gate as [Grid0 Grid1].
  injection Selected as <-.
  exists original,irecipe;repeat split;try assumption;try reflexivity.
  exists ie,we,oe,upper;repeat split;try assumption;try reflexivity.
  - apply Z.ltb_lt;exact Grid0.
  - apply Z.leb_le;exact Grid1.
Qed.

Definition tri_block_threads : Z := Z.of_nat tg_threads.
