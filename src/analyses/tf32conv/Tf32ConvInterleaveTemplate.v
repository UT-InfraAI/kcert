(** The generalized TF32 convolution source with a general scalar epilogue and a phase-interleaved store.

    A stride-2 transposed convolution runs as phase convolutions: each phase stage is a bias-free row-run convolution
    whose rows pair the [SW] width phases of one output channel ([row = image*OC + wp*OCT + c], [OC = OCT*SW]) and
    whose positions are the phase's [HQ x WQ] output pixels ([position = qh*WQ + qw]). This source is the epilogue
    source of Tf32ConvEpilogueTemplate.v whose single store goes to the phase's interleaved position of the final
    NCHW output instead of [obase + p]:

      sum = for t < TERMS iter_args(acc = +0.0) { ... };
      E;                                   (the epilogue, as in Tf32ConvEpilogueTemplate.v)
      wp = channel / OCT; c = channel % OCT; img = r / OC; qh = p / WQ; qw = p % WQ;
      t1 = img*OCT; t2 = t1 + c; t3 = t2*HQ; t4 = t3 + qh; t5 = t4*SH; t6 = t5 + HP;
      t7 = t6*WQ; t8 = t7 + qw; t9 = t8*SW; outidx = t9 + wp;
      output[outidx] = value

    i.e. [outidx = ((img*OCT + c)*(HQ*SH) + (qh*SH + HP))*(WQ*SW) + (qw*SW + wp)], the NCHW index of output channel
    [c] of image [img] at row [qh*SH + HP] and column [qw*SW + wp] of an [(HQ*SH) x (WQ*SW)] plane. [OCT], [WQ],
    [HQ], [SH], [HP] and [SW] are root index constants with [OC = OCT*SW], [OP = HQ*WQ] and [HP < SH]; the map is
    injective on the stage's outputs (Tf32ConvInterleaveIndex.v), a pure index map.

    The fold and the epilogue are checked exactly as in Tf32ConvEpilogueTemplate.v: the projection (the epilogue and
    the index removed, storing the fold result at [obase + p]) passes the convolution template check, and its ids
    are proposed from the tail's last instruction ([tge_propose]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvEpilogueTemplate Tf32ConvInterleaveCrop.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Open Scope nat_scope.

(** ** The interleaved index *)
Record tgi_ids := {
  tgx_oct:nat;tgx_wq:nat;tgx_hq:nat;tgx_sh:nat;tgx_hp:nat;tgx_sw:nat;
  tgx_wp:nat;tgx_c:nat;tgx_img:nat;tgx_qh:nat;tgx_qw:nat;
  tgx_t1:nat;tgx_t2:nat;tgx_t3:nat;tgx_t4:nat;tgx_t5:nat;tgx_t6:nat;tgx_t7:nat;tgx_t8:nat;tgx_t9:nat;tgx_out:nat}.
(** The constants of the interleave: channels per width phase, phase width, phase height, height step, height phase,
    width step. *)
Record tgi_layout := {tgl_oct:Z;tgl_wq:Z;tgl_hq:Z;tgl_sh:Z;tgl_hp:Z;tgl_sw:Z}.

Definition tgi_ix id opcode a b := ScalarInstruction id (tc_index_op opcode) [a;b].
Definition tgi_length := 15.
Definition tgi_pattern syntax ids (x:tgi_ids) : list structured_instruction :=
  let ch:=tid_channel (tgi_base ids) in let r:=wf_row syntax in let j:=wf_column syntax in let oc:=tid_oc (tgi_base ids) in
  [tgi_ix (tgx_wp x) DivU ch (tgx_oct x);
   tgi_ix (tgx_c x) RemU ch (tgx_oct x);
   tgi_ix (tgx_img x) DivU r oc;
   tgi_ix (tgx_qh x) DivU j (tgx_wq x);
   tgi_ix (tgx_qw x) RemU j (tgx_wq x);
   tgi_ix (tgx_t1 x) Mul (tgx_img x) (tgx_oct x);
   tgi_ix (tgx_t2 x) Add (tgx_t1 x) (tgx_c x);
   tgi_ix (tgx_t3 x) Mul (tgx_t2 x) (tgx_hq x);
   tgi_ix (tgx_t4 x) Add (tgx_t3 x) (tgx_qh x);
   tgi_ix (tgx_t5 x) Mul (tgx_t4 x) (tgx_sh x);
   tgi_ix (tgx_t6 x) Add (tgx_t5 x) (tgx_hp x);
   tgi_ix (tgx_t7 x) Mul (tgx_t6 x) (tgx_wq x);
   tgi_ix (tgx_t8 x) Add (tgx_t7 x) (tgx_qw x);
   tgi_ix (tgx_t9 x) Mul (tgx_t8 x) (tgx_sw x);
   tgi_ix (tgx_out x) Add (tgx_t9 x) (tgx_wp x)].

(** The ids of a candidate interleave (the last [tgi_length] tail instructions). *)
Definition tgi_propose_index (index:list structured_instruction) : tgi_ids :=
  let at_:=fun position=>nth position index (UnsupportedInstruction EmptyString) in
  {|tgx_oct:=tc_operand (at_ 0) 1;tgx_wq:=tc_operand (at_ 3) 1;tgx_hq:=tc_operand (at_ 7) 1;tgx_sh:=tc_operand (at_ 9) 1;
    tgx_hp:=tc_operand (at_ 10) 1;tgx_sw:=tc_operand (at_ 13) 1;
    tgx_wp:=tc_result (at_ 0);tgx_c:=tc_result (at_ 1);tgx_img:=tc_result (at_ 2);tgx_qh:=tc_result (at_ 3);
    tgx_qw:=tc_result (at_ 4);tgx_t1:=tc_result (at_ 5);tgx_t2:=tc_result (at_ 6);tgx_t3:=tc_result (at_ 7);
    tgx_t4:=tc_result (at_ 8);tgx_t5:=tc_result (at_ 9);tgx_t6:=tc_result (at_ 10);tgx_t7:=tc_result (at_ 11);
    tgx_t8:=tc_result (at_ 12);tgx_t9:=tc_result (at_ 13);tgx_out:=tc_result (at_ 14)|}.

(** The epilogue and the index of a tail. *)
Definition tgi_split (tail:list structured_instruction) :=
  (firstn (List.length tail-tgi_length) tail,skipn (List.length tail-tgi_length) tail).

(** The layout's constants, read from the root. *)
Definition tgi_layout_of root (x:tgi_ids) : option tgi_layout :=
  match tg_root_index root (tgx_oct x),tg_root_index root (tgx_wq x),tg_root_index root (tgx_hq x),
    tg_root_index root (tgx_sh x),tg_root_index root (tgx_hp x),tg_root_index root (tgx_sw x) with
  | Some oct,Some wq,Some hq,Some sh,Some hp,Some sw=>Some {|tgl_oct:=oct;tgl_wq:=wq;tgl_hq:=hq;tgl_sh:=sh;tgl_hp:=hp;tgl_sw:=sw|}
  | _,_,_,_,_,_=>None end.
(** The layout tiles the stage: [OC = OCT*SW] channel rows pair the width phases, [OP = HQ*WQ] positions are the
    phase's pixels, and [HP] is one of the [SH <= 4096] height phases. *)
Definition tgi_layout_validb s (l:tgi_layout) :=
  (0<?tgl_oct l)%Z && (0<?tgl_wq l)%Z && (0<?tgl_hq l)%Z && (0<?tgl_sh l)%Z && (tgl_sh l<=?4096)%Z && (0<=?tgl_hp l)%Z &&
  (tgl_hp l<?tgl_sh l)%Z &&
  (0<?tgl_sw l)%Z && Z.eqb (Z.of_nat (tg_out_channels s)) (tgl_oct l*tgl_sw l) &&
  Z.eqb (Z.of_nat (tg_out_plane s)) (tgl_hq l*tgl_wq l).

(** The interleaved output index of row [r] and position [j]. *)
Definition tgi_address (oc:Z) (l:tgi_layout) (r j:Z) : Z :=
  (let ch:=r mod oc in
   let wp:=ch/tgl_oct l in let c:=ch mod tgl_oct l in let img:=r/oc in let qh:=j/tgl_wq l in let qw:=j mod tgl_wq l in
   ((((((img*tgl_oct l+c)*tgl_hq l+qh)*tgl_sh l+tgl_hp l)*tgl_wq l+qw)*tgl_sw l)+wp))%Z.
(** The output span of one image: [OCT*HQ*SH*WQ*SW] words. *)
Definition tgi_span (l:tgi_layout) := (tgl_oct l*tgl_hq l*tgl_sh l*tgl_wq l*tgl_sw l)%Z.

(** ** The source check *)
Definition tgi_source_checkb syntax ids s (epilogue index:list structured_instruction) (x:tgi_ids) (l:tgi_layout) :=
  let root:=wf_root syntax in
  tg_source_checkb (tge_projection syntax ids) ids s && negb (tg_bias s) &&
  (match epilogue with []=>false | _=>true end) &&
  (match ep_tail_scope root (tge_base ids) (wf_column syntax) (tge_fixed syntax ids) (tge_initial_scope syntax) epilogue with
   | Some _=>true | None=>false end) &&
  (match ep_tail_value epilogue with Some value=>Nat.eqb value (wf_value syntax) | None=>false end) &&
  forallb (fun id=>negb (ep_literalb root id)) (tge_dot syntax::tge_fixed syntax ids) &&
  tc_distinctb (tge_dot syntax::tge_fixed syntax ids++[tge_base ids;tge_out_index ids;wf_view syntax;
    tid_input (tgi_base ids);tid_weight (tgi_base ids)]++ep_tail_results epilogue) &&
  tc_instructions_equalb (map tc_erase index) (tgi_pattern syntax ids x) &&
  Nat.eqb (tgx_out x) (tge_out_index ids) &&
  tgi_layout_validb s l.

(** A packed crop is stride two on both axes.  Its source checks a final
    remainder for scalar admission; the native extent check proves it is
    the identity at every live store. *)
Definition tgi_crop_validb (l:tgi_layout) crop :=
  match crop with None => true | Some c =>
    Z.eqb (tgl_sh l) 2 && Z.eqb (tgl_sw l) 2 &&
    Z.eqb (crop_full_h c) (tgl_hq l * 2) && Z.eqb (crop_full_w c) (tgl_wq l * 2) &&
    (0 <? crop_h c)%Z && (crop_h c <=? crop_full_h c + 1)%Z &&
    (0 <? crop_w c)%Z && (crop_w c <=? crop_full_w c)%Z &&
    (0 <? crop_capacity c)%Z && (crop_capacity c <? 4611686018427387904)%Z end.

(** The checked recipe: the epilogue recipe of the stage (its convolution, epilogue and views) and the interleave. *)
Record tgi_recipe := {tgir_epilogue:tge_recipe;tgir_index:list structured_instruction;tgir_ids:tgi_ids;tgir_layout:tgi_layout;tgir_crop:option tgi_crop}.

Definition tgi_source_recipe (parameters:list (nat*runtime_type)) (body:structured_region)
  : option (warp_fold_syntax*tg_ids*tg_shape*(nat*nat*nat*nat)*list structured_instruction*list (nat*nat)*
      (list structured_instruction*tgi_ids*tgi_layout*option tgi_crop)) :=
  match tgi_describe body with
  | Some (syntax,crop)=>let ids:=tge_propose syntax in
    let '(epilogue,index):=tgi_split (wf_tail syntax) in let x:=tgi_propose_index index in
    match tg_source_shape syntax ids,tgi_layout_of (wf_root syntax) x with
    | Some s,Some l=>if tgi_source_checkb syntax ids s epilogue index x l && tgi_crop_validb l crop then
      let views:=ep_tail_views epilogue in
      match wf_parameter_position parameters (tid_input (tgi_base ids)),wf_parameter_position parameters (tid_weight (tgi_base ids)),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        tge_view_positions parameters views with
      | Some input,Some weight,Some output,Some rows,Some positions=>
        match nth_error parameters input,nth_error parameters weight,nth_error parameters output,nth_error parameters rows with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index)=>
          if tg_views_checkb parameters syntax ids output && tge_views_checkb parameters output views then
            Some (syntax,ids,s,(input,weight,output,rows),epilogue,positions,(index,x,l,crop)) else None
        | _,_,_,_=>None end
      | _,_,_,_,_=>None end
      else None
    | _,_=>None end
  | None=>None end.

(** The stage keeps its serial source: the exact output-fold mapping ([loop.map_output_folds]) admits only the
    row-major store [obase + p], so the pass maps nothing (Extension.v) and the recipe is read from the serial function
    itself, its own scalar reference. The recipe's mapped skeleton is unused ([tgi_no_mapping]). *)
Definition tgi_no_primitive : normalized_primitive :=
  {|primitive_name:=EmptyString;primitive_operands:=[];primitive_results:=[];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=0%N|}.
Definition tgi_no_header : normalized_block_header :=
  {|normalized_block_count:=0;normalized_block_arguments:=[];normalized_region_attributes:=[]|}.
Definition tgi_no_mapping : wf_mapped :=
  {|wfm_root:=[];wfm_block_id:=0;wfm_grid_dim:=0;wfm_thread_id:=0;wfm_block_dim:=0;
    wfm_outer:=tgi_no_primitive;wfm_outer_header:=tgi_no_header;wfm_row_prefix:=[];
    wfm_inner:=tgi_no_primitive;wfm_inner_header:=tgi_no_header;wfm_column_prefix:=[];
    wfm_fold:=tgi_no_primitive;wfm_fold_header:=tgi_no_header;wfm_fold_body:=[];wfm_fold_yield:=tgi_no_primitive;
    wfm_after:=[];wfm_column_end:=tgi_no_primitive;wfm_row_end:=tgi_no_primitive;wfm_return:=tgi_no_primitive|}.
Definition tgi_check_recipe (function:normalized_function) : option tgi_recipe :=
  match decode_normalized_function Index64 function with
  | Some decoded=>match tgi_source_recipe (decoded_function_parameters decoded)
      (decoded_body (decoded_function_region decoded)) with
    | Some (syntax,ids,s,(input,weight,output,rows),epilogue,views,(index,x,l,crop))=>
      Some {|tgir_epilogue:={|tger_conv:={|tgr_mapped:=tgi_no_mapping;tgr_reference:=function;tgr_decoded:=decoded;
          tgr_syntax:=syntax;tgr_ids:=ids;tgr_shape:=s;tgr_input_position:=input;tgr_weight_position:=weight;
          tgr_output_position:=output;tgr_rows_position:=rows;tgr_bias_position:=0|};
        tger_epilogue:=epilogue;tger_views:=views|};tgir_index:=index;tgir_ids:=x;tgir_layout:=l;tgir_crop:=crop|}
    | None=>None end
  | None=>None end.

(** The pass checks the serial source itself. *)
Definition tgi_check_source {S:Type} (parameters:list (nat*runtime_type)) (_schema:S) (body:structured_region) :=
  tgi_source_recipe parameters body.

Lemma tgi_split_app : forall tail,fst (tgi_split tail)++snd (tgi_split tail)=tail.
Proof. intros tail;unfold tgi_split;cbn [fst snd];apply firstn_skipn. Qed.

Theorem tgi_source_recipe_sound : forall parameters body syntax ids s input weight output rows epilogue views index x l crop,
  tgi_source_recipe parameters body=Some (syntax,ids,s,(input,weight,output,rows),epilogue,views,(index,x,l,crop)) ->
  tgi_describe body=Some (syntax,crop) /\ tgi_crop_validb l crop=true /\ ids=tge_propose syntax /\ tg_source_shape syntax ids=Some s /\
  wf_tail syntax=epilogue++index /\ x=tgi_propose_index index /\ tgi_layout_of (wf_root syntax) x=Some l /\
  tgi_source_checkb syntax ids s epilogue index x l=true /\
  wf_parameter_position parameters (tid_input (tgi_base ids))=Some input /\
  wf_parameter_position parameters (tid_weight (tgi_base ids))=Some weight /\
  wf_parameter_position parameters (wf_view syntax)=Some output /\
  wf_parameter_position parameters (wf_rows syntax)=Some rows /\
  tge_view_positions parameters (ep_tail_views epilogue)=Some views /\
  tg_views_checkb parameters syntax ids output=true /\
  tge_views_checkb parameters output (ep_tail_views epilogue)=true /\
  nth_error parameters rows=Some (wf_rows syntax,ScalarType Index).
Proof.
  intros parameters body syntax ids s input weight output rows epilogue views index x l crop Checked;unfold tgi_source_recipe in Checked.
  destruct (tgi_describe _) as [[found found_crop]|] eqn:Described;[|discriminate].
  pose proof (tgi_split_app (wf_tail found)) as Split.
  destruct (tgi_split (wf_tail found)) as [found_epilogue found_index] eqn:SplitIs;cbn [fst snd] in Split.
  destruct (tg_source_shape found (tge_propose found)) as [shape|] eqn:Shape;[|discriminate].
  destruct (tgi_layout_of (wf_root found) (tgi_propose_index found_index)) as [layout|] eqn:Layout;[|discriminate].
  destruct (tgi_source_checkb found (tge_propose found) shape found_epilogue found_index _ layout && tgi_crop_validb layout found_crop) eqn:Check;[|discriminate].
  apply Bool.andb_true_iff in Check as [Check Crop].
  destruct (wf_parameter_position _ (tid_input (tgi_base _))) as [i|] eqn:I;[|discriminate].
  destruct (wf_parameter_position _ (tid_weight (tgi_base _))) as [wgt|] eqn:W;[|discriminate].
  destruct (wf_parameter_position _ (wf_view _)) as [o|] eqn:O;[|discriminate].
  destruct (wf_parameter_position _ (wf_rows _)) as [r|] eqn:R;[|discriminate].
  destruct (tge_view_positions _ _) as [found_views|] eqn:V;[|discriminate].
  destruct (nth_error _ i) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ wgt) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ o) as [[? [| | |[] ?]]|];try discriminate;
  destruct (nth_error _ r) as [[? [[]| | |]]|] eqn:Rows;try discriminate.
  destruct (tg_views_checkb _ _ _ _ && tge_views_checkb _ _ _) eqn:Views;[|discriminate].
  apply Bool.andb_true_iff in Views as [Tg Tge].
  injection Checked as <- <- <- <- <- <- <- <- <- <- <- <- <-.
  destruct (wf_position_from_sound _ _ _ _ R) as [_ [rows_type RowsAt]];rewrite Nat.sub_0_r in RowsAt.
  repeat split;try assumption;try reflexivity.
  - symmetry;exact Split.
  - rewrite RowsAt in Rows;injection Rows as _ E;rewrite RowsAt,E;reflexivity.
Qed.

Theorem tgi_check_recipe_sound : forall function recipe,tgi_check_recipe function=Some recipe ->
  let erecipe:=tgir_epilogue recipe in let conv:=tger_conv erecipe in
  decode_normalized_function Index64 (tgr_reference conv)=Some (tgr_decoded conv) /\
  tgi_source_recipe (decoded_function_parameters (tgr_decoded conv)) (decoded_body (decoded_function_region (tgr_decoded conv)))=
    Some (tgr_syntax conv,tgr_ids conv,tgr_shape conv,
      (tgr_input_position conv,tgr_weight_position conv,tgr_output_position conv,tgr_rows_position conv),
      tger_epilogue erecipe,tger_views erecipe,(tgir_index recipe,tgir_ids recipe,tgir_layout recipe,tgir_crop recipe)) /\
  tgr_bias_position conv=0.
Proof.
  intros function recipe Checked erecipe conv;unfold tgi_check_recipe in Checked.
  destruct (decode_normalized_function Index64 function) as [decoded|] eqn:Decoded;[|discriminate].
  destruct (tgi_source_recipe _ _) as [[[[[[[syntax ids] s] [[[input weight] output] rows]] epilogue] views] [[[index x] l] crop]]|]
    eqn:Source;[|discriminate].
  injection Checked as <-;split;[exact Decoded|split;[exact Source|reflexivity]].
Qed.

(** A checked recipe is bias-free. *)
Theorem tgi_check_recipe_no_bias : forall function recipe,tgi_check_recipe function=Some recipe ->
  tg_bias (tgr_shape (tger_conv (tgir_epilogue recipe)))=false.
Proof.
  intros function recipe Checked.
  destruct (tgi_check_recipe_sound _ _ Checked) as [_ [Source _]].
  destruct (tgi_source_recipe_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Source) as [_ [_ [_ [_ [_ [_ [_ [SourceChecked _]]]]]]]].
  unfold tgi_source_checkb in SourceChecked;repeat rewrite Bool.andb_true_iff in SourceChecked.
  destruct SourceChecked as [[[[[[[[[_ NoBias] _] _] _] _] _] _] _] _].
  apply Bool.negb_true_iff;exact NoBias.
Qed.
