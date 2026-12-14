(** A bias-free convolution with the ordinary scalar epilogue followed by
    a guarded scatter. The scalar source spells the two crop offsets as
    unsigned rotations in the physical plane. This keeps every index
    intermediate nonnegative, including halo slots. The native stores
    can subtract the offsets directly under their guards. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lists.List Strings.String Lia.
From Kcert.Spec.ir Require Import FloatingOps FloatingHardware Scalar ScalarOps StaticTypes RuntimeTypes RuntimeBinding StructuredIR
  NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvEpilogueTemplate
  Tf32ConvInterleaveTemplate Tf32ConvInterleaveCrop Tf32ConvInterleaveIndex.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource.
From Kcert.Analyses.wgmma Require Import WgmmaConvPhaseLayout.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Local Open Scope Z_scope.

(** [wci_fold] selects the W-folded (sub-pixel) store of #1083 (WgmmaConvPhaseLayout [wc_fold_store]): the
    convolution's channel row [row] is [2 * (NCHW row) + W parity], so the W parity is [row mod 2] and the stored
    NCHW row is [row / 2]. A folded map carries [wc_phase_x = 0] and the W axis is checked at parity 0, which
    covers parity 1 as well. *)
Record wci_map := {
  wci_layout:wc_phase_layout; wci_plane_h:Z; wci_height:Z; wci_width:Z; wci_capacity:Z; wci_fold:bool;
  wci_nhwc:option Z
}.
Definition wci_axis_validb dim extent off phase :=
  (0 <? dim) && (0 <? extent) && (0 <=? off) && (off <=? dim) &&
  (0 <=? phase) && (phase <? 2) && (extent <=? (dim-off)*2+phase).
Definition wci_x m := if wci_fold m then 0 else wc_phase_x (wci_layout m).
Definition wci_nhwc_validb s m :=
  match wci_nhwc m with
  | None=>true
  | Some channels=>(0 <? channels) && Z.eqb channels (tc_fast_z (tg_out_channels s)) &&
      Z.eqb (wci_plane_h m) 1 && Z.eqb (wci_height m) 1 &&
      Z.eqb (wci_width m) (wc_phase_pitch (wci_layout m)) && negb (wci_fold m)
  end.
Definition wci_map_validb s m :=
  let l:=wci_layout m in
  wci_axis_validb (wci_plane_h m) (wci_height m) (wc_phase_top l) (wc_phase_y l) &&
  wci_axis_validb (wc_phase_pitch l) (wci_width m) (wc_phase_left l) (wci_x m) &&
  Z.eqb (tc_fast_z (tg_out_plane s)) (wci_plane_h m*wc_phase_pitch l) &&
  (0 <? wci_capacity m) && ((wci_capacity m <? 4611686018427387904) && wci_nhwc_validb s m).

Definition wci_nhwc_address width channels row position :=
  (row/channels*width+position)*channels+row mod channels.

(** The store of a map: the phase store, or the fold store. *)
Definition wci_store m : Z -> Z -> option Z :=
  match wci_nhwc m with
  | Some channels=>fun row position=>Some (wci_nhwc_address (wci_width m) channels row position)
  | None=>if wci_fold m then wc_fold_store (wci_height m) (wci_width m) (wci_layout m)
    else wc_phase_store (wci_height m) (wci_width m) (wci_layout m)
  end.

Definition wci_coord q dim off phase :=
  PgAdd (PgMul (PgRem (PgAdd q (PgConst (dim-off))) dim) (PgConst 2)) (PgConst phase).
Definition wci_h m :=
  match wci_nhwc m with
  | Some _=>PgRem PgIndex 1
  | None=>let l:=wci_layout m in
    wci_coord (PgRem (PgDiv PgIndex (wc_phase_pitch l)) (wci_plane_h m))
      (wci_plane_h m) (wc_phase_top l) (wc_phase_y l)
  end.
Definition wci_row m := PgDiv PgIndex (wci_plane_h m*wc_phase_pitch (wci_layout m)).
Definition wci_w m :=
  match wci_nhwc m with
  | Some _=>PgRem PgIndex (wci_width m)
  | None=>let l:=wci_layout m in
    if wci_fold m then
      PgAdd (PgMul (PgRem (PgAdd (PgRem PgIndex (wc_phase_pitch l)) (PgConst (wc_phase_pitch l-wc_phase_left l)))
        (wc_phase_pitch l)) (PgConst 2)) (PgRem (wci_row m) 2)
    else wci_coord (PgRem PgIndex (wc_phase_pitch l)) (wc_phase_pitch l) (wc_phase_left l) (wc_phase_x l)
  end.
Definition wci_addr m :=
  let width:=wci_width m in
  let offset:=match wci_nhwc m with
  | Some channels=>
    let row:=PgDiv PgIndex width in
    let pixel:=PgAdd (PgMul (PgDiv row channels) (PgConst width)) (wci_w m) in
    PgAdd (PgMul pixel (PgConst channels)) (PgRem row channels)
  | None=>let row:=if wci_fold m then PgDiv (wci_row m) 2 else wci_row m in
    let h:=PgAdd (PgMul row (PgConst (wci_height m))) (wci_h m) in
    PgAdd (PgMul h (PgConst width)) (wci_w m)
  end in PgRem offset (wci_capacity m).

Record wci_sink := {
  wci_ops:list structured_instruction; wci_guards:list structured_instruction; wci_address_id:nat
}.
Definition wci_finish syntax sink :=
  let gs:=wci_guards sink in let stop:=RegionEnd YieldExit [] in
  fold_right RegionDo (fold_right RegionDo
    (RegionDo (IfInstruction (crop_id gs 2) [] []
      (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wci_address_id sink]) stop) stop) stop)
    gs) (wci_ops sink).
Definition wci_column sink syntax := wf_column_with syntax (wf_after_fold_with syntax (wci_finish syntax sink)).
(** The index ops before the three guards: 17 for the phase store, 19 for the fold store (the row's parity and
    half are two more ops). *)
Definition wci_op_count (fold:bool) := if fold then 19%nat else 17%nat.
Definition wci_parse_store_tail k body :=
  let '(all,rest):=wf_take_straight body in
  match rest with
  | RegionDo (IfInstruction _ [] [] (RegionDo (StoreInstruction view value [a]) (RegionEnd YieldExit []))
      (RegionEnd YieldExit [])) (RegionEnd YieldExit []) =>
    let n:=(List.length all - (k+3))%nat in let suffix:=skipn n all in let ep:=firstn n all in
    Some (ep,view,value,tc_result (last ep (UnsupportedInstruction EmptyString)),
      {|wci_ops:=firstn k suffix;wci_guards:=skipn k suffix;wci_address_id:=a|})
  | _=>None end.
Definition wci_parse_tail_with fold := wci_parse_store_tail (wci_op_count fold).
Definition wci_parse_tail := wci_parse_tail_with false.

(** The literals: the phase store reads ops 0, 1, 2, 5, 7, 10 and 16; the fold store ops 0, 1, 2, 5, 7 and 18 (its
    W parity is the row's). *)
Definition wci_map_of_with fold syntax sink :=
  let ops:=wci_ops sink in let guards:=wci_guards sink in
  let lit xs k:=tg_root_index (wf_root syntax) (crop_arg xs k 1) in
  let px:=if fold:bool then Some 0 else lit ops 10%nat in
  match lit ops 0%nat,lit ops 1%nat,lit ops 2%nat,lit ops 5%nat,lit ops 7%nat,px,
        lit guards 0%nat,lit guards 1%nat,lit ops (if fold then 18 else 16)%nat with
  | Some pitch,Some ph,Some ry,Some y,Some rx,Some x,Some h,Some w,Some cap=>
    Some {|wci_layout:={|wc_phase_pitch:=pitch;wc_phase_top:=ph-ry;wc_phase_left:=pitch-rx;
      wc_phase_y:=y;wc_phase_x:=x|};wci_plane_h:=ph;wci_height:=h;wci_width:=w;wci_capacity:=cap;
      wci_fold:=fold;wci_nhwc:=None|}
  | _,_,_,_,_,_,_,_,_=>None end.
Definition wci_map_of := wci_map_of_with false.

Definition wci_nhwc_map_of syntax sink :=
  let lit xs k:=tg_root_index (wf_root syntax) (crop_arg xs k 1) in
  match lit (wci_ops sink) 3%nat,lit (wci_guards sink) 1%nat,lit (wci_ops sink) 9%nat with
  | Some channels,Some width,Some capacity=>
      Some {|wci_layout:={|wc_phase_pitch:=width;wc_phase_top:=0;wc_phase_left:=0;
          wc_phase_y:=0;wc_phase_x:=0|};wci_plane_h:=1;wci_height:=1;wci_width:=width;
          wci_capacity:=capacity;wci_fold:=false;wci_nhwc:=Some channels|}
  | _,_,_=>None end.

Definition wci_exprb (t:pg_table) id e :=
  match t id with Some f=>if pg_expr_eq_dec f e then true else false | None=>false end.
Definition wci_guards_pattern gs :=
  [crop_cmp (crop_id gs 0) (crop_arg gs 0 0) (crop_arg gs 0 1);
   crop_cmp (crop_id gs 1) (crop_arg gs 1 0) (crop_arg gs 1 1);
   ScalarInstruction (crop_id gs 2) (tc_op (Binary And) [Integer W1;Integer W1] (Integer W1))
      [crop_id gs 0;crop_id gs 1]].
Definition wci_sink_checkb syntax sink m :=
  let gs:=wci_guards sink in
  match pg_indices (wci_capacity m-1) (pg_initial (wf_root syntax) (wf_index syntax)) (wci_ops sink) with
  | Some t=>wci_exprb t (crop_arg gs 0 0) (wci_h m) && wci_exprb t (crop_arg gs 0 1) (PgConst (wci_height m)) &&
    wci_exprb t (crop_arg gs 1 0) (wci_w m) && wci_exprb t (crop_arg gs 1 1) (PgConst (wci_width m)) &&
    wci_exprb t (wci_address_id sink) (wci_addr m) && tc_instructions_equalb (map tc_erase gs) (wci_guards_pattern gs)
  | None=>false end.

(** The dense projection supplies all existing epilogue, view and convolution
    checks. Both the checked body and the decoded original refer to the
    same syntax and parameters. *)
Record wci_recipe := {
  wcir_ep:tge_recipe; wcir_sink:wci_sink; wcir_map:wci_map
}.
(** The folded publisher has the ordinary scalar epilogue printer and a
    separate checked sink. Admit the declared Hopper tanh there. The plain
    phase and NHWC sinks keep their existing software-only operation set. *)
Definition wci_hopper_tanhb op := match op with
  | FloatingInstruction _ (FloatHardwareUnary (HardwareFP32HopperUnary HopperFP32Tanh)) [_] =>
    true
  | _=>false end.
Definition wci_store_operationb m op :=
  if wci_hopper_tanhb op then wci_fold m else match op with
  | FloatingInstruction _ (FloatHardwareUnary _) _ | FloatingInstruction _ (FloatHardwareBinary _) _ => false
  | _=>true end.
Definition wci_check_recipe_plan parse_tail map_of f :=
  match decode_normalized_function Index64 f with
  | Some decoded=>
    let body:=decoded_body (decoded_function_region decoded) in
    match wf_parse_with parse_tail body with
    | Some (syntax,sink)=>
      match map_of syntax sink,
        tge_source_recipe (decoded_function_parameters decoded) (wf_kernel syntax) with
      | Some m,Some (parsed,ids,s,(i,w,o,r),ep,views)=>
        if structured_region_equalb body (wf_kernel_with parsed (wci_column sink parsed)) &&
          wci_sink_checkb parsed sink m && wci_map_validb s m && forallb (wci_store_operationb m) ep then
          Some {|wcir_ep:={|tger_conv:={|tgr_mapped:=tgi_no_mapping;tgr_reference:=f;tgr_decoded:=decoded;
            tgr_syntax:=parsed;tgr_ids:=ids;tgr_shape:=s;tgr_input_position:=i;tgr_weight_position:=w;
            tgr_output_position:=o;tgr_rows_position:=r;tgr_bias_position:=0|};
            tger_epilogue:=ep;tger_views:=views|};wcir_sink:=sink;wcir_map:=m|}
        else None
      | _,_=>None end
    | None=>None end
  | None=>None end.
Definition wci_check_recipe_with fold :=
  wci_check_recipe_plan (wci_parse_tail_with fold) (wci_map_of_with fold).
Definition wci_check_nhwc_recipe := wci_check_recipe_plan (wci_parse_store_tail 10) wci_nhwc_map_of.
(** The phase store first; a source it refuses may still be a fold store. *)
Definition wci_check_recipe f :=
  match wci_check_recipe_with false f with
  | Some r=>Some r
  | None=>match wci_check_recipe_with true f with
    | Some r=>Some r
    | None=>wci_check_nhwc_recipe f end end.

Definition wci_serial_recipeb source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [f]=>match wci_check_recipe f with Some _=>true | None=>false end | _=>false end
  | _=>false end.

Lemma wci_axis_rotation dim extent off phase q :
  wci_axis_validb dim extent off phase = true -> 0<=q<dim ->
  let o:=((q+(dim-off)) mod dim)*2+phase in
  (if o <? extent then Some o else None) = wc_phase_axis extent off phase q.
Proof.
  unfold wci_axis_validb,wc_phase_axis. intros V Q. repeat rewrite andb_true_iff in V.
  repeat rewrite Z.leb_le in V. repeat rewrite Z.ltb_lt in V.
  destruct (Z.leb_spec off q) as [Live|Halo].
  - assert (M:(q+(dim-off)) mod dim=q-off) by (symmetry;apply Z.mod_unique with (q:=1);[left;lia|ring]).
    rewrite M; reflexivity.
  - rewrite Z.mod_small by lia. rewrite (proj2 (Z.ltb_ge ((q+(dim-off))*2+phase) extent) ltac:(lia)). reflexivity.
Qed.

(** The allocation covers one complete image for the final partial NHWC row group. *)
Definition wci_rows_out m rows :=
  match wci_nhwc m with
  | Some channels=>let c:=Z.max 1 channels in (rows+c-1)/c*c
  | None=>if wci_fold m then (rows+1)/2 else rows
  end.
Lemma wci_rows_out_mono m a b : 0<=a<=b -> 0<=wci_rows_out m a<=wci_rows_out m b.
Proof.
  intros R. unfold wci_rows_out. destruct (wci_nhwc m) as [channels|].
  - set (c:=Z.max 1 channels). assert (0<c) by (unfold c;lia).
    split;[apply Z.mul_nonneg_nonneg;[apply Z.div_pos|]|apply Z.mul_le_mono_nonneg_r;[lia|apply Z.div_le_mono]];lia.
  - destruct (wci_fold m);[|lia]. split;[apply Z.div_pos;lia|apply Z.div_le_mono;lia].
Qed.
Definition wci_room s m rows :=
  rows*Z.of_nat (tg_out_plane s)<=wci_capacity m /\ wci_rows_out m rows*wci_height m*wci_width m<=wci_capacity m.

Lemma wci_nhwc_valid s m channels :
  wci_map_validb s m=true -> wci_nhwc m=Some channels ->
  0<channels /\ channels=Z.of_nat (tg_out_channels s) /\
  wci_height m=1 /\ wci_width m=Z.of_nat (tg_out_plane s) /\ wci_fold m=false.
Proof.
  unfold wci_map_validb,wci_nhwc_validb. intros V Mode. rewrite Mode in V.
  repeat rewrite andb_true_iff in V.
  destruct V as [[[_ Plane] _] [_ Layout]]. destruct Layout as [[[[[C Oc] Ph] H] Pitch] Fold].
  apply Z.ltb_lt in C. apply Z.eqb_eq in Oc,Ph,H,Pitch,Plane. apply negb_true_iff in Fold.
  rewrite tc_fast_z_spec in Oc,Plane. rewrite Ph,Z.mul_1_l in Plane. intuition congruence.
Qed.

Lemma wci_fold_not_nhwc s m : wci_map_validb s m=true -> wci_fold m=true -> wci_nhwc m=None.
Proof.
  intros Valid Fold. destruct (wci_nhwc m) as [channels|] eqn:Mode;[|reflexivity].
  destruct (wci_nhwc_valid s m channels Valid Mode) as [_ [_ [_ [_ Impossible]]]]. congruence.
Qed.

Definition wci_nhwc_site width channels address :=
  let pixel:=address/channels in (pixel/width*channels+address mod channels,pixel mod width).

Theorem wci_nhwc_site_address width channels row position :
  0<channels -> 0<=position<width ->
  wci_nhwc_site width channels (wci_nhwc_address width channels row position)=(row,position).
Proof.
  intros Channels Position. unfold wci_nhwc_site,wci_nhwc_address.
  pose proof (Z.mod_pos_bound row channels Channels) as Channel.
  destruct (tgi_digit (row/channels*width+position) (row mod channels) channels Channel) as [Pixel C].
  destruct (tgi_digit (row/channels) position width Position) as [Image P].
  rewrite Pixel,C,Image,P. f_equal. pose proof (Z.div_mod row channels ltac:(lia));nia.
Qed.

Lemma wci_expr_nhwc_address s m rows row pos channels :
  wci_map_validb s m=true -> wci_room s m rows -> wci_nhwc m=Some channels ->
  0<=row<rows -> 0<=pos<Z.of_nat (tg_out_plane s) ->
  let i:=row*Z.of_nat (tg_out_plane s)+pos in
  (if (pg_eval i (wci_h m) <? wci_height m) && (pg_eval i (wci_w m) <? wci_width m)
   then Some (pg_eval i (wci_addr m)) else None) = wci_store m row pos.
Proof.
  intros V [_ Capacity] Mode Active Position i.
  destruct (wci_nhwc_valid s m channels V Mode) as [Channels [_ [Height [Width _]]]].
  unfold wci_rows_out in Capacity.
  rewrite Mode, Z.max_r in Capacity by lia.
  set (width:=Z.of_nat (tg_out_plane s)) in *.
  set (images:=(rows+channels-1)/channels) in Capacity.
  assert (R:rows<=images*channels).
  { unfold images; pose proof (Z.div_mod (rows+channels-1) channels ltac:(lia)).
    pose proof (Z.mod_pos_bound (rows+channels-1) channels Channels);lia. }
  assert (Image:0<=row/channels<images).
  { split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia. }
  pose proof (Z.mod_pos_bound row channels Channels) as Channel.
  pose proof (tgi_digit row pos width Position) as [Row Pos].
  assert (Address:0<=wci_nhwc_address width channels row pos<wci_capacity m).
  { unfold wci_nhwc_address. rewrite Height,Width in Capacity.
    assert (Pixel:0<=row/channels*width+pos<images*width) by nia.
    assert (Bound:(images*width)*channels=(images*channels)*1*width) by ring.
    nia. }
  unfold wci_addr,wci_store,wci_h,wci_w;rewrite Mode,Height,Width.
  cbn [pg_eval]. unfold i;rewrite Z.mod_1_r,Row,Pos.
  rewrite (proj2 (Z.ltb_lt pos width) ltac:(lia)).
  cbn. unfold wci_nhwc_address in Address. rewrite Z.mod_small by exact Address. reflexivity.
Qed.

(** The guarded scalar address of the phase store of layout [l] at channel row [row] and plane position [pos]. *)
Lemma wci_core_address ph height width cap l row pos :
  wci_axis_validb ph height (wc_phase_top l) (wc_phase_y l)=true ->
  wci_axis_validb (wc_phase_pitch l) width (wc_phase_left l) (wc_phase_x l)=true ->
  0<=row -> 0<=pos<ph*wc_phase_pitch l -> (row+1)*height*width<=cap ->
  let pw:=wc_phase_pitch l in
  let h:=((pos/pw+(ph-wc_phase_top l)) mod ph)*2+wc_phase_y l in
  let w:=((pos mod pw+(pw-wc_phase_left l)) mod pw)*2+wc_phase_x l in
  (if (h <? height) && (w <? width) then Some (((row*height+h)*width+w) mod cap) else None) =
  wc_phase_store height width l row pos.
Proof.
  intros HY WX R P Cap pw h w.
  assert (Dims:0<ph /\ 0<pw) by (unfold wci_axis_validb in HY,WX;repeat rewrite andb_true_iff in HY,WX;split;apply Z.ltb_lt;tauto).
  assert (H:0<=pos/pw<ph) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  pose proof (Z.mod_pos_bound pos pw ltac:(lia)) as W.
  unfold wc_phase_store. fold pw.
  pose proof (wci_axis_rotation _ _ _ _ _ HY H) as EH.
  pose proof (wci_axis_rotation _ _ _ _ _ WX W) as EW. cbv zeta in EH,EW. fold pw in EW.
  rewrite <-EH,<-EW. fold h w.
  destruct (h <? height) eqn:InsideH, (w <? width) eqn:InsideW;try reflexivity.
  apply Z.ltb_lt in InsideH,InsideW. cbn [andb]. f_equal. apply Z.mod_small.
  unfold wci_axis_validb in HY,WX;repeat rewrite andb_true_iff in HY,WX;repeat rewrite Z.leb_le in HY,WX.
  pose proof (Z.mod_pos_bound (pos/pw+(ph-wc_phase_top l)) ph ltac:(lia)).
  pose proof (Z.mod_pos_bound (pos mod pw+(pw-wc_phase_left l)) pw ltac:(lia)).
  assert (HH:0<=h) by (unfold h;lia). assert (WW:0<=w) by (unfold w;lia).
  assert (RR:0<=row*height+h) by (apply Z.add_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia).
  split;[apply Z.add_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia|].
  apply Z.lt_le_trans with ((row+1)*height*width);[|exact Cap].
  apply tgi_step_lt;[exact RR|apply tgi_step_lt;lia|lia].
Qed.

(** A W axis checked at parity 0 is valid at parity 1. *)
Lemma wci_axis_valid_parity dim extent off phase :
  wci_axis_validb dim extent off 0=true -> 0<=phase<2 -> wci_axis_validb dim extent off phase=true.
Proof.
  unfold wci_axis_validb. rewrite !andb_true_iff,!Z.ltb_lt,!Z.leb_le. intros V P.
  repeat split;try tauto;lia.
Qed.

Lemma wci_expr_address s m rows row pos :
  wci_map_validb s m=true -> wci_room s m rows -> 0<=row<rows -> 0<=pos<Z.of_nat (tg_out_plane s) ->
  let i:=row*Z.of_nat (tg_out_plane s)+pos in
  (if (pg_eval i (wci_h m) <? wci_height m) && (pg_eval i (wci_w m) <? wci_width m)
   then Some (pg_eval i (wci_addr m)) else None) =
  wci_store m row pos.
Proof.
  intros V [Dense Cap] R P i.
  destruct (wci_nhwc m) as [channels|] eqn:NHWC.
  { exact (wci_expr_nhwc_address s m rows row pos channels V (conj Dense Cap) NHWC R P). }
  unfold wci_map_validb in V. repeat rewrite andb_true_iff in V.
  destruct V as [[[[HY WX] Plane] Cap0] [_ _]]. apply Z.eqb_eq in Plane. rewrite tc_fast_z_spec in Plane.
  set (ph:=wci_plane_h m) in *. set (l:=wci_layout m) in *. set (pw:=wc_phase_pitch l) in *.
  assert (Dims:0<ph /\ 0<pw) by (unfold wci_axis_validb in HY,WX;repeat rewrite andb_true_iff in HY,WX;split;apply Z.ltb_lt;tauto).
  assert (Ext:0<wci_height m /\ 0<wci_width m)
    by (unfold wci_axis_validb in HY,WX;repeat rewrite andb_true_iff in HY,WX;split;apply Z.ltb_lt;tauto).
  assert (H:0<=pos/pw<ph) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  pose proof (Z.mod_pos_bound pos pw ltac:(lia)) as W.
  destruct (tgi_digit row pos (ph*pw) ltac:(lia)) as [D _].
  assert (DH:i/pw=row*ph+pos/pw).
  { symmetry;apply Z.div_unique with (r:=pos mod pw);[left;lia|].
    unfold i;rewrite Plane;pose proof (Z.div_mod pos pw ltac:(lia));nia. }
  assert (DW:i mod pw=pos mod pw).
  { symmetry;apply Z.mod_unique with (q:=row*ph+pos/pw);[left;lia|].
    unfold i;rewrite Plane;pose proof (Z.div_mod pos pw ltac:(lia));nia. }
  assert (Row:i/(ph*pw)=row) by (unfold i;rewrite Plane;exact D).
  pose proof (proj2 (tgi_digit row (pos/pw) ph H)) as MH.
  assert (PosPlane:0<=pos<ph*wc_phase_pitch l) by (fold pw;lia).
  unfold wci_store,wci_addr,wci_h,wci_w,wci_row,wci_coord. unfold wci_x in WX. unfold wci_rows_out in Cap.
  rewrite NHWC in Cap. rewrite NHWC.
  destruct (wci_fold m) eqn:Fold;cbn [pg_eval];fold l ph pw;rewrite ?Row,?DH,?DW,?MH.
  - (* the fold store: parity [row mod 2], NCHW row [row / 2] *)
    pose proof (Z.mod_pos_bound row 2 ltac:(lia)) as B.
    assert (R2:0<=row/2) by (apply Z.div_pos;lia).
    assert (R2':row/2+1<=(rows+1)/2).
    { replace (row/2+1) with ((row+1*2)/2) by (rewrite Z.div_add by lia;ring). apply Z.div_le_mono;lia. }
    unfold wc_fold_store.
    apply (wci_core_address ph (wci_height m) (wci_width m) (wci_capacity m) (wc_fold_layout l (row mod 2)) (row/2) pos
      HY (wci_axis_valid_parity _ _ _ _ WX B) R2 PosPlane).
    eapply Z.le_trans;[|exact Cap]. apply Z.mul_le_mono_nonneg_r;[lia|apply Z.mul_le_mono_nonneg_r;lia].
  - apply (wci_core_address ph (wci_height m) (wci_width m) (wci_capacity m) l row pos HY WX ltac:(lia) PosPlane).
    eapply Z.le_trans;[|exact Cap]. apply Z.mul_le_mono_nonneg_r;[lia|apply Z.mul_le_mono_nonneg_r;lia].
Qed.

Lemma wci_exprb_sound t id e : wci_exprb t id e=true -> t id=Some e.
Proof. unfold wci_exprb;destruct (t id) as [f|];[destruct (pg_expr_eq_dec f e)|];congruence. Qed.

Lemma wci_check_recipe_plan_sound parse_tail map_of f r : wci_check_recipe_plan parse_tail map_of f=Some r ->
  let ep:=wcir_ep r in let conv:=tger_conv ep in let d:=tgr_decoded conv in let t:=tgr_syntax conv in
  decode_normalized_function Index64 f=Some d /\
  tgr_reference conv=f /\
  decoded_body (decoded_function_region d)=wf_kernel_with t (wci_column (wcir_sink r) t) /\
  wci_sink_checkb t (wcir_sink r) (wcir_map r)=true /\ wci_map_validb (tgr_shape conv) (wcir_map r)=true /\
  exists dense,tge_source_recipe (decoded_function_parameters d) dense=
    Some (t,tgr_ids conv,tgr_shape conv,(tgr_input_position conv,tgr_weight_position conv,tgr_output_position conv,tgr_rows_position conv),
      tger_epilogue ep,tger_views ep).
Proof.
  unfold wci_check_recipe_plan. destruct (decode_normalized_function Index64 f) as [d|] eqn:Decode;[|discriminate].
  destruct (wf_parse_with _ _) as [[t sink]|];[|discriminate].
  destruct (map_of t sink) as [m|];[|discriminate].
  destruct (tge_source_recipe _ _) as [[[[[[t' ids] s] [[[i w] o] n]] ep] views]|] eqn:D;[|discriminate].
  destruct (_ && forallb _ _) eqn:G;[|discriminate]. intros [= <-].
  repeat rewrite andb_true_iff in G. destruct G as [[[Body Sink] Map] _].
  apply structured_region_equalb_spec in Body. repeat split;try assumption. eexists;exact D.
Qed.

Lemma wci_check_recipe_sound f r : wci_check_recipe f=Some r ->
  let ep:=wcir_ep r in let conv:=tger_conv ep in let d:=tgr_decoded conv in let t:=tgr_syntax conv in
  decode_normalized_function Index64 f=Some d /\
  tgr_reference conv=f /\
  decoded_body (decoded_function_region d)=wf_kernel_with t (wci_column (wcir_sink r) t) /\
  wci_sink_checkb t (wcir_sink r) (wcir_map r)=true /\ wci_map_validb (tgr_shape conv) (wcir_map r)=true /\
  exists dense,tge_source_recipe (decoded_function_parameters d) dense=
    Some (t,tgr_ids conv,tgr_shape conv,(tgr_input_position conv,tgr_weight_position conv,tgr_output_position conv,tgr_rows_position conv),
      tger_epilogue ep,tger_views ep).
Proof.
  unfold wci_check_recipe. destruct (wci_check_recipe_with false f) as [r'|] eqn:Plain.
  - intros [= <-]. exact (wci_check_recipe_plan_sound _ _ f r' Plain).
  - destruct (wci_check_recipe_with true f) as [r'|] eqn:Fold.
    + intros [= <-]. exact (wci_check_recipe_plan_sound _ _ f r' Fold).
    + exact (wci_check_recipe_plan_sound _ _ f r).
Qed.
