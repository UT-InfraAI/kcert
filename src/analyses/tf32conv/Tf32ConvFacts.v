(** Structural facts established by the TF32 convolution template check. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
Import ListNotations.
Open Scope nat_scope.

Record tg_source_facts syntax ids s : Prop := {
  tgf_dims:tgi_dims ids=1 \/ tgi_dims ids=2 \/ tgi_dims ids=3;
  tgf_body:map tc_erase (wf_body syntax)=tg_body_template syntax ids;
  tgf_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax (tg_row_base ids);
  tgf_column:wf_column_prefix syntax=[];
  tgf_tail:map tc_erase (wf_tail syntax)=tg_tail_template syntax ids;
  tgf_index:wf_index syntax=tid_outidx (tgi_base ids);
  tgf_bias:tgi_has_bias ids=tg_bias s;
  tgf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  tgf_yields:wf_yields syntax=[tid_next (tgi_base ids)];
  tgf_results:wf_results syntax=[nth 0 (wf_results syntax) 0];
  tgf_value:wf_value syntax=if tgi_has_bias ids then tgi_biased ids else nth 0 (wf_results syntax) 0;
  tgf_types:wf_types syntax=[FloatingType Binary32];
  tgf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  tgf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  tgf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  tgf_oc:tc_constant_is (wf_root syntax) (tid_oc (tgi_base ids)) Index (Z.of_nat (tg_out_channels s))=true;
  tgf_plane:tc_constant_is (wf_root syntax) (tid_len (tgi_base ids)) Index (Z.of_nat (tg_plane s))=true;
  tgf_bstride:tc_constant_is (wf_root syntax) (tid_bstride (tgi_base ids)) Index (Z.of_nat (tg_in_channels s*tg_plane s))=true;
  tgf_lout:tc_constant_is (wf_root syntax) (tid_lout (tgi_base ids)) Index (Z.of_nat (tg_out_plane s))=true;
  tgf_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tg_out_plane s))=true;
  tgf_count:wf_count syntax=tid_terms (tgi_base ids);
  tgf_terms:tc_constant_is (wf_root syntax) (tid_terms (tgi_base ids)) Index (Z.of_nat (tg_terms s))=true;
  tgf_taps:tc_constant_is (wf_root syntax) (tid_kw (tgi_base ids)) Index (Z.of_nat (tg_taps s))=true;
  tgf_window:tg_window_constantsb syntax ids s=true;
  tgf_mag:tc_constant_is (wf_root syntax) (tid_mag (tgi_base ids)) (Integer W32) 2147483647=true;
  tgf_inf:tc_constant_is (wf_root syntax) (tid_inf (tgi_base ids)) (Integer W32) 2139095040=true;
  tgf_half:tc_constant_is (wf_root syntax) (tid_half (tgi_base ids)) (Integer W32) 4096=true;
  tgf_keep:tc_constant_is (wf_root syntax) (tid_keep (tgi_base ids)) (Integer W32) 4294959104=true;
  tgf_nan:tc_constant_is (wf_root syntax) (tid_nan (tgi_base ids)) (Integer W32) 2143289344=true;
  tgf_distinct:tc_distinctb (tc_root_ids (tgi_base ids)++tg_window_constants syntax ids++tc_row_results (tgi_base ids)++
    (if Nat.eqb (tgi_dims ids) 1 then filter (fun id=>negb (Nat.eqb id (tid_col (tgi_base ids)))) (tc_body_results (tgi_base ids))
     else tc_body_results (tgi_base ids))++
    tg_window_results syntax ids++
    [tid_outidx (tgi_base ids);tid_input (tgi_base ids);tid_weight (tgi_base ids);wf_view syntax;wf_row syntax;
     wf_column syntax;wf_induction syntax;nth 0 (wf_arguments syntax) 0;nth 0 (wf_results syntax) 0;wf_rows syntax;wf_zero syntax;
     wf_one syntax])=true;
  tgf_shape:tg_shape_validb s=true;
  tgf_root:tc_root_constantsb (wf_root syntax)=true;
  tgf_flipped:tgi_flipped ids=tg_weight_flipped s;
  tgf_layout:tgi_flipped ids=true ->
    tc_constant_is (wf_root syntax) (tgi_wstride ids) Index (Z.of_nat (tg_out_channels s*tg_taps s))=true /\
    tc_constant_is (wf_root syntax) (tgi_last_tap ids) Index (Z.of_nat (tg_taps s-1))=true}.

Theorem tg_source_checkb_sound : forall syntax ids s,tg_source_checkb syntax ids s=true -> tg_source_facts syntax ids s.
Proof.
  intros syntax ids s Checked;unfold tg_source_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[Dims Body] Row] Column] Tail] Index] Bias] Arguments] Yields] Results]
    Value] Types] Initial] Zero] One] Oc] Plane] Bstride] Lout] Columns] Count] Terms] Taps] Window] Mag] Inf] Half] Keep] Nan]
    Distinct] Shape] RootConstants] Layout].
  unfold tg_layout_checkb in Layout;rewrite !tc_fast_z_spec in Layout;apply Bool.andb_true_iff in Layout as [Flipped Layout].
  apply Bool.eqb_prop in Flipped.
  repeat rewrite Bool.orb_true_iff in Dims;rewrite !Nat.eqb_eq in Dims.
  apply tc_instructions_equalb_spec in Body,Row,Column,Tail.
  unfold tc_nat_listb in Arguments,Yields,Results.
  destruct (list_eq_dec Nat.eq_dec (wf_arguments syntax) _) as [A|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_yields syntax) _) as [Y|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_results syntax) _) as [Rs|];[|discriminate].
  apply Nat.eqb_eq in Index,Count,Value;apply Bool.eqb_prop in Bias.
  constructor;try assumption.
  - tauto.
  - destruct (wf_types syntax) as [|ty [|]];try discriminate;destruct ty;try discriminate;
    match goal with f:floating_format |- _=>destruct f end;try discriminate;reflexivity.
  - destruct (wf_initial syntax) as [|init [|]];try discriminate;exists init;split;[reflexivity|exact Initial].
  - intros F;rewrite F in Layout;apply Bool.andb_true_iff in Layout;exact Layout.
Qed.

(** The window constants of each dimension count. *)
Lemma tg_window_flat1 : forall syntax ids s,tgi_dims ids=1 -> tg_window_constantsb syntax ids s=true ->
  tg_depth s=1 /\ tg_height s=1 /\ tg_kernel_d s=1 /\ tg_kernel_h s=1 /\
  tg_stride_d s=1 /\ tg_dilation_d s=1 /\ tg_pad_d s=0 /\ tg_stride_h s=1 /\ tg_dilation_h s=1 /\ tg_pad_h s=0 /\
  tg_axis_checkb (wf_root syntax) (tgi_axis_w ids) (tg_width s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s)=true /\
  tid_col (tgi_base ids)=tg_axis_coord (tgi_axis_w ids).
Proof.
  intros syntax ids s One Window;unfold tg_window_constantsb in Window;rewrite One in Window.
  repeat rewrite Bool.andb_true_iff in Window.
  destruct Window as [[[[[[[[D1 H1] Kd1] Kh1] Nd] Nh] Aw] Col] _].
  unfold tg_axis_checkb in Nd,Nh;cbn [tax_strided tax_dilated tax_padded tg_no_axis] in Nd,Nh.
  repeat rewrite Bool.andb_true_iff in Nd,Nh;rewrite !Nat.eqb_eq in Nd,Nh.
  apply Nat.eqb_eq in D1,H1,Kd1,Kh1,Col;tauto.
Qed.
Lemma tg_window_flat2 : forall syntax ids s,tgi_dims ids=2 -> tg_window_constantsb syntax ids s=true ->
  tc_constant_is (wf_root syntax) (tgi_kernel_w ids) Index (Z.of_nat (tg_kernel_w s))=true /\
  tc_constant_is (wf_root syntax) (tgi_out_w ids) Index (Z.of_nat (tg_out_w s))=true /\
  tc_constant_is (wf_root syntax) (tgi_stride_h ids) Index (Z.of_nat (tg_width s))=true /\
  tg_depth s=1 /\ tg_kernel_d s=1 /\ tg_stride_d s=1 /\ tg_dilation_d s=1 /\ tg_pad_d s=0 /\
  tg_axis_checkb (wf_root syntax) (tgi_axis_h ids) (tg_height s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s)=true /\
  tg_axis_checkb (wf_root syntax) (tgi_axis_w ids) (tg_width s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s)=true.
Proof.
  intros syntax ids s Two Window;unfold tg_window_constantsb in Window;rewrite Two in Window;rewrite !tc_fast_z_spec in Window.
  repeat rewrite Bool.andb_true_iff in Window.
  destruct Window as [[[[[[[Kw Ow] Sh] D1] K1] Nd] Ah] Aw].
  unfold tg_axis_checkb in Nd;cbn [tax_strided tax_dilated tax_padded tg_no_axis] in Nd.
  repeat rewrite Bool.andb_true_iff in Nd;rewrite !Nat.eqb_eq in Nd;apply Nat.eqb_eq in D1,K1;tauto.
Qed.
Lemma tg_window_flat3 : forall syntax ids s,tgi_dims ids=3 -> tg_window_constantsb syntax ids s=true ->
  tc_constant_is (wf_root syntax) (tgi_kernel_w ids) Index (Z.of_nat (tg_kernel_w s))=true /\
  tc_constant_is (wf_root syntax) (tgi_kernel_h ids) Index (Z.of_nat (tg_kernel_h s))=true /\
  tc_constant_is (wf_root syntax) (tgi_out_w ids) Index (Z.of_nat (tg_out_w s))=true /\
  tc_constant_is (wf_root syntax) (tgi_out_h ids) Index (Z.of_nat (tg_out_h s))=true /\
  tc_constant_is (wf_root syntax) (tgi_stride_h ids) Index (Z.of_nat (tg_width s))=true /\
  tc_constant_is (wf_root syntax) (tgi_stride_d ids) Index (Z.of_nat (tg_height s*tg_width s))=true /\
  tg_axis_checkb (wf_root syntax) (tgi_axis_d ids) (tg_depth s) (tg_stride_d s) (tg_dilation_d s) (tg_pad_d s)=true /\
  tg_axis_checkb (wf_root syntax) (tgi_axis_h ids) (tg_height s) (tg_stride_h s) (tg_dilation_h s) (tg_pad_h s)=true /\
  tg_axis_checkb (wf_root syntax) (tgi_axis_w ids) (tg_width s) (tg_stride_w s) (tg_dilation_w s) (tg_pad_w s)=true.
Proof.
  intros syntax ids s Three Window;unfold tg_window_constantsb in Window;rewrite Three in Window;rewrite !tc_fast_z_spec in Window.
  repeat rewrite Bool.andb_true_iff in Window;tauto.
Qed.

(** The constants of one checked axis. *)
Record tg_axis_constant_facts root a extent stride dilation pad : Prop := {
  tgc_stride:if tax_strided a then tc_constant_is root (tax_step a) Index (Z.of_nat stride)=true else stride=1;
  tgc_dilation:if tax_dilated a then tc_constant_is root (tax_dil a) Index (Z.of_nat dilation)=true else dilation=1;
  tgc_pad:if tax_padded a then
    tc_constant_is root (tax_pad a) Index (Z.of_nat pad)=true /\
    tc_constant_is root (tax_limit a) Index (Z.of_nat (extent+pad-1))=true /\
    tc_constant_is root (tax_extent a) Index (Z.of_nat extent)=true /\
    tc_constant_is root (tax_shift a) Index (Z.of_nat (extent-pad))=true
   else pad=0}.
Lemma tg_axis_checkb_facts : forall root a extent stride dilation pad,
  tg_axis_checkb root a extent stride dilation pad=true -> tg_axis_constant_facts root a extent stride dilation pad.
Proof.
  intros root a extent stride dilation pad Checked;unfold tg_axis_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[S D] P].
  constructor.
  - destruct (tax_strided a);[exact S|apply Nat.eqb_eq,S].
  - destruct (tax_dilated a);[exact D|apply Nat.eqb_eq,D].
  - destruct (tax_padded a);[repeat rewrite Bool.andb_true_iff in P;tauto|apply Nat.eqb_eq,P].
Qed.
