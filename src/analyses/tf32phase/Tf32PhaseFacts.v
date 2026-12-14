(** Structural facts established by the TF32 phase-convolution template check (#442). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
Import ListNotations.
Open Scope nat_scope.

Record tq_source_facts syntax ids s : Prop := {
  tqf_dims:tqi_dims ids=1 \/ tqi_dims ids=2 \/ tqi_dims ids=3;
  tqf_body:map tc_erase (wf_body syntax)=tq_body_template syntax ids;
  tqf_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax (tq_row_base ids);
  tqf_column:wf_column_prefix syntax=[];
  tqf_tail:map tc_erase (wf_tail syntax)=tq_tail_template syntax ids;
  tqf_index:wf_index syntax=tid_outidx (tqi_base ids);
  tqf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  tqf_yields:wf_yields syntax=[tid_next (tqi_base ids)];
  tqf_results:wf_results syntax=[nth 0 (wf_results syntax) 0];
  tqf_value:wf_value syntax=nth 0 (wf_results syntax) 0;
  tqf_types:wf_types syntax=[FloatingType Binary32];
  tqf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  tqf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  tqf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  tqf_oc:tc_constant_is (wf_root syntax) (tid_oc (tqi_base ids)) Index (Z.of_nat (tq_out_channels s))=true;
  tqf_plane:tc_constant_is (wf_root syntax) (tid_len (tqi_base ids)) Index (Z.of_nat (tq_plane s))=true;
  tqf_bstride:tc_constant_is (wf_root syntax) (tid_bstride (tqi_base ids)) Index (Z.of_nat (tq_in_channels s*tq_plane s))=true;
  tqf_lout:tc_constant_is (wf_root syntax) (tid_lout (tqi_base ids)) Index (Z.of_nat (tq_out_plane s))=true;
  tqf_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tq_out_plane s))=true;
  tqf_count:wf_count syntax=tid_terms (tqi_base ids);
  tqf_terms:tc_constant_is (wf_root syntax) (tid_terms (tqi_base ids)) Index (Z.of_nat (tq_terms s))=true;
  tqf_taps:tc_constant_is (wf_root syntax) (tid_kw (tqi_base ids)) Index (Z.of_nat (tq_taps s))=true;
  tqf_window:tq_window_constantsb syntax ids s=true;
  tqf_wstride:tc_constant_is (wf_root syntax) (tqi_wstride ids) Index (Z.of_nat (tq_out_channels s*tq_taps s))=true;
  tqf_last_tap:tc_constant_is (wf_root syntax) (tqi_last_tap ids) Index (Z.of_nat (tq_taps s-1))=true;
  tqf_mag:tc_constant_is (wf_root syntax) (tid_mag (tqi_base ids)) (Integer W32) 2147483647=true;
  tqf_inf:tc_constant_is (wf_root syntax) (tid_inf (tqi_base ids)) (Integer W32) 2139095040=true;
  tqf_half:tc_constant_is (wf_root syntax) (tid_half (tqi_base ids)) (Integer W32) 4096=true;
  tqf_keep:tc_constant_is (wf_root syntax) (tid_keep (tqi_base ids)) (Integer W32) 4294959104=true;
  tqf_nan:tc_constant_is (wf_root syntax) (tid_nan (tqi_base ids)) (Integer W32) 2143289344=true;
  tqf_distinct:tc_distinctb (tc_root_ids (tqi_base ids)++tq_window_constants syntax ids++tc_row_results (tqi_base ids)++
    (if Nat.eqb (tqi_dims ids) 1 then filter (fun id=>negb (Nat.eqb id (tid_col (tqi_base ids)))) (tc_body_results (tqi_base ids))
     else tc_body_results (tqi_base ids))++
    tq_window_results syntax ids++
    [tid_outidx (tqi_base ids);tid_input (tqi_base ids);tid_weight (tqi_base ids);wf_view syntax;wf_row syntax;
     wf_column syntax;wf_induction syntax;nth 0 (wf_arguments syntax) 0;nth 0 (wf_results syntax) 0;wf_rows syntax;wf_zero syntax;
     wf_one syntax])=true;
  tqf_shape:tq_shape_validb s=true;
  tqf_root:tc_root_constantsb (wf_root syntax)=true}.

Theorem tq_source_checkb_sound : forall syntax ids s,tq_source_checkb syntax ids s=true -> tq_source_facts syntax ids s.
Proof.
  intros syntax ids s Checked;unfold tq_source_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[Dims Body] Row] Column] Tail] Index] Arguments] Yields] Results]
    Value] Types] Initial] Zero] One] Oc] Plane] Bstride] Lout] Columns] Count] Terms] Taps] Window] Wstride] LastTap] Mag] Inf]
    Half] Keep] Nan] Distinct] Shape] RootConstants].
  repeat rewrite Bool.orb_true_iff in Dims;rewrite !Nat.eqb_eq in Dims.
  apply tc_instructions_equalb_spec in Body,Row,Column,Tail.
  unfold tc_nat_listb in Arguments,Yields,Results.
  destruct (list_eq_dec Nat.eq_dec (wf_arguments syntax) _) as [A|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_yields syntax) _) as [Y|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_results syntax) _) as [Rs|];[|discriminate].
  apply Nat.eqb_eq in Index,Count,Value.
  constructor;try assumption.
  - tauto.
  - destruct (wf_types syntax) as [|ty [|]];try discriminate;destruct ty;try discriminate;
    match goal with f:floating_format |- _=>destruct f end;try discriminate;reflexivity.
  - destruct (wf_initial syntax) as [|init [|]];try discriminate;exists init;split;[reflexivity|exact Initial].
Qed.

(** The constants of one checked phased axis. *)
Record tq_axis_constant_facts root a extent step dilation pad : Prop := {
  tqc_dilation:if tqa_dilated a then tc_constant_is root (tqa_dil a) Index (Z.of_nat dilation)=true else dilation=1;
  tqc_pad:tc_constant_is root (tqa_pad a) Index (Z.of_nat pad)=true;
  tqc_limit:tc_constant_is root (tqa_limit a) Index (Z.of_nat (pad+step*(extent-1)))=true;
  tqc_extent:tc_constant_is root (tqa_extent a) Index (Z.of_nat (step*extent))=true;
  tqc_step:tc_constant_is root (tqa_step a) Index (Z.of_nat step)=true;
  tqc_shift:exists shift,tg_root_index root (tqa_shift a)=Some shift /\ (0<=shift<Z.of_nat (step*extent))%Z /\
    ((Z.of_nat pad+shift) mod Z.of_nat (step*extent)=0)%Z}.
Lemma tq_axis_checkb_facts : forall root a extent step dilation pad,
  tq_axis_checkb root a extent step dilation pad=true -> tq_axis_constant_facts root a extent step dilation pad.
Proof.
  intros root a extent step dilation pad Checked;unfold tq_axis_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[[[[D P] L] E] S] Sh].
  constructor;try assumption.
  - destruct (tqa_dilated a);[exact D|apply Nat.eqb_eq,D].
  - destruct (tg_root_index root (tqa_shift a)) as [shift|];[|discriminate].
    repeat rewrite Bool.andb_true_iff in Sh;destruct Sh as [[S0 S1] M].
    apply Z.leb_le in S0;apply Z.ltb_lt in S1;apply Z.eqb_eq in M.
    exists shift;split;[reflexivity|split;[lia|exact M]].
Qed.
Lemma tq_unit_axisb_spec : forall extent kernel step dilation pad out,
  tq_unit_axisb extent kernel step dilation pad out=true ->
  extent=1 /\ kernel=1 /\ step=1 /\ dilation=1 /\ pad=0 /\ out=1.
Proof.
  intros extent kernel step dilation pad out U;unfold tq_unit_axisb in U;repeat rewrite Bool.andb_true_iff in U.
  rewrite !Nat.eqb_eq in U;tauto.
Qed.

(** The window constants of each dimension count. *)
Lemma tq_window_flat1 : forall syntax ids s,tqi_dims ids=1 -> tq_window_constantsb syntax ids s=true ->
  List.length (tqi_ands ids)=1 /\
  tq_depth s=1 /\ tq_kernel_d s=1 /\ tq_step_d s=1 /\ tq_dilation_d s=1 /\ tq_pad_d s=0 /\ tq_out_d s=1 /\
  tq_height s=1 /\ tq_kernel_h s=1 /\ tq_step_h s=1 /\ tq_dilation_h s=1 /\ tq_pad_h s=0 /\ tq_out_h s=1 /\
  tq_axis_checkb (wf_root syntax) (tqi_axis_w ids) (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s)=true /\
  tid_col (tqi_base ids)=tqa_column (tqi_axis_w ids).
Proof.
  intros syntax ids s One Window;unfold tq_window_constantsb in Window;rewrite One in Window.
  repeat rewrite Bool.andb_true_iff in Window.
  destruct Window as [Ands [[[Ud Uh] Aw] Col]].
  apply Nat.eqb_eq in Ands,Col;apply tq_unit_axisb_spec in Ud,Uh;cbn in Ands;tauto.
Qed.
Lemma tq_window_flat2 : forall syntax ids s,tqi_dims ids=2 -> tq_window_constantsb syntax ids s=true ->
  List.length (tqi_ands ids)=3 /\
  tc_constant_is (wf_root syntax) (tqi_kernel_w ids) Index (Z.of_nat (tq_kernel_w s))=true /\
  tc_constant_is (wf_root syntax) (tqi_out_w ids) Index (Z.of_nat (tq_out_w s))=true /\
  tc_constant_is (wf_root syntax) (tqi_stride_h ids) Index (Z.of_nat (tq_width s))=true /\
  tq_depth s=1 /\ tq_kernel_d s=1 /\ tq_step_d s=1 /\ tq_dilation_d s=1 /\ tq_pad_d s=0 /\ tq_out_d s=1 /\
  tq_axis_checkb (wf_root syntax) (tqi_axis_h ids) (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s)=true /\
  tq_axis_checkb (wf_root syntax) (tqi_axis_w ids) (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s)=true.
Proof.
  intros syntax ids s Two Window;unfold tq_window_constantsb in Window;rewrite Two in Window;rewrite !tc_fast_z_spec in Window.
  repeat rewrite Bool.andb_true_iff in Window.
  destruct Window as [Ands [[[[[Kw Ow] Sh] Ud] Ah] Aw]].
  apply Nat.eqb_eq in Ands;apply tq_unit_axisb_spec in Ud;cbn in Ands;tauto.
Qed.
Lemma tq_window_flat3 : forall syntax ids s,tqi_dims ids=3 -> tq_window_constantsb syntax ids s=true ->
  List.length (tqi_ands ids)=5 /\
  tc_constant_is (wf_root syntax) (tqi_kernel_w ids) Index (Z.of_nat (tq_kernel_w s))=true /\
  tc_constant_is (wf_root syntax) (tqi_kernel_h ids) Index (Z.of_nat (tq_kernel_h s))=true /\
  tc_constant_is (wf_root syntax) (tqi_out_w ids) Index (Z.of_nat (tq_out_w s))=true /\
  tc_constant_is (wf_root syntax) (tqi_out_h ids) Index (Z.of_nat (tq_out_h s))=true /\
  tc_constant_is (wf_root syntax) (tqi_stride_h ids) Index (Z.of_nat (tq_width s))=true /\
  tc_constant_is (wf_root syntax) (tqi_stride_d ids) Index (Z.of_nat (tq_height s*tq_width s))=true /\
  tq_axis_checkb (wf_root syntax) (tqi_axis_d ids) (tq_depth s) (tq_step_d s) (tq_dilation_d s) (tq_pad_d s)=true /\
  tq_axis_checkb (wf_root syntax) (tqi_axis_h ids) (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s)=true /\
  tq_axis_checkb (wf_root syntax) (tqi_axis_w ids) (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s)=true.
Proof.
  intros syntax ids s Three Window;unfold tq_window_constantsb in Window;rewrite Three in Window;rewrite !tc_fast_z_spec in Window.
  repeat rewrite Bool.andb_true_iff in Window.
  destruct Window as [Ands Rest];apply Nat.eqb_eq in Ands;cbn in Ands;tauto.
Qed.
