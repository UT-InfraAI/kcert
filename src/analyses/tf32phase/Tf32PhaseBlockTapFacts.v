(** Structural facts established by the block-tap template check ([tb_source_checkb]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseBlockTapContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseBlockTapTemplate.
Import ListNotations.
Open Scope nat_scope.

Record tb_source_facts syntax ids s : Prop := {
  tbf_dims:tqi_dims (tbi_tq ids)=1 \/ tqi_dims (tbi_tq ids)=2 \/ tqi_dims (tbi_tq ids)=3;
  tbf_body:map tc_erase (wf_body syntax)=tb_body_template syntax ids;
  tbf_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax (tq_row_base (tbi_tq ids));
  tbf_column:wf_column_prefix syntax=[];
  tbf_tail:map tc_erase (wf_tail syntax)=tq_tail_template syntax (tbi_tq ids);
  tbf_index:wf_index syntax=tid_outidx (tbi_base ids);
  tbf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  tbf_yields:wf_yields syntax=[tid_next (tbi_base ids)];
  tbf_results:wf_results syntax=[nth 0 (wf_results syntax) 0];
  tbf_value:wf_value syntax=nth 0 (wf_results syntax) 0;
  tbf_types:wf_types syntax=[FloatingType Binary32];
  tbf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  tbf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  tbf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  tbf_oc:tc_constant_is (wf_root syntax) (tid_oc (tbi_base ids)) Index (Z.of_nat (tq_out_channels s))=true;
  tbf_plane:tc_constant_is (wf_root syntax) (tid_len (tbi_base ids)) Index (Z.of_nat (tq_plane s))=true;
  tbf_bstride:tc_constant_is (wf_root syntax) (tid_bstride (tbi_base ids)) Index (Z.of_nat (tq_in_channels s*tq_plane s))=true;
  tbf_lout:tc_constant_is (wf_root syntax) (tid_lout (tbi_base ids)) Index (Z.of_nat (tq_out_plane s))=true;
  tbf_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tq_out_plane s))=true;
  tbf_count:wf_count syntax=tid_terms (tbi_base ids);
  tbf_terms:tc_constant_is (wf_root syntax) (tid_terms (tbi_base ids)) Index (Z.of_nat (tq_terms s))=true;
  tbf_taps:tc_constant_is (wf_root syntax) (tid_kw (tbi_base ids)) Index (Z.of_nat (tq_taps s))=true;
  tbf_window:tq_window_constantsb syntax (tbi_tq ids) s=true;
  tbf_last_tap:tc_constant_is (wf_root syntax) (tqi_last_tap (tbi_tq ids)) Index (Z.of_nat (tq_taps s-1))=true;
  tbf_eight:tc_constant_is (wf_root syntax) (tbi_eight ids) Index 8=true;
  tbf_four:tc_constant_is (wf_root syntax) (tbi_four ids) Index 4=true;
  tbf_two:tc_constant_is (wf_root syntax) (tbi_two ids) Index 2=true;
  tbf_lanes:tc_constant_is (wf_root syntax) (tbi_lanes ids) Index 32=true;
  tbf_blocks:tc_constant_is (wf_root syntax) (tbi_blocks ids) Index (Z.of_nat (tb_kc s))=true;
  tbf_octets:tc_constant_is (wf_root syntax) (tbi_octets ids) Index (Z.of_nat (tb_nt s))=true;
  tbf_mag:tc_constant_is (wf_root syntax) (tid_mag (tbi_base ids)) (Integer W32) 2147483647=true;
  tbf_inf:tc_constant_is (wf_root syntax) (tid_inf (tbi_base ids)) (Integer W32) 2139095040=true;
  tbf_half:tc_constant_is (wf_root syntax) (tid_half (tbi_base ids)) (Integer W32) 4096=true;
  tbf_keep:tc_constant_is (wf_root syntax) (tid_keep (tbi_base ids)) (Integer W32) 4294959104=true;
  tbf_nan:tc_constant_is (wf_root syntax) (tid_nan (tbi_base ids)) (Integer W32) 2143289344=true;
  tbf_distinct:tc_distinctb (tb_checked_ids syntax ids)=true;
  tbf_shape:tb_shape_validb s=true;
  tbf_root:tc_root_constantsb (wf_root syntax)=true}.

Theorem tb_source_checkb_sound : forall syntax ids s,tb_source_checkb syntax ids s=true -> tb_source_facts syntax ids s.
Proof.
  intros syntax ids s Checked;unfold tb_source_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[Dims Body] Row] Column] Tail] Index] Arguments] Yields] Results] Value] Types] Initial] Zero] One] Oc] Plane] Bstride] Lout] Columns] Count] Terms] Taps] Window] LastTap] Eight] Four] Two] Lanes] Blocks] Octets] Mag] Inf] Half] Keep] Nan] Distinct] Shape] RootConstants].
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

(** The block-tap shape facts: the phase shape, steps 2, dilations 1, doubled extents and the
    channel and width divisibilities. *)
Record tbt_shape_facts s : Prop := {
  tbts_phase:tq_shape_validb s=true;
  tbts_step_d:tq_step_d s=2;tbts_step_h:tq_step_h s=2;tbts_step_w:tq_step_w s=2;
  tbts_dil_d:tq_dilation_d s=1;tbts_dil_h:tq_dilation_h s=1;tbts_dil_w:tq_dilation_w s=1;
  tbts_out_d:tq_out_d s=2*tq_depth s;tbts_out_h:tq_out_h s=2*tq_height s;tbts_out_w:tq_out_w s=2*tq_width s;
  tbts_ic8:tq_in_channels s mod 8=0;tbts_oc64:tq_out_channels s mod 64=0;tbts_w16:tq_width s mod 16=0}.
Lemma tbt_shape_validb_facts : forall s,tb_shape_validb s=true -> tbt_shape_facts s.
Proof.
  intros s V;unfold tb_shape_validb in V;repeat rewrite Bool.andb_true_iff in V;rewrite !Nat.eqb_eq in V.
  constructor;tauto.
Qed.
