(** Structural facts established by the strict grouped phase-convolution template check (#453). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseTemplate.
Import ListNotations.
Open Scope nat_scope.

Record xq_source_facts syntax ids s : Prop := {
  xqf_dims:tqi_dims (xqi_tq ids)=1 \/ tqi_dims (xqi_tq ids)=2 \/ tqi_dims (xqi_tq ids)=3;
  xqf_body:map tc_erase (wf_body syntax)=xq_body_template syntax ids;
  xqf_row:map tc_erase (wf_row_prefix syntax)=xq_row_template syntax ids;
  xqf_column:wf_column_prefix syntax=[];
  xqf_tail:map tc_erase (wf_tail syntax)=tq_tail_template syntax (xqi_tq ids);
  xqf_index:wf_index syntax=tid_outidx (xqi_base ids);
  xqf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  xqf_yields:wf_yields syntax=[tid_next (xqi_base ids)];
  xqf_results:wf_results syntax=[nth 0 (wf_results syntax) 0];
  xqf_value:wf_value syntax=nth 0 (wf_results syntax) 0;
  xqf_types:wf_types syntax=[FloatingType Binary32];
  xqf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  xqf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  xqf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  xqf_oc:tc_constant_is (wf_root syntax) (tid_oc (xqi_base ids)) Index (Z.of_nat (xq_oc s))=true;
  xqf_group_channels:tc_constant_is (wf_root syntax) (xqi_group_channels ids) Index (Z.of_nat (xq_ocg s))=true;
  xqf_plane:tc_constant_is (wf_root syntax) (tid_len (xqi_base ids)) Index (Z.of_nat (tq_plane (xq_group s)))=true;
  xqf_bstride:tc_constant_is (wf_root syntax) (tid_bstride (xqi_base ids)) Index (Z.of_nat (xq_ic s*tq_plane (xq_group s)))=true;
  xqf_group_stride:tc_constant_is (wf_root syntax) (xqi_group_stride ids) Index (Z.of_nat (xq_icg s*tq_plane (xq_group s)))=true;
  xqf_group_weights:tc_constant_is (wf_root syntax) (xqi_group_weights ids) Index
    (Z.of_nat (xq_icg s*xq_ocg s*tq_taps (xq_group s)))=true;
  xqf_lout:tc_constant_is (wf_root syntax) (tid_lout (xqi_base ids)) Index (Z.of_nat (tq_out_plane (xq_group s)))=true;
  xqf_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tq_out_plane (xq_group s)))=true;
  xqf_count:wf_count syntax=tid_terms (xqi_base ids);
  xqf_terms:tc_constant_is (wf_root syntax) (tid_terms (xqi_base ids)) Index (Z.of_nat (tq_terms (xq_group s)))=true;
  xqf_taps:tc_constant_is (wf_root syntax) (tid_kw (xqi_base ids)) Index (Z.of_nat (tq_taps (xq_group s)))=true;
  xqf_window:tq_window_constantsb syntax (xqi_tq ids) (xq_group s)=true;
  xqf_wstride:tc_constant_is (wf_root syntax) (tqi_wstride (xqi_tq ids)) Index (Z.of_nat (xq_ocg s*tq_taps (xq_group s)))=true;
  xqf_last_tap:tc_constant_is (wf_root syntax) (tqi_last_tap (xqi_tq ids)) Index (Z.of_nat (tq_taps (xq_group s)-1))=true;
  xqf_distinct:tc_distinctb (xq_checked_ids syntax ids)=true;
  xqf_shape:xq_shape_validb s=true;
  xqf_root:tc_root_constantsb (wf_root syntax)=true}.

Theorem xq_source_checkb_sound : forall syntax ids s,xq_source_checkb syntax ids s=true -> xq_source_facts syntax ids s.
Proof.
  intros syntax ids s Checked;unfold xq_source_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[Dims Body] Row] Column] Tail] Index] Arguments] Yields] Results]
    Value] Types] Initial] Zero] One] Oc] Gch] Plane] Bstride] Gstride] Gweights] Lout] Columns] Count] Terms] Taps] Window]
    Wstride] LastTap] Distinct] Shape] RootConstants].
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
