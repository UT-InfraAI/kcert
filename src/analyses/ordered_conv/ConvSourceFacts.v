(** Structural facts established by the strict 2D/3D convolution template check (#434). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate.
Import ListNotations.
Open Scope nat_scope.

Record cs_source_facts syntax ids s : Prop := {
  csf_dims:csi_dims ids=2 \/ csi_dims ids=3;
  csf_body:map tc_erase (wf_body syntax)=cs_body_template syntax ids;
  csf_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax (csi_base ids);
  csf_column:wf_column_prefix syntax=[];
  csf_tail:map tc_erase (wf_tail syntax)=
    [ScalarInstruction (tid_outidx (csi_base ids)) (tc_index_op Add) [tid_obase (csi_base ids);wf_column syntax]];
  csf_index:wf_index syntax=tid_outidx (csi_base ids);
  csf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  csf_yields:wf_yields syntax=[tid_next (csi_base ids)];
  csf_results:wf_results syntax=[wf_value syntax];
  csf_types:wf_types syntax=[FloatingType Binary32];
  csf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  csf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  csf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  csf_oc:tc_constant_is (wf_root syntax) (tid_oc (csi_base ids)) Index (Z.of_nat (oc_out_channels s))=true;
  csf_plane:tc_constant_is (wf_root syntax) (tid_len (csi_base ids)) Index (Z.of_nat (oc_plane s))=true;
  csf_bstride:tc_constant_is (wf_root syntax) (tid_bstride (csi_base ids)) Index (Z.of_nat (oc_in_channels s*oc_plane s))=true;
  csf_lout:tc_constant_is (wf_root syntax) (tid_lout (csi_base ids)) Index (Z.of_nat (oc_out_plane s))=true;
  csf_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (oc_out_plane s))=true;
  csf_count:wf_count syntax=tid_terms (csi_base ids);
  csf_terms:tc_constant_is (wf_root syntax) (tid_terms (csi_base ids)) Index (Z.of_nat (oc_terms s))=true;
  csf_taps:tc_constant_is (wf_root syntax) (tid_kw (csi_base ids)) Index (Z.of_nat (oc_taps s))=true;
  csf_kw:tc_constant_is (wf_root syntax) (csi_kernel_w ids) Index (Z.of_nat (oc_kernel_w s))=true;
  csf_ow:tc_constant_is (wf_root syntax) (csi_out_w ids) Index (Z.of_nat (oc_out_w s))=true;
  csf_sh:tc_constant_is (wf_root syntax) (csi_stride_h ids) Index (Z.of_nat (oc_width s))=true;
  csf_flat:csi_dims ids=2 -> oc_depth s=1 /\ oc_kernel_d s=1;
  csf_kh:csi_dims ids=3 -> tc_constant_is (wf_root syntax) (csi_kernel_h ids) Index (Z.of_nat (oc_kernel_h s))=true;
  csf_oh:csi_dims ids=3 -> tc_constant_is (wf_root syntax) (csi_out_h ids) Index (Z.of_nat (oc_out_h s))=true;
  csf_sd:csi_dims ids=3 -> tc_constant_is (wf_root syntax) (csi_stride_d ids) Index (Z.of_nat (oc_height s*oc_width s))=true;
  csf_distinct:tc_distinctb (cs_checked_ids syntax ids)=true;
  csf_shape:oc_shape_validb s=true;
  csf_root:tc_root_constantsb (wf_root syntax)=true}.

Theorem cs_source_checkb_sound : forall syntax ids s,cs_source_checkb syntax ids s=true -> cs_source_facts syntax ids s.
Proof.
  intros syntax ids s Checked;unfold cs_source_checkb,cs_window_constantsb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[[[[Dims Body] Row] Column] Tail] Index] Arguments] Yields] Results] Types]
    Initial] Zero] One] Oc] Plane] Bstride] Lout] Columns] Count] Terms] Taps] Window] Distinct] Shape] RootConstants].
  repeat rewrite Bool.andb_true_iff in Window;destruct Window as [[[Kw Ow] Sh] Rest].
  apply Bool.orb_true_iff in Dims;rewrite !Nat.eqb_eq in Dims.
  apply tc_instructions_equalb_spec in Body,Row,Column,Tail.
  unfold tc_nat_listb in Arguments,Yields,Results.
  destruct (list_eq_dec Nat.eq_dec _ _) as [A|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_yields syntax) _) as [Y|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_results syntax) _) as [Rs|];[|discriminate].
  apply Nat.eqb_eq in Index,Count.
  constructor;try assumption.
  - destruct (wf_types syntax) as [|ty [|]];try discriminate;destruct ty;try discriminate;
    match goal with f:floating_format |- _=>destruct f end;try discriminate;reflexivity.
  - destruct (wf_initial syntax) as [|init [|]];try discriminate;exists init;split;[reflexivity|exact Initial].
  - intros Two;rewrite Two in Rest;cbn in Rest;apply Bool.andb_true_iff in Rest as [D K];apply Nat.eqb_eq in D,K;split;assumption.
  - intros Three;rewrite Three in Rest;cbn in Rest;repeat rewrite Bool.andb_true_iff in Rest;tauto.
  - intros Three;rewrite Three in Rest;cbn in Rest;repeat rewrite Bool.andb_true_iff in Rest;tauto.
  - intros Three;rewrite Three in Rest;cbn in Rest;repeat rewrite Bool.andb_true_iff in Rest;tauto.
Qed.
