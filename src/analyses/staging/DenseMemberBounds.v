(** * Private member coverage and capacity come from immutable caller facts.
    Proposed maxima cover every admitted upper bound. Counts/strides also
    reserve representable starts and a complete active guard update. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import admission.AdmissionCertificate mapping.SerialRectangularForm
 staging.DenseOutputSource staging.RegisterProductRegion staging.DenseLaneSource.
Import ListNotations.
Open Scope Z_scope.
Definition private_axis_capacity_check iw facts upper count stride maximum:=
 match admission_lookup facts upper with
 |Some(AdmissionIndex lower high)=>Nat.ltb 0 count&&(0<=?lower)&&(0<=?maximum)&&(high-1<=?maximum)&&
  (0<?stride)&&(stride<?scalar_half iw Index)&&(maximum<=?Z.of_nat count*stride)&&
  (Z.of_nat count*stride<=?scalar_half iw Index)&&(2*maximum+1<?scalar_half iw Index)
 |_=>false end.
Theorem private_axis_capacity_from_actual_facts : forall iw cfg ctx base facts env upper count stride maximum,
 private_axis_capacity_check iw facts upper count stride maximum=true->
 admission_environment_models iw cfg ctx base facts env->
 exists actual,
 env upper=Some(ScalarBinding(Bits Index actual))/\0<=actual<=maximum/\
 (0<count)%nat/\0<stride<scalar_half iw Index/\maximum<=Z.of_nat count*stride/\
 Z.of_nat count*stride<=scalar_half iw Index/\2*maximum+1<scalar_half iw Index.
Proof.
 intros iw cfg ctx base facts env upper count stride maximum Checked Models.
 unfold private_axis_capacity_check in Checked.
 destruct(admission_lookup facts upper)as[[ty|lower high|width extent readable writable|format|format extent readable writable|width literal|width lower high]|]
  eqn:Upper;try discriminate.
 repeat rewrite Bool.andb_true_iff in Checked.
 repeat rewrite Nat.ltb_lt in Checked;repeat rewrite Z.leb_le in Checked;repeat rewrite Z.ltb_lt in Checked.
 specialize(Models upper);rewrite Upper in Models.
 destruct Models as[binding[Lookup[actual[Value[Valid Range]]]]];subst binding.
 exists actual;repeat split;try assumption;lia.
Qed.
Definition private_member_capacity_check iw facts description source_geometry geometry:=
 private_axis_capacity_check iw facts(rectangular_rows(dense_output_grid description))(product_member_rows geometry)
  (dense_lane_groups source_geometry*dense_lane_rows source_geometry)(product_maximum_rows geometry)&&
 private_axis_capacity_check iw facts(rectangular_columns(rectangular_row(dense_output_grid description)))(product_member_columns geometry)
  (dense_lane_tiles source_geometry*dense_lane_columns source_geometry)(product_maximum_columns geometry).
Record checked_private_member_capacity iw facts description source_geometry geometry := {
 private_member_capacity_checked:private_member_capacity_check iw facts description source_geometry geometry=true
}.
Definition certify_private_member_capacity iw facts description source_geometry geometry:
 option(checked_private_member_capacity iw facts description source_geometry geometry).
Proof.
 destruct(private_member_capacity_check iw facts description source_geometry geometry)eqn:Checked;
 [exact(Some{|private_member_capacity_checked:=Checked|})|exact None].
Defined.
