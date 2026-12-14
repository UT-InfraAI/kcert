(** Source-bound controls for the direct independent-carry transformation.
    The serial session supplies the actual decoded kernel and caller facts.
    Every proposed shape and root literal is checked against that source. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.admission Require Import SourceAdmission.
From Kcert.Analyses.mapping Require Import SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.prefix Require Import ConstantPrefixBindings.
From Kcert.Analyses.correspondence Require Import OriginalSourceControls.
From Kcert.Analyses.admission Require Import AdmissionCertificate.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Framework Require Import SourceApi SourceFamily SourceAdmission SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section CurrentSerialSource.
Variable target:baseline_target.
Variable session:source_session target.
Definition carry_current_kernel:=serial_plan_kernel _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session)).
Definition carry_current_region:=decoded_body(decoded_function_region carry_current_kernel).
Definition carry_current_initial_facts:=source_initial_facts _ _ _ _ _
 (plan_execution _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session))).
Definition carry_rectangular_root bound(form:checked_serial_output_fold_form bound carry_current_region):=
 rectangular_prefix(serial_output_fold_data _ _ form).
Definition carry_rectangular_row bound(form:checked_serial_output_fold_form bound carry_current_region):=
 rectangular_row_induction(serial_output_fold_data _ _ form).
Definition carry_rectangular_rows bound(form:checked_serial_output_fold_form bound carry_current_region):=
 rectangular_rows(serial_output_fold_data _ _ form).
Definition carry_rectangular_row_setup bound(form:checked_serial_output_fold_form bound carry_current_region):=
 rectangular_setup(rectangular_row(serial_output_fold_data _ _ form)).
Definition carry_rectangular_column bound(form:checked_serial_output_fold_form bound carry_current_region):=
 rectangular_column_induction(rectangular_row(serial_output_fold_data _ _ form)).
Definition carry_rectangular_columns bound(form:checked_serial_output_fold_form bound carry_current_region):=
 rectangular_columns(rectangular_row(serial_output_fold_data _ _ form)).
Definition carry_rectangular_column_body bound(form:checked_serial_output_fold_form bound carry_current_region):=
 rectangular_body(rectangular_row(serial_output_fold_data _ _ form)).
Definition carry_decoded_program source{lanes}(decoded:checked_decoded_carry_column source lanes(FloatingType Binary32)):=
 proposed_carry_column(decoded_carry_column_proposal _ _ _ decoded).
Definition carry_decoded_groups source{lanes}(decoded:checked_decoded_carry_column source lanes(FloatingType Binary32))full:=
 Z.of_nat lanes*full+Z.of_nat(List.length(proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded))).
Definition infer_carry_root_literal root id:=option_map snd
 (find(fun binding=>Nat.eqb(fst binding)id)(index_prefix_constants root)).

(** The carry count [carry_site_lanes] is the distributed block width. *)
Definition carry_lane_widths:list nat:=[32;64;128;256;512;1024]%nat.
Record checked_independent_carry_source bound rows columns:={
 carry_site_lanes:nat;
 carry_site_lanes_range:(32<=carry_site_lanes<=1024)%nat;
 carry_site_rectangular:checked_serial_output_fold_form bound carry_current_region;
 carry_site_column:checked_decoded_carry_column(carry_rectangular_column_body _ carry_site_rectangular)carry_site_lanes(FloatingType Binary32);
 carry_site_full_tiles:Z;
 carry_site_zero:original_index_originb(source_contract_index target)carry_current_initial_facts
   (carry_rectangular_root _ carry_site_rectangular)(carry_column_lower(carry_decoded_program _ carry_site_column))(OriginalLiteralIndex 0)=true;
 carry_site_step:original_index_originb(source_contract_index target)carry_current_initial_facts
   (carry_rectangular_root _ carry_site_rectangular)(carry_column_stride(carry_decoded_program _ carry_site_column))(OriginalLiteralIndex 1)=true;
 carry_site_full:original_index_originb(source_contract_index target)carry_current_initial_facts
   (carry_rectangular_root _ carry_site_rectangular)(carry_column_upper(carry_decoded_program _ carry_site_column))
   (OriginalLiteralIndex carry_site_full_tiles)=true;
 carry_site_rows:original_index_originb(source_contract_index target)carry_current_initial_facts
   (carry_rectangular_root _ carry_site_rectangular)(carry_rectangular_rows _ carry_site_rectangular)
   (OriginalAdmittedIndex 0(rows+1))=true;
 carry_site_columns:original_index_originb(source_contract_index target)carry_current_initial_facts
   (carry_rectangular_root _ carry_site_rectangular)(carry_rectangular_columns _ carry_site_rectangular)
   (OriginalLiteralIndex columns)=true;
 carry_site_rows_positive:0<rows;
 carry_site_columns_positive:0<columns;
 carry_site_groups_representable:0<32*carry_decoded_groups _ carry_site_column carry_site_full_tiles<scalar_half(source_contract_index target)Index;
 carry_site_parent_chain:checked_parallel_parent_chain(source_contract_index target)carry_current_initial_facts
   (carry_rectangular_root _ carry_site_rectangular)(carry_rectangular_row _ carry_site_rectangular)
   (carry_rectangular_row_setup _ carry_site_rectangular)(carry_rectangular_column _ carry_site_rectangular)
   (carry_column_prefix(carry_decoded_program _ carry_site_column))rows columns
}.
Definition certify_independent_carry_source_lanes bound rows columns(lanes:nat):option(checked_independent_carry_source bound rows columns).
Proof.
 destruct((32<=?lanes)%nat&&(lanes<=?1024)%nat)eqn:Lanes;[|exact None].
 apply Bool.andb_true_iff in Lanes as[LanesLow LanesHigh];apply Nat.leb_le in LanesLow,LanesHigh.
 destruct(certify_serial_output_fold_form bound carry_current_region)as[form|];[|exact None].
 destruct(certify_decoded_carry_column(carry_rectangular_column_body _ form)lanes(FloatingType Binary32))as[column|];[|exact None].
 destruct(infer_carry_root_literal(carry_rectangular_root _ form)(carry_column_upper(carry_decoded_program _ column)))as[full|];[|exact None].
 destruct(original_index_originb(source_contract_index target)carry_current_initial_facts(carry_rectangular_root _ form)
   (carry_column_lower(carry_decoded_program _ column))(OriginalLiteralIndex 0))eqn:Zero;[|exact None].
 destruct(original_index_originb(source_contract_index target)carry_current_initial_facts(carry_rectangular_root _ form)
   (carry_column_stride(carry_decoded_program _ column))(OriginalLiteralIndex 1))eqn:Step;[|exact None].
 destruct(original_index_originb(source_contract_index target)carry_current_initial_facts(carry_rectangular_root _ form)
   (carry_column_upper(carry_decoded_program _ column))(OriginalLiteralIndex full))eqn:Full;[|exact None].
 destruct(original_index_originb(source_contract_index target)carry_current_initial_facts(carry_rectangular_root _ form)
   (carry_rectangular_rows _ form)(OriginalAdmittedIndex 0(rows+1)))eqn:Rows;[|exact None].
 destruct(original_index_originb(source_contract_index target)carry_current_initial_facts(carry_rectangular_root _ form)
   (carry_rectangular_columns _ form)(OriginalLiteralIndex columns))eqn:Columns;[|exact None].
 destruct(0<?rows)eqn:RowsPositive;[|exact None];apply Z.ltb_lt in RowsPositive.
 destruct(0<?columns)eqn:ColumnsPositive;[|exact None];apply Z.ltb_lt in ColumnsPositive.
 destruct((0<?32*carry_decoded_groups _ column full)&&
   (32*carry_decoded_groups _ column full<?scalar_half(source_contract_index target)Index))eqn:Groups;[|exact None].
 apply Bool.andb_true_iff in Groups as[GroupsPositive GroupsBound];apply Z.ltb_lt in GroupsPositive,GroupsBound.
 destruct(certify_parallel_parent_chain default_admission_rules(source_contract_index target)carry_current_initial_facts
   (carry_rectangular_root _ form)(carry_rectangular_row _ form)(carry_rectangular_row_setup _ form)
   (carry_rectangular_column _ form)(carry_column_prefix(carry_decoded_program _ column))rows columns)as[parent|];[|exact None].
 exact(Some{|carry_site_lanes:=lanes;carry_site_lanes_range:=conj LanesLow LanesHigh;carry_site_rectangular:=form;carry_site_column:=column;carry_site_full_tiles:=full;
   carry_site_zero:=Zero;carry_site_step:=Step;carry_site_full:=Full;carry_site_rows:=Rows;carry_site_columns:=Columns;
   carry_site_rows_positive:=RowsPositive;carry_site_columns_positive:=ColumnsPositive;
   carry_site_groups_representable:=conj GroupsPositive GroupsBound;carry_site_parent_chain:=parent|}).
Defined.
Fixpoint certify_independent_carry_source_first bound rows columns widths:option(checked_independent_carry_source bound rows columns):=
 match widths with
 |[]=>None
 |lanes::following=>match certify_independent_carry_source_lanes bound rows columns lanes with
   |Some site=>Some site|None=>certify_independent_carry_source_first bound rows columns following end end.
Definition certify_independent_carry_source bound rows columns:=
 certify_independent_carry_source_first bound rows columns carry_lane_widths.
End CurrentSerialSource.

End OutputProfile.
