(** Derive launch, output, scratch, and prefix roles from the actual admitted
    source and decoded candidate. The phase constructor rechecks these data
    against the complete candidate; this is not an execution refinement. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Analyses.execution Require Import StructuredFootprints.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.correspondence Require Import CanonicalPostSyntax.
From Kcert.Analyses.execution Require Import ParallelCoordinateExecution.
From Kcert.Analyses.mapping Require Import SerialRectangularForm.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Framework Require Import SourceApi.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite CarryOutputSource CarryOutputDecode IndependentCarryReduction.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase OriginalParallelSyntax.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents.
From Kcert.Forms.distribute_carries Require Import IndependentCarryCaptures.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Fixpoint independent_output_parameter parameters output extent position:option nat:=match parameters with
 |[]=>None
 |(id,ty)::following=>if Nat.eqb id output then
   if runtime_type_eqb ty(FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent))then Some position else None
   else independent_output_parameter following output extent(S position)end.
Definition independent_candidate_shape(lanes:nat)rows columns:launch_shape:={|
 launch_grid:={|dim_x:=columns;dim_y:=rows;dim_z:=1|};launch_block:={|dim_x:=Z.of_nat lanes;dim_y:=1;dim_z:=1|}|}.
Definition independent_candidate_worker_roles(lanes:nat)base:independent_worker_roles:={|
 independent_worker_induction:=(base+11)%nat;independent_worker_tile:=(base+12)%nat;
 independent_worker_address:=(base+15)%nat;independent_worker_carry:=(base+13)%nat;
 independent_worker_bookkeeping:=(base+14)%nat;independent_worker_group:=(base+7)%nat;
 independent_worker_shift:=(base+9)%nat;independent_worker_width:=(base+5)%nat;
 independent_worker_elements:=if Nat.eqb lanes 32 then(base+5)%nat else(base+33)%nat;
 independent_worker_lane_count:=lanes;
 independent_worker_group_formula:={|capture_scale:=1;capture_divisor:=4;capture_offset:=0|};
 independent_worker_shift_formula:={|capture_scale:=4;capture_divisor:=4;capture_offset:=0|}|}.
Definition independent_inferred_worker_roles iw lanes base instructions:=
 independent_profile_worker_roles(independent_candidate_worker_roles lanes base)
   (independent_infer_capture_formula iw(base+2)%nat(base+7)%nat Index instructions)
   (independent_infer_capture_formula iw(base+2)%nat(base+9)%nat(Integer W32)instructions).
Definition independent_candidate_input_scope source:=filter(fun instruction=>match instruction with
 |LoadInstruction _ _ _=>true|_=>false end)(structured_instructions source).

Section Coordinates.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Let lanes:=carry_site_lanes _ _ _ _ _ site.
Let rectangular:=carry_site_rectangular _ _ _ _ _ site.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Definition independent_candidate_root:=carry_rectangular_root _ _ _ rectangular.
Definition independent_candidate_row:=carry_rectangular_row _ _ _ rectangular.
Definition independent_candidate_row_setup:=carry_rectangular_row_setup _ _ _ rectangular.
Definition independent_candidate_column:=carry_rectangular_column _ _ _ rectangular.
Definition independent_candidate_prefix:=carry_column_prefix column.
Definition independent_candidate_parent:=canonical_parallel_parent_prefix independent_candidate_root independent_candidate_row
 independent_candidate_row_setup independent_candidate_column independent_candidate_prefix.
Definition independent_candidate_inputs:=independent_candidate_input_scope(carry_current_region target session).
Definition independent_candidate_input_views:=nodup Nat.eq_dec(readonly_prefix_views independent_candidate_inputs).
Definition independent_candidate_final_ids:=
 proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded)++
 skipn(List.length(proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded)))(carry_column_results column).
Definition independent_candidate_post_roles syntax reduction:canonical_post_roles:=
 let base:=protocol_partial_view_id syntax in{|
 canonical_partial_id:=base;canonical_flag_id:=protocol_flag_view_id syntax;canonical_extent:=Z.of_nat lanes;
 canonical_tid_id:=protocol_tid_id syntax;canonical_zero_id:=carry_column_lower column;
 canonical_lane_equal_id:=(base+19)%nat;canonical_batch_valid_id:=(base+20)%nat;
 canonical_column_valid_id:=(base+21)%nat;canonical_middle_id:=(base+22)%nat;canonical_condition_id:=(base+23)%nat;
 canonical_batch_id:=independent_candidate_row;canonical_batch_upper_id:=carry_rectangular_rows _ _ _ rectangular;
 canonical_column_id:=independent_candidate_column;canonical_column_upper_id:=carry_rectangular_columns _ _ _ rectangular;
 canonical_input_views:=independent_candidate_input_views;canonical_output_view:=independent_reduction_view reduction|}.
Definition propose_independent_candidate_coordinates syntax reduction:option readonly_output_coordinates:=
 match independent_reduction_indices reduction with
 |[output_index]=>match parallel_writer_operands output_index(independent_reduction_prefix reduction),
   independent_output_parameter(decoded_function_parameters(carry_current_kernel target session))
     (independent_reduction_view reduction)(rows*columns)0 with
   |Some(left_id,right_id),Some position=>Some{|
     readonly_output_shape:=independent_candidate_shape lanes rows columns;readonly_output_extent:=Z.of_nat lanes;
     readonly_output_input_scope:=independent_candidate_inputs;
     readonly_output_root:=independent_candidate_root;readonly_output_row:=independent_candidate_row;
     readonly_output_row_setup:=independent_candidate_row_setup;readonly_output_column:=independent_candidate_column;
     readonly_output_prefix:=independent_candidate_prefix;
     readonly_output_extra:=skipn(List.length independent_candidate_parent)(protocol_setup syntax);
     readonly_output_roles:=independent_candidate_post_roles syntax reduction;
     readonly_output_index:=output_index;readonly_output_left:=left_id;readonly_output_right:=right_id;
     readonly_output_pitch:=columns;readonly_output_position:=position;readonly_output_storage_extent:=rows*columns|}
   |_,_=>None end
 |_=>None end.
End Coordinates.

End OutputProfile.
