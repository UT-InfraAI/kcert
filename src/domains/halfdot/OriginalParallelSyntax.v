(** Finite parsing and deterministic roles for the original-based parallel dot
    builder. The selected original source site supplies every source SSA role. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR FloatingOps FloatingCompute.
From Kcert.Analyses Require Import mapping.SerialRectangularForm mapping.SerialOutputFoldForm readonly.ReadonlyPrefixReadSetTransport correspondence.OriginalSourceControls halfdot.GuardedHalfDotSyntax.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.ParallelHalfDotRewrite.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission.
From Kcert.Framework Require Import SourceApi.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation pd_source := (pd_source (product_cap:=product_cap)).
Fixpoint describe_parallel_boolean_protocol source:option boolean_block_protocol_syntax:=match source with
 |RegionEnd _ _=>None
 |RegionDo instruction following=>match instruction,following with
 |ForInstruction lower upper stride induction[partial_argument;valid_argument][partial_initial;valid_initial]
 [partial_result;valid_result]_ body,
 RegionDo(ScalarInstruction flag_word _ _)
 (RegionDo(StoreInstruction partial_view _ _)
 (RegionDo(StoreInstruction flag_view _ _)
 (RegionDo(BarrierInstruction barrier _)post)))=>Some
 {|protocol_setup:=[];protocol_partial_view_id:=partial_view;protocol_flag_view_id:=flag_view;protocol_tid_id:=lower;
 protocol_upper_id:=upper;protocol_stride_id:=stride;protocol_induction_id:=induction;
 protocol_partial_argument:=partial_argument;protocol_validity_argument:=valid_argument;
 protocol_partial_initial:=partial_initial;protocol_validity_initial:=valid_initial;
 protocol_partial_result:=partial_result;protocol_validity_result:=valid_result;protocol_flag_word_result:=flag_word;
 protocol_local_body:=body;protocol_barrier:=barrier;protocol_post:=post|}
 |_,_=>match describe_parallel_boolean_protocol following with
 |Some syntax=>Some{|protocol_setup:=instruction::protocol_setup syntax;protocol_partial_view_id:=protocol_partial_view_id syntax;
 protocol_flag_view_id:=protocol_flag_view_id syntax;protocol_tid_id:=protocol_tid_id syntax;
 protocol_upper_id:=protocol_upper_id syntax;protocol_stride_id:=protocol_stride_id syntax;protocol_induction_id:=protocol_induction_id syntax;
 protocol_partial_argument:=protocol_partial_argument syntax;protocol_validity_argument:=protocol_validity_argument syntax;
 protocol_partial_initial:=protocol_partial_initial syntax;protocol_validity_initial:=protocol_validity_initial syntax;
 protocol_partial_result:=protocol_partial_result syntax;protocol_validity_result:=protocol_validity_result syntax;protocol_flag_word_result:=protocol_flag_word_result syntax;
 protocol_local_body:=protocol_local_body syntax;protocol_barrier:=protocol_barrier syntax;protocol_post:=protocol_post syntax|}
 |None=>None end end end.
Definition parallel_original_description{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site).
Definition parallel_original_root{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 rectangular_prefix(parallel_original_description site).
Definition parallel_original_row{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 rectangular_row_induction(parallel_original_description site).
Definition parallel_original_row_setup{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 rectangular_setup(rectangular_row(parallel_original_description site)).
Definition parallel_original_column{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 rectangular_column_induction(rectangular_row(parallel_original_description site)).
Definition parallel_original_following{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 fold_right RegionDo(RegionDo(StoreInstruction(nested_dot_output_view _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site))
 (RegionEnd YieldExit[]))(nested_dot_postfix _ _ _ _ site).
Definition parallel_guard_ids syntax:guarded_half_dot_ids:=let base:=protocol_partial_view_id syntax in
 {|guarded_dot_valid_carry:=(base+6)%nat;guarded_dot_negative_constant:=(base+7)%nat;guarded_dot_positive_constant:=(base+8)%nat;
 guarded_dot_lower_ok:=(base+9)%nat;guarded_dot_upper_ok:=(base+10)%nat;guarded_dot_pair_ok:=(base+11)%nat;guarded_dot_next_ok:=(base+12)%nat|}.
Definition parallel_post_roles{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)syntax lanes:canonical_post_roles:=
 let base:=protocol_partial_view_id syntax in let description:=parallel_original_description site in
 {|canonical_partial_id:=protocol_partial_view_id syntax;canonical_flag_id:=protocol_flag_view_id syntax;canonical_extent:=lanes;
 canonical_tid_id:=protocol_tid_id syntax;canonical_zero_id:=nested_dot_lower _ _ _ _ site;
 canonical_lane_equal_id:=(base+26)%nat;canonical_batch_valid_id:=(base+27)%nat;canonical_column_valid_id:=(base+28)%nat;
 canonical_middle_id:=(base+29)%nat;canonical_condition_id:=(base+30)%nat;
 canonical_batch_id:=parallel_original_row site;canonical_batch_upper_id:=rectangular_rows description;
 canonical_column_id:=parallel_original_column site;canonical_column_upper_id:=rectangular_columns(rectangular_row description);
 canonical_input_views:=readonly_prefix_views(half_dot_prefix(nested_dot_form _ _ _ _ site));canonical_output_view:=nested_dot_output_view _ _ _ _ site|}.
Definition parallel_output_ids{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)syntax:canonical_output_ids:=
 let base:=protocol_partial_view_id syntax in
 {|output_leader_ids:={|leader_partial_view_id:=protocol_partial_view_id syntax;leader_flag_view_id:=protocol_flag_view_id syntax;
 leader_index_id:=(base+16)%nat;leader_sum_carry_id:=(base+17)%nat;leader_valid_carry_id:=(base+18)%nat;
 leader_loaded_partial_id:=(base+19)%nat;leader_loaded_flag_id:=(base+20)%nat;leader_next_valid_id:=(base+22)%nat;leader_next_sum_id:=(base+21)%nat|};
 output_lower_id:=nested_dot_lower _ _ _ _ site;output_upper_id:=(base+33)%nat;output_stride_id:=nested_dot_step _ _ _ _ site;
 output_zero_id:=nested_dot_seed _ _ _ _ site;output_one_word_id:=(base+5)%nat;
 output_leader_result_id:=(base+23)%nat;output_leader_flag_id:=(base+24)%nat;output_condition_id:=(base+25)%nat;
 output_half_id:=nested_dot_truncated _ _ _ _ site;output_fast_half_id:=(base+31)%nat;output_fallback_half_id:=(base+32)%nat;output_original_sum_id:=nested_dot_result _ _ _ _ site|}.
Definition original_parallel_columns target session bound(initialized:compiled_halfdot_initialization target session bound):=
 original_index_upper(admitted_source_columns _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))-1.
Definition original_parallel_rows target session bound(initialized:compiled_halfdot_initialization target session bound):=
 original_index_upper(admitted_source_rows _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))-1.
Definition original_parallel_count target session bound(initialized:compiled_halfdot_initialization target session bound):=
 original_index_upper(admitted_source_count _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))-1.
Definition original_parallel_proposal target session bound(initialized:compiled_halfdot_initialization target session bound)lanes:=
 pd_source lanes(original_parallel_columns _ _ _ initialized)(original_parallel_rows _ _ _ initialized)
 (nested_original_half_dot_path(initialized_nested_site _ _ _ initialized))(session_original _ session).
Fixpoint parallel_writer_operands index instructions:option(nat*nat):=match instructions with
 |[]=>None|ScalarInstruction result _ [lhs;rhs]::following=>if Nat.eqb result index then Some(lhs,rhs)else parallel_writer_operands index following
 |_::following=>parallel_writer_operands index following end.
Definition original_parallel_writer{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):option(nat*(nat*nat)):=
 match nested_dot_output_indices _ _ _ _ site with
 |[index]=>option_map(fun operands=>(index,operands))(parallel_writer_operands index(nested_dot_postfix _ _ _ _ site))|_=>None end.

End CapacityProductCap.
