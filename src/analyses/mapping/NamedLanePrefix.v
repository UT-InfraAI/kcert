(** Lane ownership from all actual decoded SSA names and operands. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixBindings prefix.PurePrefixFreshness
 prefix.ConstantPrefixBindings prefix.PurePrefixCorrespondence base.BoundedEnvironment
 mapping.RectangularPrefixBindings mapping.RectangularLaneGroups mapping.RectangularLaunchGroups
 admission.LaunchAdmission admission.IndexQuotientAdmission admission.IndexRemainderAdmission
 admission.MappedCollectiveAdmission memory.RankOneAccess.
From Kcert.Analyses Require Import mapping.LaneGroupPrefix.
Import ListNotations.
Open Scope Z_scope.
Record lane_prefix_names := {
 named_lane_row_owner:nat;
 named_lane_row_stride:nat;
 named_lane_column_owner:nat;
 named_lane_column_stride:nat;
 named_lane_block:nat;
 named_lane_thread:nat;
 named_lane_tiles:nat;
 named_lane_rows:nat;
 named_lane_columns:nat;
 named_lane_groups:nat;
 named_lane_block_row:nat;
 named_lane_block_column:nat;
 named_lane_thread_row:nat;
 named_lane_thread_column:nat;
 named_lane_row_base:nat;
 named_lane_column_base:nat
}.
Definition named_lane_generated_prefix names groups tiles lane_rows lane_columns:=
 [generated_identity_instruction GpuBlockId(named_lane_block names);
  generated_identity_instruction GpuThreadId(named_lane_thread names);
  ScalarInstruction(named_lane_tiles names)(lane_prefix_constant tiles)[];
  ScalarInstruction(named_lane_rows names)(lane_prefix_constant lane_rows)[];
  ScalarInstruction(named_lane_columns names)(lane_prefix_constant lane_columns)[];
  ScalarInstruction(named_lane_groups names)(lane_prefix_constant groups)[];
  ScalarInstruction(named_lane_block_row names)(lane_prefix_binary DivU)[(named_lane_block names);(named_lane_tiles names)];
  ScalarInstruction(named_lane_block_column names)(lane_prefix_binary RemU)[(named_lane_block names);(named_lane_tiles names)];
  ScalarInstruction(named_lane_thread_row names)(lane_prefix_binary DivU)[(named_lane_thread names);(named_lane_columns names)];
  ScalarInstruction(named_lane_thread_column names)(lane_prefix_binary RemU)[(named_lane_thread names);(named_lane_columns names)];
  ScalarInstruction(named_lane_row_base names)(lane_prefix_binary Mul)[(named_lane_block_row names);(named_lane_rows names)];
  ScalarInstruction(named_lane_row_owner names)(lane_prefix_binary Add)[(named_lane_row_base names);(named_lane_thread_row names)];
  ScalarInstruction(named_lane_column_base names)(lane_prefix_binary Mul)[(named_lane_block_column names);(named_lane_columns names)];
  ScalarInstruction(named_lane_column_owner names)(lane_prefix_binary Add)[(named_lane_column_base names);(named_lane_thread_column names)];
  ScalarInstruction(named_lane_row_stride names)(lane_prefix_binary Mul)[(named_lane_groups names);(named_lane_rows names)];
  ScalarInstruction(named_lane_column_stride names)(lane_prefix_binary Mul)[(named_lane_tiles names);(named_lane_columns names)]].
Definition named_lane_generated_bindings names groups tiles lane_rows lane_columns context env:=
 env(named_lane_row_owner names)=Some(ScalarBinding(Bits Index(lane_group_row_owner tiles lane_rows lane_columns context)))/\
 env(named_lane_row_stride names)=Some(ScalarBinding(Bits Index(groups*lane_rows)))/\
 env(named_lane_column_owner names)=Some(ScalarBinding(Bits Index(lane_group_column_owner tiles lane_columns context)))/\
 env(named_lane_column_stride names)=Some(ScalarBinding(Bits Index(tiles*lane_columns))).
Local Ltac named_lane_member:=cbn[named_lane_generated_prefix In];auto 30.
Theorem named_lane_generated_prefix_values : forall names iw limits context groups tiles lane_rows lane_columns first final,
 iw=launch_index_width limits->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 groups*tiles<scalar_half iw Index->lane_rows*lane_columns<scalar_half iw Index->
 groups*lane_rows<scalar_half iw Index->tiles*lane_columns<scalar_half iw Index->
 eval_pure_prefix iw(PhysicalContext limits context)(named_lane_generated_prefix names groups tiles lane_rows lane_columns)first=Returned final->
 named_lane_generated_bindings names groups tiles lane_rows lane_columns context final.
Proof.
 intros names iw limits context groups tiles lane_rows lane_columns first final Width Checked Groups Tiles Rows Columns PhysicalGrid PhysicalBlock LogicalRows LogicalColumns Run.
 assert(Physical:check_execution_context iw(PhysicalContext limits context)=Returned tt)by(subst iw;eapply bound_context_execution;exact Checked).
 destruct(rectangular_launch_owner_ranges _ _ _ _ Checked)as[Block Thread].
 assert(BlockRow:0<=rectangular_row_owner context/tiles<groups)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 assert(ThreadRow:0<=rectangular_column_owner context/lane_columns<lane_rows)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 pose proof(Z.mod_pos_bound(rectangular_row_owner context)tiles Tiles)as BlockColumn.
 pose proof(Z.mod_pos_bound(rectangular_column_owner context)lane_columns Columns)as ThreadColumn.
 assert(WF:forall value,0<=value<scalar_half iw Index->value_well_formed iw(Bits Index value)).
 { intros;unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
 assert(Vblock:final(named_lane_block names)=Some(ScalarBinding(Bits Index(rectangular_row_owner context)))).
 { eapply(pure_prefix_identity_binding (named_lane_generated_prefix names groups tiles lane_rows lane_columns) iw limits context first final GpuBlockId _);[exact Physical|unfold named_lane_generated_prefix;left;reflexivity|exact Run]. }
 assert(Vthread:final(named_lane_thread names)=Some(ScalarBinding(Bits Index(rectangular_column_owner context)))).
 { eapply(pure_prefix_identity_binding (named_lane_generated_prefix names groups tiles lane_rows lane_columns) iw limits context first final GpuThreadId _);[exact Physical|unfold named_lane_generated_prefix;right;left;reflexivity|exact Run]. }
 assert(Vtiles:final(named_lane_tiles names)=Some(ScalarBinding(Bits Index tiles))).
 { replace(Bits Index tiles)with(make_bits iw Index tiles)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF tiles ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns);[|exact Run];cbn[named_lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vrows:final(named_lane_rows names)=Some(ScalarBinding(Bits Index lane_rows))).
 { replace(Bits Index lane_rows)with(make_bits iw Index lane_rows)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF lane_rows ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns);[|exact Run];cbn[named_lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vcolumns:final(named_lane_columns names)=Some(ScalarBinding(Bits Index lane_columns))).
 { replace(Bits Index lane_columns)with(make_bits iw Index lane_columns)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF lane_columns ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns);[|exact Run];cbn[named_lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vgroups:final(named_lane_groups names)=Some(ScalarBinding(Bits Index groups))).
 { replace(Bits Index groups)with(make_bits iw Index groups)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF groups ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns);[|exact Run];cbn[named_lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vbr:final(named_lane_block_row names)=Some(ScalarBinding(Bits Index(rectangular_row_owner context/tiles)))).
 { eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=DivU);[named_lane_member|exact Run|exact Vblock|exact Vtiles|apply WF;nia|].
   apply index_quotient_eval;try(apply WF;nia);assumption. }
 assert(Vbc:final(named_lane_block_column names)=Some(ScalarBinding(Bits Index(rectangular_row_owner context mod tiles)))).
 { eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=RemU);[named_lane_member|exact Run|exact Vblock|exact Vtiles|apply WF;nia|].
   apply index_remainder_eval;try(apply WF;nia);assumption. }
 assert(Vtr:final(named_lane_thread_row names)=Some(ScalarBinding(Bits Index(rectangular_column_owner context/lane_columns)))).
 { eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=DivU);[named_lane_member|exact Run|exact Vthread|exact Vcolumns|apply WF;nia|].
   apply index_quotient_eval;try(apply WF;nia);assumption. }
 assert(Vtc:final(named_lane_thread_column names)=Some(ScalarBinding(Bits Index(rectangular_column_owner context mod lane_columns)))).
 { eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=RemU);[named_lane_member|exact Run|exact Vthread|exact Vcolumns|apply WF;nia|].
   apply index_remainder_eval;try(apply WF;nia);assumption. }
 assert(Vrb:final(named_lane_row_base names)=Some(ScalarBinding(Bits Index(rectangular_row_owner context/tiles*lane_rows)))).
 { eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=Mul);[named_lane_member|exact Run|exact Vbr|exact Vrows|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia. }
 assert(Vcb:final(named_lane_column_base names)=Some(ScalarBinding(Bits Index(rectangular_row_owner context mod tiles*lane_columns)))).
 { eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=Mul);[named_lane_member|exact Run|exact Vbc|exact Vcolumns|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia. }
 unfold named_lane_generated_bindings,lane_group_row_owner,lane_group_column_owner;repeat split.
 - eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=Add);[named_lane_member|exact Run|exact Vrb|exact Vtr|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexSum);apply WF;nia.
 - eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=Mul);[named_lane_member|exact Run|exact Vgroups|exact Vrows|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia.
 - eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=Add);[named_lane_member|exact Run|exact Vcb|exact Vtc|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexSum);apply WF;nia.
 - eapply lane_prefix_binary_binding with(prefix:=named_lane_generated_prefix names groups tiles lane_rows lane_columns)(code:=Mul);[named_lane_member|exact Run|exact Vtiles|exact Vcolumns|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia.
Qed.
