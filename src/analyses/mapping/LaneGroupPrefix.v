(** * Source-executed two-dimensional lane index prefix.
    Every owner is obtained from actual GPU identities and checked scalar
    operations. Successful SSA evaluation retains all original bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixBindings prefix.PurePrefixFreshness
 prefix.ConstantPrefixBindings prefix.PurePrefixCorrespondence base.BoundedEnvironment
 mapping.RectangularPrefixBindings mapping.RectangularLaneGroups mapping.RectangularLaunchGroups
 admission.LaunchAdmission admission.IndexQuotientAdmission admission.IndexRemainderAdmission
 admission.MappedCollectiveAdmission memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Definition lane_prefix_constant value : scalar_operation:=
 {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition lane_prefix_binary code : scalar_operation:=
 {|scalar_instruction:=Binary code;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition lane_generated_prefix base groups tiles lane_rows lane_columns:=
 [generated_identity_instruction GpuBlockId(base+4)%nat;
  generated_identity_instruction GpuThreadId(base+5)%nat;
  ScalarInstruction(base+6)%nat(lane_prefix_constant tiles)[];
  ScalarInstruction(base+7)%nat(lane_prefix_constant lane_rows)[];
  ScalarInstruction(base+8)%nat(lane_prefix_constant lane_columns)[];
  ScalarInstruction(base+9)%nat(lane_prefix_constant groups)[];
  ScalarInstruction(base+10)%nat(lane_prefix_binary DivU)[(base+4)%nat;(base+6)%nat];
  ScalarInstruction(base+11)%nat(lane_prefix_binary RemU)[(base+4)%nat;(base+6)%nat];
  ScalarInstruction(base+12)%nat(lane_prefix_binary DivU)[(base+5)%nat;(base+8)%nat];
  ScalarInstruction(base+13)%nat(lane_prefix_binary RemU)[(base+5)%nat;(base+8)%nat];
  ScalarInstruction(base+14)%nat(lane_prefix_binary Mul)[(base+10)%nat;(base+7)%nat];
  ScalarInstruction base(lane_prefix_binary Add)[(base+14)%nat;(base+12)%nat];
  ScalarInstruction(base+15)%nat(lane_prefix_binary Mul)[(base+11)%nat;(base+8)%nat];
  ScalarInstruction(base+2)%nat(lane_prefix_binary Add)[(base+15)%nat;(base+13)%nat];
  ScalarInstruction(base+1)%nat(lane_prefix_binary Mul)[(base+9)%nat;(base+7)%nat];
  ScalarInstruction(base+3)%nat(lane_prefix_binary Mul)[(base+6)%nat;(base+8)%nat]].
Lemma lane_generated_prefix_pure : forall base groups tiles lane_rows lane_columns,
 forallb pure_prefix_instruction(lane_generated_prefix base groups tiles lane_rows lane_columns)=true.
Proof. intros;reflexivity. Qed.
Lemma lane_generated_prefix_fresh : forall base groups tiles lane_rows lane_columns,
 forallb(fresh_pure_instructionb base)(lane_generated_prefix base groups tiles lane_rows lane_columns)=true.
Proof.
 intros;unfold lane_generated_prefix,generated_identity_instruction,fresh_pure_instructionb,pure_instruction_result;
 cbn[forallb];repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.
Theorem lane_generated_prefix_preserves_source : forall base groups tiles lane_rows lane_columns iw context first final,
 eval_pure_prefix iw context(lane_generated_prefix base groups tiles lane_rows lane_columns)first=Returned final->
 environments_agree_below base first final.
Proof. intros;eapply pure_prefix_preserves_below;[apply lane_generated_prefix_fresh|exact H]. Qed.
Lemma lane_prefix_binary_binding : forall prefix iw context first final result code left right x y value,
 In(ScalarInstruction result(lane_prefix_binary code)[left;right])prefix->
 eval_pure_prefix iw context prefix first=Returned final->
 final left=Some(ScalarBinding(Bits Index x))->final right=Some(ScalarBinding(Bits Index y))->
 value_well_formed iw(Bits Index value)->
 eval_scalar iw(lane_prefix_binary code)[Bits Index x;Bits Index y]=Returned(make_bits iw Index value)->
 final result=Some(ScalarBinding(Bits Index value)).
Proof.
 intros prefix iw context first final result code left right x y value Member Run Left Right WF Eval.
 replace(make_bits iw Index value)with(Bits Index value)in Eval by(unfold make_bits;rewrite(normalize_bits_small _ _ _ WF);reflexivity).
 eapply pure_prefix_scalar_binding;[exact Member|exact Run| |exact Eval].
 cbn[lookup_scalars];rewrite Left,Right;reflexivity.
Qed.
Definition lane_generated_bindings base groups tiles lane_rows lane_columns context env:=
 env base=Some(ScalarBinding(Bits Index(lane_group_row_owner tiles lane_rows lane_columns context)))/\
 env(base+1)%nat=Some(ScalarBinding(Bits Index(groups*lane_rows)))/\
 env(base+2)%nat=Some(ScalarBinding(Bits Index(lane_group_column_owner tiles lane_columns context)))/\
 env(base+3)%nat=Some(ScalarBinding(Bits Index(tiles*lane_columns))).
Local Ltac lane_member:=cbn[lane_generated_prefix In];auto 30.
Theorem lane_generated_prefix_values : forall base iw limits context groups tiles lane_rows lane_columns first final,
 iw=launch_index_width limits->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 groups*tiles<scalar_half iw Index->lane_rows*lane_columns<scalar_half iw Index->
 groups*lane_rows<scalar_half iw Index->tiles*lane_columns<scalar_half iw Index->
 eval_pure_prefix iw(PhysicalContext limits context)(lane_generated_prefix base groups tiles lane_rows lane_columns)first=Returned final->
 lane_generated_bindings base groups tiles lane_rows lane_columns context final.
Proof.
 intros base iw limits context groups tiles lane_rows lane_columns first final Width Checked Groups Tiles Rows Columns PhysicalGrid PhysicalBlock LogicalRows LogicalColumns Run.
 assert(Physical:check_execution_context iw(PhysicalContext limits context)=Returned tt)by(subst iw;eapply bound_context_execution;exact Checked).
 destruct(rectangular_launch_owner_ranges _ _ _ _ Checked)as[Block Thread].
 assert(BlockRow:0<=rectangular_row_owner context/tiles<groups)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 assert(ThreadRow:0<=rectangular_column_owner context/lane_columns<lane_rows)by(split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
 pose proof(Z.mod_pos_bound(rectangular_row_owner context)tiles Tiles)as BlockColumn.
 pose proof(Z.mod_pos_bound(rectangular_column_owner context)lane_columns Columns)as ThreadColumn.
 assert(WF:forall value,0<=value<scalar_half iw Index->value_well_formed iw(Bits Index value)).
 { intros;unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
 assert(Vblock:final(base+4)%nat=Some(ScalarBinding(Bits Index(rectangular_row_owner context)))).
 { eapply(pure_prefix_identity_binding (lane_generated_prefix base groups tiles lane_rows lane_columns) iw limits context first final GpuBlockId _);[exact Physical|unfold lane_generated_prefix;left;reflexivity|exact Run]. }
 assert(Vthread:final(base+5)%nat=Some(ScalarBinding(Bits Index(rectangular_column_owner context)))).
 { eapply(pure_prefix_identity_binding (lane_generated_prefix base groups tiles lane_rows lane_columns) iw limits context first final GpuThreadId _);[exact Physical|unfold lane_generated_prefix;right;left;reflexivity|exact Run]. }
 assert(Vtiles:final(base+6)%nat=Some(ScalarBinding(Bits Index tiles))).
 { replace(Bits Index tiles)with(make_bits iw Index tiles)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF tiles ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns);[|exact Run];cbn[lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vrows:final(base+7)%nat=Some(ScalarBinding(Bits Index lane_rows))).
 { replace(Bits Index lane_rows)with(make_bits iw Index lane_rows)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF lane_rows ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns);[|exact Run];cbn[lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vcolumns:final(base+8)%nat=Some(ScalarBinding(Bits Index lane_columns))).
 { replace(Bits Index lane_columns)with(make_bits iw Index lane_columns)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF lane_columns ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns);[|exact Run];cbn[lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vgroups:final(base+9)%nat=Some(ScalarBinding(Bits Index groups))).
 { replace(Bits Index groups)with(make_bits iw Index groups)by(unfold make_bits;rewrite(normalize_bits_small _ _ _(WF groups ltac:(nia)));reflexivity).
   eapply index_prefix_constant_runtime with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns);[|exact Run];cbn[lane_generated_prefix generated_identity_instruction index_prefix_constants index_constant_binding lane_prefix_constant scalar_instruction scalar_result In];auto 30. }
 assert(Vbr:final(base+10)%nat=Some(ScalarBinding(Bits Index(rectangular_row_owner context/tiles)))).
 { eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=DivU);[lane_member|exact Run|exact Vblock|exact Vtiles|apply WF;nia|].
   apply index_quotient_eval;try(apply WF;nia);assumption. }
 assert(Vbc:final(base+11)%nat=Some(ScalarBinding(Bits Index(rectangular_row_owner context mod tiles)))).
 { eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=RemU);[lane_member|exact Run|exact Vblock|exact Vtiles|apply WF;nia|].
   apply index_remainder_eval;try(apply WF;nia);assumption. }
 assert(Vtr:final(base+12)%nat=Some(ScalarBinding(Bits Index(rectangular_column_owner context/lane_columns)))).
 { eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=DivU);[lane_member|exact Run|exact Vthread|exact Vcolumns|apply WF;nia|].
   apply index_quotient_eval;try(apply WF;nia);assumption. }
 assert(Vtc:final(base+13)%nat=Some(ScalarBinding(Bits Index(rectangular_column_owner context mod lane_columns)))).
 { eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=RemU);[lane_member|exact Run|exact Vthread|exact Vcolumns|apply WF;nia|].
   apply index_remainder_eval;try(apply WF;nia);assumption. }
 assert(Vrb:final(base+14)%nat=Some(ScalarBinding(Bits Index(rectangular_row_owner context/tiles*lane_rows)))).
 { eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=Mul);[lane_member|exact Run|exact Vbr|exact Vrows|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia. }
 assert(Vcb:final(base+15)%nat=Some(ScalarBinding(Bits Index(rectangular_row_owner context mod tiles*lane_columns)))).
 { eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=Mul);[lane_member|exact Run|exact Vbc|exact Vcolumns|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia. }
 unfold lane_generated_bindings,lane_group_row_owner,lane_group_column_owner;repeat split.
 - eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=Add);[lane_member|exact Run|exact Vrb|exact Vtr|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexSum);apply WF;nia.
 - eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=Mul);[lane_member|exact Run|exact Vgroups|exact Vrows|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia.
 - eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=Add);[lane_member|exact Run|exact Vcb|exact Vtc|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexSum);apply WF;nia.
 - eapply lane_prefix_binary_binding with(prefix:=lane_generated_prefix base groups tiles lane_rows lane_columns)(code:=Mul);[lane_member|exact Run|exact Vtiles|exact Vcolumns|apply WF;nia|].
   apply(index_arithmetic_eval iw IndexProduct);apply WF;nia.
Qed.
Theorem lane_full_prefix_values : forall prefix base iw limits context groups tiles lane_rows lane_columns first final,
 iw=launch_index_width limits->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=Returned tt->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 groups*tiles<scalar_half iw Index->lane_rows*lane_columns<scalar_half iw Index->
 groups*lane_rows<scalar_half iw Index->tiles*lane_columns<scalar_half iw Index->
 eval_pure_prefix iw(PhysicalContext limits context)(prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)first=Returned final->
 lane_generated_bindings base groups tiles lane_rows lane_columns context final.
Proof.
 intros prefix base iw limits context groups tiles lane_rows lane_columns first final Width Checked Groups Tiles Rows Columns PhysicalGrid PhysicalBlock LogicalRows LogicalColumns Run.
 rewrite pure_prefix_append in Run;destruct(eval_pure_prefix _ _ prefix first)as[middle|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 eapply lane_generated_prefix_values;eassumption.
Qed.
Definition lane_prefix_environment iw limits prefix base groups tiles lane_rows lane_columns initial context:=
 match eval_pure_prefix iw(PhysicalContext limits context)(prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)initial with
 |Returned local=>local|_=>initial end.
Theorem lane_prefix_agrees : forall prefix base iw limits source_context context groups tiles lane_rows lane_columns initial first final,
 check_execution_context iw source_context=Returned tt->
 check_execution_context iw(PhysicalContext limits context)=Returned tt->
 forallb(bounded_scalar_prefix_instructionb base)prefix=true->
 eval_pure_prefix iw source_context prefix initial=Returned first->
 eval_pure_prefix iw(PhysicalContext limits context)(prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)initial=Returned final->
 environments_agree_below base first final.
Proof.
 intros prefix base iw limits source_context context groups tiles lane_rows lane_columns initial first final Source Physical Bounded First Run.
 rewrite pure_prefix_append in Run;destruct(eval_pure_prefix iw(PhysicalContext limits context)prefix initial)as[middle|r| |r|r]eqn:Middle;cbn[bind_execution]in Run;try discriminate.
 destruct(bounded_scalar_prefix_correspondence prefix base iw source_context(PhysicalContext limits context)initial initial first
  Source Physical(environments_agree_below_refl _ _)Bounded First)as[actual[Actual Agree]].
 rewrite Middle in Actual;injection Actual as <-.
 eapply environments_agree_below_trans;[exact Agree|eapply lane_generated_prefix_preserves_source;exact Run].
Qed.
Theorem lane_prefix_environment_correct : forall prefix base limits source_context context groups tiles lane_rows lane_columns initial first,
 check_execution_context(launch_index_width limits)source_context=Returned tt->
 check_bound_launch_context limits(lane_group_launch groups tiles lane_rows lane_columns)context=Returned tt->
 forallb(bounded_scalar_prefix_instructionb base)prefix=true->
 0<groups->0<tiles->0<lane_rows->0<lane_columns->
 groups*tiles<scalar_half(launch_index_width limits)Index->lane_rows*lane_columns<scalar_half(launch_index_width limits)Index->
 groups*lane_rows<scalar_half(launch_index_width limits)Index->tiles*lane_columns<scalar_half(launch_index_width limits)Index->
 eval_pure_prefix(launch_index_width limits)source_context prefix initial=Returned first->
 (exists final,eval_pure_prefix(launch_index_width limits)(PhysicalContext limits context)
  (prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)initial=Returned final)->
 let final:=lane_prefix_environment(launch_index_width limits)limits prefix base groups tiles lane_rows lane_columns initial context in
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits context)
  (prefix++lane_generated_prefix base groups tiles lane_rows lane_columns)initial=Returned final /\
 environments_agree_below base first final /\lane_generated_bindings base groups tiles lane_rows lane_columns context final.
Proof.
 intros prefix base limits source_context context groups tiles lane_rows lane_columns initial first Source Checked Bounded Groups Tiles Rows Columns PhysicalGrid PhysicalBlock LogicalRows LogicalColumns First[final Run].
 cbn zeta;unfold lane_prefix_environment;rewrite Run;split;[reflexivity|];split.
 - eapply lane_prefix_agrees;[exact Source|eapply bound_context_execution;exact Checked|exact Bounded|exact First|exact Run].
 - eapply lane_full_prefix_values;eauto.
Qed.
