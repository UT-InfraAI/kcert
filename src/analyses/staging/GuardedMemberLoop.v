(** * An ordinary carried loop selects zero or one output member.
    This binds inactive members to actual loop semantics, without speculative
    loads or added arithmetic. The body may include its exact memory effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.
Theorem carried_loop_selects_single_member{A}:forall fuel iw(check:list A->bool)(body:typed_loop_body A)start upper step values memory,
 upper<=start+step->
 (start<upper->signed_index_rangeb iw(start+step)=true)->
 run_typed_for(S fuel)iw check body start upper step values memory=
 if start<?upper then check_typed_region_result check(body start values memory)else Returned(values,memory).
Proof.
 intros fuel iw check body start upper step values memory Bound Range.
 cbn[run_typed_for];destruct(start<?upper)eqn:Active;[|reflexivity].
 rewrite(Range(proj1(Z.ltb_lt _ _)Active)).
 destruct(check_typed_region_result check(body start values memory))as[[out written]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 apply run_typed_for_zero_iterations;exact Bound.
Qed.
Lemma axis_member_selection_bound : forall maximum active start,
 0<=start->0<=active<=maximum->active<=start+(maximum+1).
Proof. intros;lia. Qed.
Lemma axis_member_update_representable : forall iw maximum active start,
 0<=start->0<=active<=maximum->2*maximum+1<scalar_half iw Index->start<active->
 signed_index_rangeb iw(start+(maximum+1))=true.
Proof.
 intros iw maximum active start Start Active Capacity Enabled.
 apply signed_index_rangeb_spec;unfold signed_index_range.
 lia.
Qed.
Theorem axis_member_loop_exact{A}:forall fuel iw(check:list A->bool)(body:typed_loop_body A)maximum active start values memory,
 0<=start->0<=active<=maximum->2*maximum+1<scalar_half iw Index->
 run_typed_for(S fuel)iw check body start active(maximum+1)values memory=
 if start<?active then check_typed_region_result check(body start values memory)else Returned(values,memory).
Proof.
 intros;apply carried_loop_selects_single_member.
 - apply axis_member_selection_bound;assumption.
 - apply axis_member_update_representable;assumption.
Qed.

From Kcert.Spec.ir Require Import RuntimeBinding RuntimeStructured.
From Kcert.Analyses.memory Require Import RankOneAccess.
Theorem runtime_axis_member_loop_exact : forall fuel iw types body maximum active start values memory,
 0<=start<scalar_half iw Index->0<=active<=maximum->2*maximum+1<scalar_half iw Index->
 runtime_arguments_check iw types values=true->
 eval_runtime_for(S fuel)iw types body(Bits Index start)(Bits Index active)(Bits Index(maximum+1))values memory=
 if start<?active then check_typed_region_result(runtime_arguments_check iw types)(body start values memory)else Returned(values,memory).
Proof.
 intros fuel iw types body maximum active start values memory Start Active Capacity Initial.
 assert(WF:forall value,0<=value<scalar_half iw Index->value_wfb iw(Bits Index value)=true).
 { intros;apply value_wfb_spec;unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
 unfold eval_runtime_for,eval_typed_for;cbn[scalar_arguments_check value_type scalar_type_eqb].
 rewrite(WF start Start),(WF active ltac:(lia)),(WF(maximum+1)ltac:(lia)),Initial.
 cbn[andb];rewrite(signed_nonnegative_index iw start Start),
  (signed_nonnegative_index iw active ltac:(lia)),(signed_nonnegative_index iw(maximum+1)ltac:(lia)).
 rewrite(proj2(Z.ltb_lt 0(maximum+1))ltac:(lia)).
 apply axis_member_loop_exact;lia.
Qed.
Theorem nested_axis_member_loop_exact : forall fuel iw types body maximum_rows active_rows row maximum_columns active_columns column values memory,
 0<=row<scalar_half iw Index->0<=active_rows<=maximum_rows->2*maximum_rows+1<scalar_half iw Index->
 0<=column<scalar_half iw Index->0<=active_columns<=maximum_columns->2*maximum_columns+1<scalar_half iw Index->
 runtime_arguments_check iw types values=true->
 eval_runtime_for(S fuel)iw types
  (fun selected_row current current_memory=>eval_runtime_for(S fuel)iw types(body selected_row)
    (Bits Index column)(Bits Index active_columns)(Bits Index(maximum_columns+1))current current_memory)
  (Bits Index row)(Bits Index active_rows)(Bits Index(maximum_rows+1))values memory=
 if(row<?active_rows)&&(column<?active_columns)
 then check_typed_region_result(runtime_arguments_check iw types)(body row column values memory)
 else Returned(values,memory).
Proof.
 intros fuel iw types body maximum_rows active_rows row maximum_columns active_columns column values memory
 Row Rows RowCapacity Column Columns ColumnCapacity Initial.
 rewrite(runtime_axis_member_loop_exact _ _ _ _ _ _ _ _ _ Row Rows RowCapacity Initial).
 destruct(row<?active_rows)eqn:RowActive;[|reflexivity].
 rewrite(runtime_axis_member_loop_exact _ _ _ _ _ _ _ _ _ Column Columns ColumnCapacity Initial).
 destruct(column<?active_columns)eqn:ColumnActive;cbn[andb].
 - unfold check_typed_region_result;destruct(body row column values memory)as[[out written]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   destruct(runtime_arguments_check iw types out)eqn:Types;cbn[bind_execution];rewrite?Types;reflexivity.
 - cbn[check_typed_region_result bind_execution];rewrite Initial;reflexivity.
Qed.
