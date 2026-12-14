(** Output addresses follow the source's executed row multiplication and
    column binder. Native logical ownership does not supply an address flag. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedPrimitive RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.FloatingPrefixExecution execution.StructuredEquality
 vector.Fp16LoadRunExecution integer.SubgroupSourceExecution integer.SubgroupSourceCaptures integer.I32SubgroupEpilogue.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_parent_capture syntax context root group column:=
 bind_execution(subgroup_source_capture syntax context root group column)
 (fun env=>eval_pure_prefix Index64 context(source_column_prefix syntax)env).
Definition subgroup_row_address_operation syntax:=ScalarInstruction(epi_output_base(source_epilogue syntax))
 (scalar_declaration(Binary Mul)[Index;Index]Index[])[source_group syntax;source_columns syntax].
Definition subgroup_capture_address_checkb syntax:=
 existsb(fun instruction=>if structured_instruction_eq_dec instruction(subgroup_row_address_operation syntax)then true else false)
  (source_row_prefix syntax)&&Nat.eqb(epi_column(source_epilogue syntax))(source_column syntax).
Theorem subgroup_parent_capture_address:forall syntax(cfg:byte_memory_config)context root group column parent(memory:byte_memory)cols,
 check_execution_context Index64 context=Returned tt ->
 forallb pure_prefix_instruction(source_row_prefix syntax)=true ->Forall readonly_instruction(source_row_prefix syntax) ->
 subgroup_capture_address_checkb syntax=true ->root(source_columns syntax)=Some(ScalarBinding(Bits Index cols)) ->
 0<=group<scalar_modulus Index64 Index ->0<=column<scalar_modulus Index64 Index ->
 0<=group*cols<scalar_modulus Index64 Index ->
 subgroup_parent_capture syntax context root group column=Returned parent ->
 parent(epi_output_base(source_epilogue syntax))=Some(ScalarBinding(Bits Index(group*cols))) /\
 parent(epi_column(source_epilogue syntax))=Some(ScalarBinding(Bits Index column)) /\
 forall id value,root id=Some value ->parent id=Some value.
Proof.
 intros syntax cfg context root group column parent memory cols Context Pure Readonly Checked Columns GroupRange ColumnRange AddressRange Run.
 unfold subgroup_parent_capture,subgroup_source_capture in Run;rewrite bind_execution_associative in Run.
 destruct(bind_fresh root(source_group syntax)(ScalarBinding(make_bits Index64 Index group)))as[entered| | | |]eqn:Entered;
 cbn[bind_execution]in Run;try discriminate.
 destruct(eval_pure_prefix Index64 context(source_row_prefix syntax)entered)as[row| | | |]eqn:Row;
 cbn[bind_execution]in Run;try discriminate.
 destruct(bind_fresh row(source_column syntax)(ScalarBinding(make_bits Index64 Index column)))as[env| | | |]eqn:Column;
 cbn[bind_execution]in Run;try discriminate.
 assert(GroupValue:entered(source_group syntax)=Some(ScalarBinding(Bits Index group))).
 { pose proof(bind_fresh_lookup _ _ _ _ Entered)as Value;unfold make_bits in Value;
   rewrite normalize_bits_small in Value by exact GroupRange;exact Value. }
 assert(ColumnValue:env(source_column syntax)=Some(ScalarBinding(Bits Index column))).
 { pose proof(bind_fresh_lookup _ _ _ _ Column)as Value;unfold make_bits in Value;
   rewrite normalize_bits_small in Value by exact ColumnRange;exact Value. }
 unfold subgroup_capture_address_checkb in Checked;apply Bool.andb_true_iff in Checked as[Member SameColumn].
 apply Nat.eqb_eq in SameColumn.
 apply existsb_exists in Member as[instruction[Member Same]].
 destruct(structured_instruction_eq_dec _ _)as[Equal|Different];[subst instruction|discriminate].
 assert(Base:row(epi_output_base(source_epilogue syntax))=Some(ScalarBinding(Bits Index(group*cols)))).
 { pose proof(subgroup_source_binary_capture(source_row_prefix syntax)cfg context entered row memory
   (epi_output_base(source_epilogue syntax))Mul Index(source_group syntax)(source_columns syntax)group cols(group*cols)
   Context Pure Readonly Row Member GroupValue
   (bind_fresh_preserves_known _ _ _ _ _ _ Entered Columns)eq_refl)as Value.
   unfold make_bits in Value;rewrite normalize_bits_small in Value by exact AddressRange;exact Value. }
 split.
 - apply(pure_prefix_preserves_existing _ _ _ _ _ Run);eapply bind_fresh_preserves_known;[exact Column|exact Base].
 - split.
   + rewrite SameColumn;apply(pure_prefix_preserves_existing _ _ _ _ _ Run);exact ColumnValue.
   + intros id value Known;apply(pure_prefix_preserves_existing _ _ _ _ _ Run).
     eapply bind_fresh_preserves_known;[exact Column|apply(pure_prefix_preserves_existing _ _ _ _ _ Row)].
     eapply bind_fresh_preserves_known;[exact Entered|exact Known].
Qed.

Theorem subgroup_source_output_coordinates:forall group column cols,
 0<=group ->0<=column<cols ->
 let output:=Z.to_nat(group*cols+column)in
 Z.of_nat output/cols=group /\Z.of_nat output mod cols=column.
Proof.
 intros group column cols Group Column output;unfold output;rewrite Z2Nat.id by nia;split;symmetry.
 - eapply Z.div_unique with(r:=column);[left;exact Column|ring].
 - eapply Z.mod_unique with(q:=group);[left;exact Column|ring].
Qed.
