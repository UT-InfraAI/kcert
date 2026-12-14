(** Finite roles for the generated five-operation point-output leader guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import execution.StructuredEquality readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses Require Import boolean.BooleanGuardProvenance.
Import ListNotations.
Record canonical_post_roles := {
 canonical_partial_id:nat;canonical_flag_id:nat;canonical_extent:Z;
 canonical_tid_id:nat;canonical_zero_id:nat;
 canonical_lane_equal_id:nat;canonical_batch_valid_id:nat;canonical_column_valid_id:nat;
 canonical_middle_id:nat;canonical_condition_id:nat;
 canonical_batch_id:nat;canonical_batch_upper_id:nat;canonical_column_id:nat;canonical_column_upper_id:nat;
 canonical_input_views:list nat;canonical_output_view:nat;
}.
Definition canonical_index_less_operation:scalar_operation:={|scalar_instruction:=Compare ULt;
 scalar_operands:=[Index;Index];scalar_result:=Integer W1;scalar_properties:=[]|}.
Definition canonical_guard_prefix roles:=[
 ScalarInstruction(canonical_lane_equal_id roles)index_guard_equal_operation[canonical_tid_id roles;canonical_zero_id roles];
 ScalarInstruction(canonical_batch_valid_id roles)canonical_index_less_operation[canonical_batch_id roles;canonical_batch_upper_id roles];
 ScalarInstruction(canonical_column_valid_id roles)canonical_index_less_operation[canonical_column_id roles;canonical_column_upper_id roles];
 ScalarInstruction(canonical_middle_id roles)boolean_guard_and_operation[canonical_lane_equal_id roles;canonical_batch_valid_id roles];
 ScalarInstruction(canonical_condition_id roles)boolean_guard_and_operation[canonical_middle_id roles;canonical_column_valid_id roles]].
Definition canonical_post_roleb roles instruction:=match instruction with
 |LoadInstruction _ view _=>existsb(Nat.eqb view)(canonical_input_views roles++[canonical_partial_id roles;canonical_flag_id roles])
 |StoreInstruction view _ _=>Nat.eqb view(canonical_output_view roles)
 |_=>true end.
Definition canonical_input_scopeb roles source_prefix:=forallb
 (fun view=>existsb(Nat.eqb view)(readonly_prefix_views source_prefix))(canonical_input_views roles).
Definition admission_fact_eq_dec(first second:admission_fact):{first=second}+{first<>second}.
Proof. decide equality;repeat decide equality. Defined.
Definition admission_fact_pair_eq_dec(first second:nat*admission_fact):{first=second}+{first<>second}.
Proof. decide equality;[apply admission_fact_eq_dec|apply Nat.eq_dec]. Defined.
Definition admission_facts_eq_dec:=list_eq_dec admission_fact_pair_eq_dec.
Lemma canonical_guard_lane_node :forall roles,
 In(ScalarInstruction(canonical_lane_equal_id roles)index_guard_equal_operation[canonical_tid_id roles;canonical_zero_id roles])(canonical_guard_prefix roles).
Proof. intros;left;reflexivity. Qed.
Lemma canonical_guard_middle_node :forall roles,
 In(ScalarInstruction(canonical_middle_id roles)boolean_guard_and_operation[canonical_lane_equal_id roles;canonical_batch_valid_id roles])(canonical_guard_prefix roles).
Proof. intros;right;right;right;left;reflexivity. Qed.
Lemma canonical_guard_condition_node :forall roles,
 In(ScalarInstruction(canonical_condition_id roles)boolean_guard_and_operation[canonical_middle_id roles;canonical_column_valid_id roles])(canonical_guard_prefix roles).
Proof. intros;right;right;right;right;left;reflexivity. Qed.
Lemma canonical_input_scopeb_sound :forall roles source_prefix,
 canonical_input_scopeb roles source_prefix=true ->incl(canonical_input_views roles)(readonly_prefix_views source_prefix).
Proof.
 intros roles source_prefix Checked view Member;unfold canonical_input_scopeb in Checked.
 apply forallb_forall with(x:=view)in Checked;[|exact Member].
 apply existsb_exists in Checked as[actual[Present Equal]];apply Nat.eqb_eq in Equal;subst;exact Present.
Qed.
Lemma canonical_post_load_role :forall roles result view indices,
 canonical_post_roleb roles(LoadInstruction result view indices)=true ->
 In view(canonical_input_views roles)\/view=canonical_partial_id roles\/view=canonical_flag_id roles.
Proof.
 intros roles result view indices Checked;cbn[canonical_post_roleb]in Checked.
 apply existsb_exists in Checked as[actual[Present Equal]];apply Nat.eqb_eq in Equal;subst.
 apply in_app_or in Present;destruct Present as[Original|Owned];[left;exact Original|right].
 cbn in Owned;destruct Owned as[Partial|[Flag|Empty]];[left;symmetry;exact Partial|right;symmetry;exact Flag|contradiction].
Qed.
Lemma canonical_post_store_role :forall roles view value indices,
 canonical_post_roleb roles(StoreInstruction view value indices)=true ->view=canonical_output_view roles.
Proof. intros;apply Nat.eqb_eq;exact H. Qed.
