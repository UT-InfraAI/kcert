(** Canonical grouping keeps participant order and propagates failures. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Analyses Require Import execution.GroupedExecutionFold.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition fold_record index(state:list nat):=Returned(state++[index]).
Example two_members_per_group_visit_each_virtual_participant_once:
 execute_participant_groups fold_record 3 2 0[]=Returned[0;1;2;3;4;5].
Proof. vm_compute;reflexivity. Qed.
Example grouping_retains_a_nonzero_virtual_range_start:
 execute_participant_groups fold_record 2 3 10[]=Returned[10;11;12;13;14;15].
Proof. vm_compute;reflexivity. Qed.
Definition fold_fail index(state:list nat):=if Nat.eqb index 3 then Undefined "test participant"else fold_record index state.
Example a_source_failure_is_not_hidden_by_grouping:
 execute_participant_groups fold_fail 3 2 0[]=Undefined "test participant"/\
 execute_participant_range fold_fail 6 0[]=Undefined "test participant".
Proof. vm_compute;split;reflexivity. Qed.
Example an_empty_member_range_has_no_effect:
 execute_participant_groups fold_record 5 0 10[7;8]=Returned[7;8].
Proof. vm_compute;reflexivity. Qed.
