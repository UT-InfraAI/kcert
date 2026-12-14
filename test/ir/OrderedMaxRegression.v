From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR FloatingOps FloatingConversions RuntimeTypes.
From Kcert.Analyses Require Import ordered.OrderedMaxValue ordered.OrderedMaxRuntime ordered.OrderedMaxForm ordered.OrderedMaxExecution ordered.OrderedMaxPath.
Import ListNotations.
Open Scope nat_scope.
Definition checked_max_tail := {|max_acc:=0;max_x:=1;max_aord:=2;max_keep:=3;
  max_picked:=4;max_retain:=5;max_xord:=6;max_next:=7|}.
Example max_graph_accepted : describe_max_tail 0 (max_source_tail checked_max_tail)=Some checked_max_tail.
Proof. vm_compute;reflexivity. Qed.
Example max_changed_yield_refused : describe_max_tail 0
  (fold_right RegionDo (RegionEnd YieldExit [1%nat]) (max_common checked_max_tail++max_source_last checked_max_tail))=None.
Proof. vm_compute;reflexivity. Qed.
Example max_duplicate_refused : max_tail_check
  {|max_acc:=0;max_x:=1;max_aord:=2;max_keep:=3;max_picked:=2;max_retain:=5;max_xord:=6;max_next:=7|}=false.
Proof. reflexivity. Qed.
Example max_input_result_alias_refused : max_tail_check
  {|max_acc:=0;max_x:=1;max_aord:=2;max_keep:=3;max_picked:=0;max_retain:=5;max_xord:=6;max_next:=7|}=false.
Proof. reflexivity. Qed.
Example max_equal_inputs_allowed : max_tail_check
  {|max_acc:=0;max_x:=0;max_aord:=2;max_keep:=3;max_picked:=4;max_retain:=5;max_xord:=6;max_next:=7|}=true.
Proof. reflexivity. Qed.
Example max_positive_zero_first : max_compact_result (Some 0%Z) (Some 2147483648%Z)=Some 0%Z.
Proof. vm_compute;reflexivity. Qed.
Example max_negative_zero_first : max_compact_result (Some 2147483648%Z) (Some 0%Z)=Some 2147483648%Z.
Proof. vm_compute;reflexivity. Qed.
Example max_last_signaling_nan_raw : max_compact_result (Some 2143289410%Z) (Some 4286578737%Z)=Some 4286578737%Z.
Proof. vm_compute;reflexivity. Qed.
Example max_prior_nan_retained : max_compact_result (Some 2143289410%Z) (Some 1065353216%Z)=Some 2143289410%Z.
Proof. vm_compute;reflexivity. Qed.
Example max_poison_overridden_by_last_nan : max_compact_result None (Some 2143289410%Z)=Some 2143289410%Z.
Proof. vm_compute;reflexivity. Qed.
Example max_poison_retained_for_finite : max_compact_result None (Some 1065353216%Z)=None.
Proof. vm_compute;reflexivity. Qed.
Example max_loop_checked : max_instruction_check
  (ForInstruction 8 9 10 11 [0] [12] [13] [FloatingType Binary32] (max_source_tail checked_max_tail))
  (ForInstruction 8 9 10 11 [0] [12] [13] [FloatingType Binary32] (max_compact_tail checked_max_tail))=true.
Proof. vm_compute;reflexivity. Qed.
Example max_all_outcomes : forall iw fuel cfg context env memory,
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] (max_source_tail checked_max_tail) env memory=
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] (max_compact_tail checked_max_tail) env memory.
Proof. intros;apply max_tail_outcomes;reflexivity. Qed.
