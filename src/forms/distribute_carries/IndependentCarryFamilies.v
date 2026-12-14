(** A finite check binds every carry to its actual root constants and to the
    same actual worker. No numerical input or floating-point answer is tested. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition independent_capture_boundb value:=(0<=?value)&&(value<?2147483648).
Definition independent_component_literalsb roles root lane proposed:=
 source_lane_literalb root Index(independent_source_width proposed)(Z.of_nat(independent_worker_lane_count roles)*32)&&
 source_lane_literalb root Index(independent_source_offset proposed)(32*Z.of_nat lane)&&
 source_lane_literalb root Index(independent_source_group proposed)(independent_worker_group_value roles lane)&&
 source_lane_literalb root(Integer W32)(independent_source_shift proposed)(independent_worker_shift_value roles lane)&&
 independent_capture_boundb(independent_worker_group_value roles lane)&&
 independent_capture_boundb(independent_worker_shift_value roles lane).
Definition independent_family_case bound views root source induction arguments worker roles lane:
 option{argument:nat&{proposed:independent_component_proposal&
   checked_independent_component bound views source lane induction argument worker roles proposed}}:=
 match nth_error arguments lane with
 |Some argument=>match prepare_independent_component bound views source lane induction argument worker roles with
   |Some(existT _ proposed checked)=>if independent_component_literalsb roles root lane proposed
     then Some(existT _ argument(existT _ proposed checked))else None
   |None=>None end
 |None=>None end.
Definition independent_family_checkb bound views root source induction arguments worker roles count:=
 Nat.eqb(List.length arguments)count&&forallb(fun lane=>match
 independent_family_case bound views root source induction arguments worker roles lane with
 |Some _=>true|None=>false end)(seq 0 count).
Record checked_independent_family bound views root source induction arguments worker roles count:={
 independent_family_checked:independent_family_checkb bound views root source induction arguments worker roles count=true
}.
Definition certify_independent_family bound views root source induction arguments worker roles count:
 option(checked_independent_family bound views root source induction arguments worker roles count).
Proof.
 destruct(independent_family_checkb bound views root source induction arguments worker roles count)eqn:Checked;
 [exact(Some{|independent_family_checked:=Checked|})|exact None].
Defined.
Theorem checked_independent_family_actual_component:forall bound views root source induction arguments worker roles count
 (checked:checked_independent_family bound views root source induction arguments worker roles count)lane,
 (lane<count)%nat->exists argument proposed,
 nth_error arguments lane=Some argument/\
 independent_component_literalsb roles root lane proposed=true/\
 inhabited(checked_independent_component bound views source lane induction argument worker roles proposed).
Proof.
 intros bound views root source induction arguments worker roles count checked lane Lane.
 pose proof(independent_family_checked _ _ _ _ _ _ _ _ _ checked)as Checked.
 unfold independent_family_checkb in Checked;apply Bool.andb_true_iff in Checked as[Length Cases].
 apply forallb_forall with(x:=lane)in Cases;[|apply in_seq;lia].
 unfold independent_family_case in Cases;destruct(nth_error arguments lane)as[argument|]eqn:Argument;[|discriminate].
 destruct(prepare_independent_component bound views source lane induction argument worker roles)as[[proposed component]|];[|discriminate].
 destruct(independent_component_literalsb roles root lane proposed)eqn:Literals;[|discriminate].
 exists argument,proposed;split;[reflexivity|];split;[exact Literals|constructor;exact component].
Qed.
Theorem checked_independent_component_root_captures:forall roles root lane proposed iw context first after,
 independent_component_literalsb roles root lane proposed=true->
 eval_pure_prefix iw context root first=Returned after->
 after(independent_source_width proposed)=Some(ScalarBinding(make_bits iw Index(Z.of_nat(independent_worker_lane_count roles)*32)))/\
 after(independent_source_offset proposed)=Some(ScalarBinding(make_bits iw Index(32*Z.of_nat lane)))/\
 after(independent_source_group proposed)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))/\
 after(independent_source_shift proposed)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane))).
Proof.
 intros roles root lane proposed iw context first after Checked Run.
 unfold independent_component_literalsb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[Width Offset]Group]Shift]GroupBound]ShiftBound].
 split;[eapply scalar_prefix_literal_runtime;[eapply source_lane_literalb_sound;exact Width|exact Run]|].
 split;[eapply scalar_prefix_literal_runtime;[eapply source_lane_literalb_sound;exact Offset|exact Run]|].
 assert(Exact:forall value,independent_capture_boundb value=true->
   make_bits iw Index value=Bits Index value/\make_bits iw(Integer W32)value=Bits(Integer W32)value).
 { intros value Bound;unfold independent_capture_boundb in Bound;apply Bool.andb_true_iff in Bound as[Nonnegative Upper].
   apply Z.leb_le in Nonnegative;apply Z.ltb_lt in Upper.
   assert(Widths:2147483648<=scalar_modulus iw Index/\2147483648<=scalar_modulus iw(Integer W32))
     by(destruct iw;vm_compute;split;discriminate).
   split;unfold make_bits;f_equal;apply normalize_bits_small;unfold value_well_formed;lia. }
 split.
 - pose proof(scalar_prefix_literal_runtime root iw context first after _ _ _
     (source_lane_literalb_sound _ _ _ _ Group)Run)as Value.
   rewrite(proj1(Exact _ GroupBound))in Value;exact Value.
 - pose proof(scalar_prefix_literal_runtime root iw context first after _ _ _
     (source_lane_literalb_sound _ _ _ _ Shift)Run)as Value.
   rewrite(proj2(Exact _ ShiftBound))in Value;exact Value.
Qed.

End OutputProfile.
