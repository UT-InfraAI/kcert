(** Physical block owner numbers follow the coordinate quotient map. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout coalesce.CoalescedLaunch coalesce.CoalescedAllocationLayout.
Open Scope Z_scope.
Theorem coalesced_owner_block_quotient:forall limits groups original physical,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 launch_context_valid limits physical->
 Z.of_N(context_block(physical_access_context(coalesced_virtual_context groups original physical)))/groups=
 Z.of_N(context_block(physical_access_context physical)) /\
 Z.of_N(context_block(physical_access_context(coalesced_virtual_context groups original physical)))mod groups=
 dim_x(context_thread_coordinates physical)mod groups.
Proof.
 intros limits groups original physical Checked Shape Physical.
 pose proof(coalesced_virtual_context_valid _ _ _ _ Checked Shape Physical)as Virtual.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[Old[Groups Rest]]].
 pose proof(proj1(proj2 Physical))as NewLaunch.
 pose proof(proj1(proj2(proj2 Physical)))as NewBlock.
 pose proof(proj1(proj2(proj2 Virtual)))as OldBlock.
 pose proof(linearize_coordinates_bounds _ _(proj1 NewLaunch)NewBlock)as[NewNonnegative NewUpper].
 pose proof(linearize_coordinates_bounds _ _(proj1 Old)OldBlock)as[OldNonnegative OldUpper].
 unfold physical_access_context;cbn[context_block].
 cbn[coalesced_virtual_context context_launch]in OldNonnegative|-*.
 rewrite !Z2N.id by assumption.
 apply(coalesced_quotient_remainder_unique
 (linearize_coordinates(context_block_coordinates(coalesced_virtual_context groups original physical))(launch_grid original))
 groups(linearize_coordinates(context_block_coordinates physical)(launch_grid(context_launch physical)))
 (dim_x(context_thread_coordinates physical)mod groups)Groups(Z.mod_pos_bound _ _ Groups)).
 eapply coalesced_virtual_linear_block;eassumption.
Qed.
