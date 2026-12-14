(** Flattened owned-allocation indices follow the workgroup bijection. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout coalesce.CoalescedLaunch.
Open Scope Z_scope.
Definition coalesced_parent_allocation groups declarations source_index:=
 ((source_index/declarations)/groups)*declarations+source_index mod declarations.
Definition coalesced_allocation_slot groups declarations source_index:=
 (source_index/declarations)mod groups.
Definition coalesced_origin_allocation groups declarations parent slot:=
 ((parent/declarations)*groups+slot)*declarations+parent mod declarations.
Definition coalesced_rebased_origin groups declarations base parent slot:=
 base+coalesced_origin_allocation groups declarations(parent-base)slot.
Theorem coalesced_origin_inverse:forall groups declarations parent slot,
 0<groups->0<declarations->0<=slot<groups->
 coalesced_parent_allocation groups declarations(coalesced_origin_allocation groups declarations parent slot)=parent /\
 coalesced_allocation_slot groups declarations(coalesced_origin_allocation groups declarations parent slot)=slot.
Proof.
 intros groups declarations parent slot Groups Declarations Slot.
 destruct(coalesced_quotient_remainder_unique(coalesced_origin_allocation groups declarations parent slot)
 declarations((parent/declarations)*groups+slot)(parent mod declarations)Declarations
 (Z.mod_pos_bound parent declarations Declarations)eq_refl)as[Block Position].
 destruct(coalesced_quotient_remainder_unique((parent/declarations)*groups+slot)groups(parent/declarations)slot Groups Slot eq_refl)
 as[Parent SlotEquation].
 unfold coalesced_parent_allocation,coalesced_allocation_slot;rewrite Block,Position,Parent,SlotEquation.
 split;[pose proof(Z.div_mod parent declarations ltac:(lia));nia|reflexivity].
Qed.
Theorem coalesced_parent_inverse:forall groups declarations source_index,
 0<groups->0<declarations->
 coalesced_origin_allocation groups declarations(coalesced_parent_allocation groups declarations source_index)
 (coalesced_allocation_slot groups declarations source_index)=source_index.
Proof.
 intros groups declarations source_index Groups Declarations.
 destruct(coalesced_quotient_remainder_unique(coalesced_parent_allocation groups declarations source_index)declarations
 ((source_index/declarations)/groups)(source_index mod declarations)Declarations
 (Z.mod_pos_bound source_index declarations Declarations)eq_refl)as[Parent Position].
 unfold coalesced_origin_allocation;rewrite Parent,Position;unfold coalesced_allocation_slot.
 pose proof(Z.div_mod(source_index/declarations)groups ltac:(lia)).
 pose proof(Z.div_mod source_index declarations ltac:(lia));nia.
Qed.
Theorem coalesced_origin_injective:forall groups declarations first first_slot second second_slot,
 0<groups->0<declarations->0<=first_slot<groups->0<=second_slot<groups->
 coalesced_origin_allocation groups declarations first first_slot=coalesced_origin_allocation groups declarations second second_slot->
 first=second /\first_slot=second_slot.
Proof.
 intros groups declarations first first_slot second second_slot Groups Declarations First Second Equal.
 destruct(coalesced_origin_inverse groups declarations first first_slot Groups Declarations First)as[A B].
 destruct(coalesced_origin_inverse groups declarations second second_slot Groups Declarations Second)as[C D].
 rewrite Equal in A,B;split;congruence.
Qed.
Theorem coalesced_rebased_origin_injective:forall groups declarations base first first_slot second second_slot,
 0<groups->0<declarations->0<=first_slot<groups->0<=second_slot<groups->
 coalesced_rebased_origin groups declarations base first first_slot=coalesced_rebased_origin groups declarations base second second_slot->
 first=second /\first_slot=second_slot.
Proof.
 intros groups declarations base first first_slot second second_slot Groups Declarations First Second Equal.
 unfold coalesced_rebased_origin in Equal.
 assert(Origin:coalesced_origin_allocation groups declarations(first-base)first_slot=
 coalesced_origin_allocation groups declarations(second-base)second_slot)by lia.
 destruct(coalesced_origin_injective _ _ _ _ _ _ Groups Declarations First Second Origin);split;lia.
Qed.
Theorem coalesced_origin_allocation_bounds:forall groups declarations blocks parent slot,
 0<groups->0<declarations->0<=parent<blocks*declarations->0<=slot<groups->
 0<=coalesced_origin_allocation groups declarations parent slot<blocks*groups*declarations.
Proof.
 intros groups declarations blocks parent slot Groups Declarations Parent Slot.
 pose proof(Z.mod_pos_bound parent declarations Declarations)as Position.
 assert(Block:0<=parent/declarations<blocks).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 unfold coalesced_origin_allocation;nia.
Qed.
Theorem coalesced_parent_allocation_bounds:forall groups declarations blocks source_index,
 0<groups->0<declarations->0<=source_index<blocks*groups*declarations->
 0<=coalesced_parent_allocation groups declarations source_index<blocks*declarations /\
 0<=coalesced_allocation_slot groups declarations source_index<groups.
Proof.
 intros groups declarations blocks source_index Groups Declarations Source.
 pose proof(Z.mod_pos_bound source_index declarations Declarations)as Position.
 assert(Block:0<=source_index/declarations<blocks*groups).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 assert(Parent:0<=(source_index/declarations)/groups<blocks).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 pose proof(Z.mod_pos_bound(source_index/declarations)groups Groups)as Slot.
 unfold coalesced_parent_allocation,coalesced_allocation_slot;split;[split;nia|exact Slot].
Qed.
Theorem coalesced_grid_volume:forall limits groups original,
 checked_coalesced_launch limits groups original->
 dimensions_volume(launch_grid original)=dimensions_volume(launch_grid(coalesced_launch groups original))*groups.
Proof.
 intros limits groups original Checked.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[_[_[Grid _]]]].
 unfold dimensions_volume;cbn[coalesced_launch launch_grid dim_x dim_y dim_z]in Grid|-*;nia.
Qed.
Theorem coalesced_virtual_linear_block:forall limits groups original physical,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 linearize_coordinates(context_block_coordinates(coalesced_virtual_context groups original physical))(launch_grid original)=
 linearize_coordinates(context_block_coordinates physical)(launch_grid(context_launch physical))*groups+
 dim_x(context_thread_coordinates physical)mod groups.
Proof.
 intros limits groups original physical Checked Shape.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[_[_[Grid _]]]].
 rewrite Shape;unfold linearize_coordinates,coalesced_virtual_context,coalesced_virtual_block;
 cbn[context_block_coordinates dim_x dim_y dim_z].
 rewrite Grid;cbn[coalesced_launch launch_grid dim_x dim_y dim_z];ring.
Qed.
