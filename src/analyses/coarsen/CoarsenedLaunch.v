(** Complete virtual participants inside one unchanged workgroup allocation. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import scheduling.ParticipantCoarseningCounts.
Open Scope Z_scope.
Definition coarsened_launch factor original:=
 {|launch_grid:=launch_grid original;
   launch_block:={|dim_x:=dim_x(launch_block original)/factor;dim_y:=1;dim_z:=1|}|}.
Definition coarsened_launch_check limits factor original:=
 launch_limits_check limits&&launch_validb limits original&&
 participant_coarsening_countsb(dim_x(launch_block original))factor&&
 (dim_y(launch_block original)=?1)&&(dim_z(launch_block original)=?1)&&
 launch_validb limits(coarsened_launch factor original).
Record checked_coarsened_launch limits factor original:={
 coarsened_launch_checked:coarsened_launch_check limits factor original=true
}.
Definition certify_coarsened_launch limits factor original:option(checked_coarsened_launch limits factor original).
Proof.
 destruct(coarsened_launch_check limits factor original)eqn:Checked;
 [exact(Some{|coarsened_launch_checked:=Checked|})|exact None].
Defined.
Theorem coarsened_launch_facts:forall limits factor original,
 checked_coarsened_launch limits factor original->
 launch_limits_well_formed limits/\launch_valid limits original/\1<factor/\
 dim_x(launch_block original)=dim_x(launch_block(coarsened_launch factor original))*factor/\
 dim_y(launch_block original)=1/\dim_z(launch_block original)=1/\
 launch_valid limits(coarsened_launch factor original).
Proof.
 intros limits factor original[Checked];unfold coarsened_launch_check in Checked;repeat rewrite andb_true_iff in Checked.
 destruct Checked as[[[[[Limits Old]Count]Y]Z]New].
 apply launch_limits_check_spec in Limits;apply launch_validb_spec in Old,New;apply Z.eqb_eq in Y,Z.
 apply participant_coarsening_counts_spec in Count as[Factor[Positive Divides]].
 split;[exact Limits|];split;[exact Old|];split;[exact Factor|];split.
 - cbn[coarsened_launch launch_block dim_x];pose proof(Z.div_mod(dim_x(launch_block original))factor ltac:(lia));nia.
 - auto.
Qed.
Definition coarsened_virtual_context factor original physical member:=
 {|context_launch:=original;context_block_coordinates:=context_block_coordinates physical;
 context_thread_coordinates:={|dim_x:=coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member;
 dim_y:=dim_y(context_thread_coordinates physical);dim_z:=dim_z(context_thread_coordinates physical)|}|}.
Definition coarsened_physical_context factor original virtual:=
 {|context_launch:=coarsened_launch factor original;context_block_coordinates:=context_block_coordinates virtual;
 context_thread_coordinates:={|dim_x:=dim_x(context_thread_coordinates virtual)/factor;
 dim_y:=dim_y(context_thread_coordinates virtual);dim_z:=dim_z(context_thread_coordinates virtual)|}|}.
Definition coarsened_context_member factor virtual:=dim_x(context_thread_coordinates virtual)mod factor.
Theorem coarsened_virtual_context_valid:forall limits factor original physical member,
 checked_coarsened_launch limits factor original->
 context_launch physical=coarsened_launch factor original->launch_context_valid limits physical->0<=member<factor->
 launch_context_valid limits(coarsened_virtual_context factor original physical member).
Proof.
 intros limits factor original physical member Checked Shape[_[_[Block Thread]]]Member.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 rewrite Shape in Block,Thread;destruct Thread as[Tx[Ty Tz]].
 pose proof(coarsened_virtual_thread_range factor(dim_x(launch_block(coarsened_launch factor original)))
 (dim_x(context_thread_coordinates physical))member ltac:(lia)Tx Member)as Range;rewrite<-Count in Range.
 unfold launch_context_valid;cbn[coarsened_virtual_context context_launch];split;[exact Limits|];split;[exact Old|];split.
 - exact Block.
 - unfold coordinates_in_bounds;cbn[coarsened_virtual_context context_thread_coordinates dim_x dim_y dim_z];
   cbn[coarsened_launch launch_block dim_x dim_y dim_z]in Ty,Tz;rewrite Y,Z;tauto.
Qed.
Theorem coarsened_physical_context_valid:forall limits factor original virtual,
 checked_coarsened_launch limits factor original->context_launch virtual=original->launch_context_valid limits virtual->
 launch_context_valid limits(coarsened_physical_context factor original virtual)/\0<=coarsened_context_member factor virtual<factor.
Proof.
 intros limits factor original virtual Checked Shape[_[_[Block Thread]]].
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 rewrite Shape in Block,Thread;destruct Thread as[Tx[Ty Tz]].
 assert(Physical:0<=dim_x(context_thread_coordinates virtual)/factor<dim_x(launch_block(coarsened_launch factor original))).
 { split;[apply Z.div_pos;lia|].
   apply Z.div_lt_upper_bound;[lia|nia]. }
 split.
 - unfold launch_context_valid;cbn[coarsened_physical_context context_launch];split;[exact Limits|];split;[exact New|];split;[exact Block|].
   unfold coordinates_in_bounds;cbn[coarsened_physical_context context_thread_coordinates dim_x dim_y dim_z coarsened_launch launch_block];rewrite Y in Ty;rewrite Z in Tz;tauto.
 - unfold coarsened_context_member;apply Z.mod_pos_bound;lia.
Qed.
Theorem coarsened_virtual_physical_context:forall factor original virtual,
 0<factor->context_launch virtual=original->
 coarsened_virtual_context factor original(coarsened_physical_context factor original virtual)(coarsened_context_member factor virtual)=virtual.
Proof.
 intros factor original[shape block[tx ty tz]]Factor Shape;cbn in Shape;subst shape.
 unfold coarsened_virtual_context,coarsened_physical_context,coarsened_context_member,coarsened_virtual_thread;
 cbn;unfold CoalescedBlockLayout.coalesced_word.
 pose proof(Z.div_mod tx factor ltac:(lia))as Equation.
 replace(tx/factor*factor+tx mod factor)with tx by lia;reflexivity.
Qed.
Theorem coarsened_physical_virtual_context:forall factor original physical member,
 0<factor->0<=member<factor->context_launch physical=coarsened_launch factor original->
 coarsened_physical_context factor original(coarsened_virtual_context factor original physical member)=physical/\
 coarsened_context_member factor(coarsened_virtual_context factor original physical member)=member.
Proof.
 intros factor original[shape block[tx ty tz]]member Factor Member Shape;cbn in Shape;subst shape.
 destruct(coarsened_thread_member_inverse factor tx member Factor Member)as[Thread Slot].
 unfold coarsened_physical_context,coarsened_virtual_context,coarsened_context_member;cbn;rewrite Thread,Slot;auto.
Qed.
Theorem coarsened_virtual_context_injective:forall factor original first first_member second second_member,
 0<factor->0<=first_member<factor->0<=second_member<factor->
 context_launch first=coarsened_launch factor original->context_launch second=coarsened_launch factor original->
 coarsened_virtual_context factor original first first_member=coarsened_virtual_context factor original second second_member->
 first=second/\first_member=second_member.
Proof.
 intros factor original first first_member second second_member Factor FirstMember SecondMember FirstShape SecondShape Equal.
 destruct(coarsened_physical_virtual_context factor original first first_member Factor FirstMember FirstShape)as[First FirstSlot].
 destruct(coarsened_physical_virtual_context factor original second second_member Factor SecondMember SecondShape)as[Second SecondSlot].
 rewrite Equal in First,FirstSlot;split;congruence.
Qed.
Theorem coarsened_virtual_context_keeps_block_owner:forall factor original physical member,
 context_launch physical=coarsened_launch factor original->
 context_block(physical_access_context(coarsened_virtual_context factor original physical member))=
 context_block(physical_access_context physical).
Proof.
 intros;unfold physical_access_context;cbn[coarsened_virtual_context context_block_coordinates context_launch];rewrite H;reflexivity.
Qed.
