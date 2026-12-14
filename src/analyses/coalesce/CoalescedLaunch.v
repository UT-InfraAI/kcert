(** Checked launch coordinates for merging adjacent virtual workgroups.
    The checker uses launch contracts and constant-size arithmetic. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout.
Open Scope Z_scope.
Definition coalesced_launch groups original :=
 {|launch_grid:={|dim_x:=dim_x(launch_grid original)/groups;
                  dim_y:=dim_y(launch_grid original);dim_z:=dim_z(launch_grid original)|};
   launch_block:={|dim_x:=dim_x(launch_block original)*groups;dim_y:=1;dim_z:=1|}|}.
Definition coalesced_launch_check limits groups original :=
 launch_limits_check limits && launch_validb limits original && (0<?groups) &&
 (dim_x(launch_grid original) mod groups=?0) &&
 (dim_y(launch_block original)=?1) && (dim_z(launch_block original)=?1) &&
 launch_validb limits(coalesced_launch groups original).
Record checked_coalesced_launch limits groups original := {
 coalesced_launch_checked:coalesced_launch_check limits groups original=true
}.
Definition certify_coalesced_launch limits groups original:option(checked_coalesced_launch limits groups original).
Proof.
 destruct(coalesced_launch_check limits groups original)eqn:Checked;
 [exact(Some{|coalesced_launch_checked:=Checked|})|exact None].
Defined.
Theorem coalesced_launch_facts:forall limits groups original,
 checked_coalesced_launch limits groups original ->
 launch_limits_well_formed limits /\launch_valid limits original /\0<groups /\
 dim_x(launch_grid original)=dim_x(launch_grid(coalesced_launch groups original))*groups /\
 dim_y(launch_block original)=1 /\dim_z(launch_block original)=1 /\
 launch_valid limits(coalesced_launch groups original).
Proof.
 intros limits groups original[Checked];unfold coalesced_launch_check in Checked.
 repeat rewrite andb_true_iff in Checked.
 destruct Checked as[[[[[[Limits Old]Positive]Divisible]Y]Z]New].
 apply launch_limits_check_spec in Limits;apply launch_validb_spec in Old,New.
 apply Z.ltb_lt in Positive;apply Z.eqb_eq in Divisible,Y,Z.
 split;[exact Limits|];split;[exact Old|];split;[exact Positive|];split.
 - cbn[coalesced_launch launch_grid launch_block dim_x dim_y dim_z];pose proof(Z.div_mod(dim_x(launch_grid original))groups ltac:(lia));nia.
 - auto.
Qed.
Definition coalesced_virtual_context groups original physical :=
 {|context_launch:=original;
   context_block_coordinates:={|dim_x:=coalesced_virtual_block groups
     (dim_x(context_block_coordinates physical))(dim_x(context_thread_coordinates physical));
     dim_y:=dim_y(context_block_coordinates physical);dim_z:=dim_z(context_block_coordinates physical)|};
   context_thread_coordinates:={|dim_x:=coalesced_virtual_thread groups(dim_x(context_thread_coordinates physical));
     dim_y:=dim_y(context_thread_coordinates physical);dim_z:=dim_z(context_thread_coordinates physical)|}|}.
Definition coalesced_physical_context groups original virtual :=
 {|context_launch:=coalesced_launch groups original;
   context_block_coordinates:={|dim_x:=coalesced_physical_block groups(dim_x(context_block_coordinates virtual));
     dim_y:=dim_y(context_block_coordinates virtual);dim_z:=dim_z(context_block_coordinates virtual)|};
   context_thread_coordinates:={|dim_x:=coalesced_physical_thread groups
     (dim_x(context_block_coordinates virtual))(dim_x(context_thread_coordinates virtual));
     dim_y:=dim_y(context_thread_coordinates virtual);dim_z:=dim_z(context_thread_coordinates virtual)|}|}.
Theorem coalesced_virtual_context_valid:forall limits groups original physical,
 checked_coalesced_launch limits groups original ->
 context_launch physical=coalesced_launch groups original ->launch_context_valid limits physical ->
 launch_context_valid limits(coalesced_virtual_context groups original physical).
Proof.
 intros limits groups original physical Checked Shape[_[_[Block Thread]]].
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Groups[Grid[Y[Z New]]]]]].
 rewrite Shape in Block,Thread.
 destruct Block as[Bx[By Bz]];destruct Thread as[Tx[Ty Tz]].
 pose proof(virtual_coordinates_in_range groups(dim_x(launch_block original))
   (dim_x(launch_grid(coalesced_launch groups original))))as Range.
 specialize(Range(dim_x(context_block_coordinates physical))(dim_x(context_thread_coordinates physical))Groups).
 assert(Lanes:0<dim_x(launch_block original))by(destruct Old as[_[P _]];exact(proj1 P)).
 specialize(Range Lanes Bx Tx);destruct Range as[VirtualBlock VirtualThread].
 rewrite <-Grid in VirtualBlock.
 unfold launch_context_valid;cbn[coalesced_virtual_context context_launch context_block_coordinates context_thread_coordinates].
 split;[exact Limits|];split;[exact Old|];split;unfold coordinates_in_bounds;cbn[coalesced_virtual_context context_launch context_block_coordinates context_thread_coordinates];
 repeat split;try tauto;cbn[coalesced_launch launch_grid launch_block dim_x dim_y dim_z]in *;lia.
Qed.
Theorem coalesced_physical_context_valid:forall limits groups original virtual,
 checked_coalesced_launch limits groups original ->context_launch virtual=original ->
 launch_context_valid limits virtual ->
 launch_context_valid limits(coalesced_physical_context groups original virtual).
Proof.
 intros limits groups original virtual Checked Shape[_[_[Block Thread]]].
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Groups[Grid[Y[Z New]]]]]].
 rewrite Shape in Block,Thread.
 destruct Block as[Bx[By Bz]];destruct Thread as[Tx[Ty Tz]].
 assert(Lanes:0<dim_x(launch_block original))by(destruct Old as[_[P _]];exact(proj1 P)).
 rewrite Grid in Bx.
 destruct(physical_coordinates_in_range groups(dim_x(launch_block original))
  (dim_x(launch_grid(coalesced_launch groups original)))
  (dim_x(context_block_coordinates virtual))(dim_x(context_thread_coordinates virtual))Groups Lanes Bx Tx)
  as[PhysicalBlock PhysicalThread].
 unfold launch_context_valid;cbn[coalesced_physical_context context_launch context_block_coordinates context_thread_coordinates].
 split;[exact Limits|];split;[exact New|];split;unfold coordinates_in_bounds;cbn[coalesced_physical_context context_launch context_block_coordinates context_thread_coordinates];
 repeat split;try tauto;cbn[coalesced_launch launch_grid launch_block dim_x dim_y dim_z]in *;lia.
Qed.
Theorem coalesced_virtual_physical_context:forall groups original virtual,
 0<groups->context_launch virtual=original ->
 coalesced_virtual_context groups original(coalesced_physical_context groups original virtual)=virtual.
Proof.
 intros groups original[shape[bx by_ bz][tx ty tz]]Positive Shape;cbn in Shape;subst shape.
 destruct(virtual_physical_inverse groups bx tx Positive)as[Block Thread].
 unfold coalesced_virtual_context,coalesced_physical_context;cbn;rewrite Block,Thread;reflexivity.
Qed.
Theorem coalesced_physical_virtual_context:forall groups original physical,
 0<groups->context_launch physical=coalesced_launch groups original ->
 coalesced_physical_context groups original(coalesced_virtual_context groups original physical)=physical.
Proof.
 intros groups original[shape[bx by_ bz][tx ty tz]]Positive Shape;cbn in Shape;subst shape.
 destruct(physical_virtual_inverse groups bx tx Positive)as[Block Thread].
 unfold coalesced_virtual_context,coalesced_physical_context;cbn;rewrite Block,Thread;reflexivity.
Qed.
Theorem coalesced_virtual_context_injective:forall limits groups original first second,
 checked_coalesced_launch limits groups original ->
 context_launch first=coalesced_launch groups original ->context_launch second=coalesced_launch groups original ->
 coalesced_virtual_context groups original first=coalesced_virtual_context groups original second ->first=second.
Proof.
 intros limits groups original first second Checked First Second Equal.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[_[Positive _]]].
 pose proof(coalesced_physical_virtual_context groups original first Positive First)as A.
 pose proof(coalesced_physical_virtual_context groups original second Positive Second)as B.
 rewrite Equal in A;congruence.
Qed.
Theorem coalesced_participant_count:forall limits groups original,
 checked_coalesced_launch limits groups original ->
 dimensions_volume(launch_grid(coalesced_launch groups original))*
 dimensions_volume(launch_block(coalesced_launch groups original))=
 dimensions_volume(launch_grid original)*dimensions_volume(launch_block original).
Proof.
 intros limits groups original Checked.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[_[_[Grid[Y[Z _]]]]]].
 unfold dimensions_volume;cbn[coalesced_launch launch_grid launch_block dim_x dim_y dim_z];rewrite Y,Z;cbn[coalesced_launch launch_grid launch_block dim_x dim_y dim_z]in Grid;nia.
Qed.
Theorem coalesced_virtual_query:forall groups original physical kind axis,
 gpu_identity_value(coalesced_virtual_context groups original physical)kind axis=
 match kind,axis with
 |GpuThreadId,AxisX=>dim_x(context_thread_coordinates physical)/groups
 |GpuBlockId,AxisX=>dim_x(context_block_coordinates physical)*groups+dim_x(context_thread_coordinates physical)mod groups
 |GpuBlockDim,_=>axis_component axis(launch_block original)
 |GpuGridDim,_=>axis_component axis(launch_grid original)
 |GpuThreadId,_=>axis_component axis(context_thread_coordinates physical)
 |GpuBlockId,_=>axis_component axis(context_block_coordinates physical)
 end.
Proof. intros;destruct kind,axis;reflexivity. Qed.
