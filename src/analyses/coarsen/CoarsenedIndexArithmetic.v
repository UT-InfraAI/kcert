(** Virtual coordinates use existing exact index multiplication and addition. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import scheduling.ParticipantCoarseningCounts coarsen.CoarsenedLaunch coalesce.CoalescedIndexArithmetic memory.BoundedIndexArithmetic affine.UnsignedIntegerRanges.
Import ListNotations.
Open Scope Z_scope.
Theorem coarsened_physical_index_ranges:forall limits factor original physical member,
 checked_coarsened_launch limits factor original->
 context_launch physical=coarsened_launch factor original->launch_context_valid limits physical->0<=member<factor->
 let half:=scalar_half(launch_index_width limits)Index in
 0<factor<half/\0<=member<half/\
 0<=dim_x(context_thread_coordinates physical)<half/\
 0<=dim_x(context_thread_coordinates physical)*factor<half/\
 0<=coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member<half.
Proof.
 intros limits factor original physical member Checked Shape Physical Member;cbn zeta.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 pose proof(coarsened_virtual_context_valid limits factor original physical member Checked Shape Physical Member)as Virtual.
 pose proof(gpu_identity_value_range _ _ GpuThreadId AxisX Physical)as Thread.
 pose proof(gpu_identity_value_range _ _ GpuThreadId AxisX Virtual)as VirtualThread.
 pose proof(launch_dimensions_representable _ _ Limits Old)as[_[OldX _]].
 assert(PhysicalPositive:0<dim_x(launch_block(coarsened_launch factor original)))by(destruct New as[_[P _]];exact(proj1 P)).
 change(0<=dim_x(context_thread_coordinates physical)<scalar_half(launch_index_width limits)Index)in Thread.
 change(0<=coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member<scalar_half(launch_index_width limits)Index)in VirtualThread.
 unfold coarsened_virtual_thread,CoalescedBlockLayout.coalesced_word in *;repeat split;try tauto;nia.
Qed.
Theorem coarsened_coordinate_instructions_exact:forall limits factor original physical member,
 checked_coarsened_launch limits factor original->
 context_launch physical=coarsened_launch factor original->launch_context_valid limits physical->0<=member<factor->
 let iw:=launch_index_width limits in let thread:=dim_x(context_thread_coordinates physical)in
 eval_scalar iw(unsigned_index_binary_operation Mul)[Bits Index thread;Bits Index factor]=Returned(Bits Index(thread*factor))/\
 eval_scalar iw(unsigned_index_binary_operation Add)[Bits Index(thread*factor);Bits Index member]=
 Returned(Bits Index(coarsened_virtual_thread factor thread member)).
Proof.
 intros limits factor original physical member Checked Shape Physical Member;cbn zeta.
 destruct(coarsened_physical_index_ranges _ _ _ _ _ Checked Shape Physical Member)as[Factor[Slot[Thread[Product Virtual]]]].
 unfold coarsened_virtual_thread,CoalescedBlockLayout.coalesced_word in *.
 split;apply coalesced_index_binary_exact;cbn[unsigned_integer_binary_value];try tauto;try lia;
 intros[Impossible|Impossible];discriminate.
Qed.
Theorem coarsened_unchanged_identity_value:forall factor original physical member kind axis,
 context_launch physical=coarsened_launch factor original->
 dim_y(launch_block original)=1->dim_z(launch_block original)=1->
 (axis<>AxisX\/(kind<>GpuThreadId/\kind<>GpuBlockDim))->
 gpu_identity_value(coarsened_virtual_context factor original physical member)kind axis=gpu_identity_value physical kind axis.
Proof.
 intros factor original physical member kind axis Shape Y Z Unchanged.
 unfold gpu_identity_value;destruct kind,axis;cbn[axis_component coarsened_virtual_context context_launch context_block_coordinates context_thread_coordinates];
 try reflexivity;try solve[destruct Unchanged as[Axis|[Kind Dimension]];contradiction].
 all:rewrite Shape;cbn[coarsened_launch launch_grid launch_block dim_x dim_y dim_z];assumption||reflexivity.
Qed.
