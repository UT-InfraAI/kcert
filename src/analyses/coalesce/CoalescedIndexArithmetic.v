(** The coalescing coordinates use existing checked index instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import affine.UnsignedIntegerRanges memory.BoundedIndexArithmetic coalesce.CoalescedBlockLayout coalesce.CoalescedLaunch.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_index_binary_exact:forall iw code first second,
 (code=Add \/code=Mul \/code=DivU \/code=RemU)->
 ((code=DivU \/code=RemU)->0<second)->
 0<=first<scalar_half iw Index->0<=second<scalar_half iw Index->
 0<=unsigned_integer_binary_value code first second<scalar_half iw Index->
 eval_scalar iw(unsigned_index_binary_operation code)[Bits Index first;Bits Index second]=
 Returned(Bits Index(unsigned_integer_binary_value code first second)).
Proof.
 intros iw code first second Supported Positive First Second Result.
 assert(F:value_well_formed iw(Bits Index first))by(unfold value_well_formed;pose proof(index_half_below_modulus iw);lia).
 assert(S:value_well_formed iw(Bits Index second))by(unfold value_well_formed;pose proof(index_half_below_modulus iw);lia).
 assert(R:value_well_formed iw(Bits Index(unsigned_integer_binary_value code first second)))by
 (unfold value_well_formed;pose proof(index_half_below_modulus iw);lia).
 rewrite(unsigned_index_binary_eval _ _ _ _ Supported Positive F S);unfold make_bits.
 rewrite(normalize_bits_small _ _ _ R);reflexivity.
Qed.
Theorem coalesced_physical_index_ranges:forall limits groups original physical,
 checked_coalesced_launch limits groups original->
 context_launch physical=coalesced_launch groups original->launch_context_valid limits physical->
 0<groups<scalar_half(launch_index_width limits)Index /\
 0<=dim_x(context_thread_coordinates physical)<scalar_half(launch_index_width limits)Index /\
 0<=dim_x(context_block_coordinates physical)<scalar_half(launch_index_width limits)Index /\
 0<=dim_x(context_block_coordinates physical)*groups<scalar_half(launch_index_width limits)Index /\
 0<=dim_x(context_thread_coordinates physical)mod groups<scalar_half(launch_index_width limits)Index /\
 0<=coalesced_virtual_thread groups(dim_x(context_thread_coordinates physical))<scalar_half(launch_index_width limits)Index /\
 0<=coalesced_virtual_block groups(dim_x(context_block_coordinates physical))(dim_x(context_thread_coordinates physical))<scalar_half(launch_index_width limits)Index.
Proof.
 intros limits groups original physical Checked Shape Physical.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Positive[Grid[Y[Z New]]]]]].
 pose proof(coalesced_virtual_context_valid limits groups original physical Checked Shape Physical)as Virtual.
 pose proof(gpu_identity_value_range _ _ GpuThreadId AxisX Physical)as Thread.
 pose proof(gpu_identity_value_range _ _ GpuBlockId AxisX Physical)as Block.
 pose proof(gpu_identity_value_range _ _ GpuThreadId AxisX Virtual)as VirtualThread.
 pose proof(gpu_identity_value_range _ _ GpuBlockId AxisX Virtual)as VirtualBlock.
 pose proof(launch_dimensions_representable _ _ Limits New)as[_[BlockX _]].
 assert(Lanes:0<dim_x(launch_block original))by(destruct Old as[_[P _]];exact(proj1 P)).
 assert(Slot:0<=dim_x(context_thread_coordinates physical)mod groups<groups)by(apply Z.mod_pos_bound;exact Positive).
 change(0<=dim_x(context_thread_coordinates physical)<scalar_half(launch_index_width limits)Index)in Thread.
 change(0<=dim_x(context_block_coordinates physical)<scalar_half(launch_index_width limits)Index)in Block.
 change(0<=coalesced_virtual_thread groups(dim_x(context_thread_coordinates physical))<scalar_half(launch_index_width limits)Index)in VirtualThread.
 change(0<=coalesced_virtual_block groups(dim_x(context_block_coordinates physical))(dim_x(context_thread_coordinates physical))<scalar_half(launch_index_width limits)Index)in VirtualBlock.
 change(dim_x(launch_block original)*groups<scalar_half(launch_index_width limits)Index)in BlockX.
 unfold coalesced_virtual_block in VirtualBlock.
 repeat split;try tauto;nia.
Qed.
Theorem coalesced_coordinate_instructions_exact:forall limits groups original physical,
 checked_coalesced_launch limits groups original->
 context_launch physical=coalesced_launch groups original->launch_context_valid limits physical->
 let iw:=launch_index_width limits in
 let thread:=dim_x(context_thread_coordinates physical)in
 let block:=dim_x(context_block_coordinates physical)in
 eval_scalar iw(unsigned_index_binary_operation RemU)[Bits Index thread;Bits Index groups]=Returned(Bits Index(thread mod groups)) /\
 eval_scalar iw(unsigned_index_binary_operation DivU)[Bits Index thread;Bits Index groups]=Returned(Bits Index(coalesced_virtual_thread groups thread)) /\
 eval_scalar iw(unsigned_index_binary_operation Mul)[Bits Index block;Bits Index groups]=Returned(Bits Index(block*groups)) /\
 eval_scalar iw(unsigned_index_binary_operation Add)[Bits Index(block*groups);Bits Index(thread mod groups)]=Returned(Bits Index(coalesced_virtual_block groups block thread)).
Proof.
 intros limits groups original physical Checked Shape Physical;cbn zeta.
 destruct(coalesced_physical_index_ranges _ _ _ _ Checked Shape Physical)
 as[Groups[Thread[Block[Product[Slot[VirtualThread VirtualBlock]]]]]].
 unfold coalesced_virtual_thread,coalesced_virtual_block in *.
 repeat split;apply coalesced_index_binary_exact;cbn[unsigned_integer_binary_value];try tauto;try lia.
 all:intros[Impossible|Impossible];discriminate.
Qed.
