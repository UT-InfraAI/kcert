(** Sparse renaming must check nested syntax and preserve actual loop values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeTypes FloatingOps FloatingCompute StructuredIR ExecutionOutcome RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
Import ListNotations.
Open Scope nat_scope.
Definition support:=seq 0 9.
Definition renamed_id id:=100+id.
Definition index_add:scalar_operation:={|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition source_body:=RegionDo(ScalarInstruction 7 index_add[4;3])(RegionEnd YieldExit[7]).
Definition target_body:=RegionDo(ScalarInstruction 107 index_add[104;103])(RegionEnd YieldExit[107]).
Definition source:=RegionDo(ForInstruction 0 1 2 3[4][5][6][ScalarType Index]source_body)(RegionEnd YieldExit[6]).
Definition target:=RegionDo(ForInstruction 100 101 102 103[104][105][106][ScalarType Index]target_body)(RegionEnd YieldExit[106]).
Example nested_rename_is_checked:
 match certify_scoped_structured_region support renamed_id source target with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_target_identity_is_rejected:scoped_injectiveb support(fun _=>100)=false.
Proof. vm_compute;reflexivity. Qed.
Definition wrong_target:=RegionDo(ForInstruction 100 101 102 103[104][105][106][ScalarType Index]
 (RegionDo(ScalarInstruction 107 index_add[103;103])(RegionEnd YieldExit[107])))(RegionEnd YieldExit[106]).
Example changed_nested_operand_is_rejected:
 match certify_scoped_structured_region support renamed_id source wrong_target with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example omitted_local_identity_is_rejected:
 match certify_scoped_structured_region[0;1;2;3;4;5;6]renamed_id source target with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition floating_source:=RegionDo(FloatingInstruction 7(FloatFMA Binary32 NearestEven)[4;5;6])(RegionEnd YieldExit[7]).
Definition floating_target:=RegionDo(FloatingInstruction 107(FloatFMA Binary32 NearestEven)[104;105;106])(RegionEnd YieldExit[107]).
Definition changed_float_target:=RegionDo(FloatingInstruction 107(FloatFMA Binary32 NearestEven)[105;104;106])(RegionEnd YieldExit[107]).
Example fma_order_is_retained:
 match certify_scoped_structured_region support renamed_id floating_source floating_target with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example reordered_fma_operands_are_rejected:
 match certify_scoped_structured_region support renamed_id floating_source changed_float_target with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition context:=LogicalContext{|context_block:=0%N;context_thread:=0%N|}.
Definition first:runtime_environment:=fun id=>match id with
 |0=>Some(ScalarBinding(Bits Index 0))|1=>Some(ScalarBinding(Bits Index 4))
 |2=>Some(ScalarBinding(Bits Index 1))|5=>Some(ScalarBinding(Bits Index 0))
 |99=>Some(ScalarBinding(Bits Index 12345))|_=>None end.
Definition second:runtime_environment:=fun id=>if Nat.leb 100 id then first(id-100)else None.
Lemma sparse_environments_agree:scoped_renamed_environment(fun id=>In id support)renamed_id first second.
Proof.
 intros id Included;apply in_seq in Included;unfold second,renamed_id.
 replace(100<=?100+id)with true by(symmetry;apply Nat.leb_le;lia).
 replace(100+id-100)with id by lia;reflexivity.
Qed.
Example absent_other_carry_is_allowed:first 99<>second 99.
Proof. vm_compute;discriminate. Qed.
Lemma actual_source_result:
 eval_region_in_context 30 Index64 cfg context YieldExit[ScalarType Index]source first(fun _=>None)=
 Returned([ScalarBinding(Bits Index 6)],fun _=>None).
Proof. vm_compute;reflexivity. Qed.
Example actual_renamed_loop_preserves_value_and_memory:
 eval_region_in_context 30 Index64 cfg context YieldExit[ScalarType Index]target second(fun _=>None)=
 Returned([ScalarBinding(Bits Index 6)],fun _=>None).
Proof.
 eapply scoped_structured_region_execution with(scope:=fun id=>In id support)(rename:=renamed_id)(body:=source)(first:=first).
 - reflexivity.
 - apply scoped_injectiveb_sound;vm_compute;reflexivity.
 - exact sparse_environments_agree.
 - exact(match certify_scoped_structured_region support renamed_id source target as result return
    (match result with Some _=>True|None=>False end)->scoped_structured_region(fun id=>In id support)renamed_id source target
    with Some proof=>fun _=>proof|None=>fun impossible=>False_rect _ impossible end I).
 - exact actual_source_result.
Qed.
Print Assumptions scoped_structured_region_execution.
Print Assumptions certify_scoped_structured_region.
