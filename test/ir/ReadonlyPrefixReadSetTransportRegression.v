(** Readonly prefixes admit fresh speculative bindings and stable input bytes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute
  StructuredIR RuntimeMemory ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext
  AccessEvents AddressBinding ReferenceVisibility.
From Kcert.Analyses Require Import prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition readset_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition readset_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition readset_view : memref_descriptor := {|view_allocation:=0;view_element:=Store16;
  view_space:=GlobalSpace;view_offset:=0;view_extents:=[];view_strides:=[]|}.
Definition readset_cells offset := if Z.eqb offset 1 then Some 60 else Some 0.
Definition readset_allocation : byte_allocation := {|allocation_domain:=GlobalDomain;
  allocation_base:=4096;allocation_size:=16;allocation_live:=true;
  allocation_readable:=true;allocation_writable:=true;allocation_cells:=readset_cells|}.
Definition readset_memory : byte_memory := fun id=>if Nat.eqb id 0 then Some readset_allocation else None.
Definition readset_target_cells offset := if Z.leb 8 offset then Some 89 else readset_cells offset.
Definition readset_target_memory : byte_memory := fun id=>if Nat.eqb id 0 then
  Some (with_cells readset_allocation readset_target_cells) else None.
Definition readset_bad_memory : byte_memory := fun id=>if Nat.eqb id 0 then
  Some (with_cells readset_allocation (fun _=>Some 0)) else None.
Definition readset_source_carry := FloatingBinding(FloatBits Binary32 2147483648).
Definition readset_changed_carry := FloatingBinding(FloatBits Binary16 15360).
Definition readset_source_environment : runtime_environment := fun id=>match id with
  | 0%nat=>Some readset_source_carry
  | 1%nat=>Some(FloatingMemrefBinding Binary16 readset_view)
  | _=>None end.
Definition readset_candidate_environment : runtime_environment := fun id=>match id with
  | 0%nat=>Some readset_changed_carry
  | 90%nat=>Some(ScalarBinding(Bits (Integer W1) 1))
  | 91%nat=>Some(FloatingBinding(FloatBits Binary32 1124073472))
  | 92%nat=>Some(FloatingBinding(FloatBits Binary32 3271557120))
  | _=>readset_source_environment id end.
Definition readset_constant ty bits : scalar_operation := {|scalar_instruction:=Constant bits;
  scalar_operands:=[];scalar_result:=ty;scalar_properties:=[]|}.
Definition readset_add := {|scalar_instruction:=Binary Add;
  scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition readset_prefix := [ScalarInstruction 2 (readset_constant Index 0) [];
  LoadInstruction 3 1 [];
  FloatingInstruction 4 (FloatConstant Binary16 16384) [];
  FloatingInstruction 5 (FloatBinary Binary16 NearestEven ComputeMultiply) [3%nat;4%nat];
  ScalarInstruction 6 (readset_constant (Integer W32) 7) [];
  ScalarInstruction 7 readset_add [6%nat;6%nat]].
Definition readset_observations env memory := bind_execution
  (eval_instruction_prefix 7 Index64 readset_cfg readset_context readset_prefix env memory)
  (fun '(remaining,(local,_))=>Returned(remaining,[local 3%nat;local 5%nat;local 7%nat;
    local 0%nat;local 90%nat;local 91%nat;local 92%nat])).
Example readset_prefix_checked : readonly_prefix_checkb readset_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example readset_required_free_ids : readonly_prefix_required_ids readset_prefix [3%nat;5%nat]=[1%nat].
Proof. vm_compute;reflexivity. Qed.
Example readset_required_order_reversed : readonly_prefix_required_ids readset_prefix [5%nat;3%nat]=[1%nat].
Proof. vm_compute;reflexivity. Qed.
Example readset_agreement_despite_new_bindings : environments_agree_on
  (readonly_prefix_required_ids readset_prefix [3%nat;5%nat]) readset_source_environment readset_candidate_environment.
Proof. rewrite readset_required_free_ids;intros id [<-|[]];reflexivity. Qed.
Example readset_fresh_original_results : prefix_results_fresh readset_prefix readset_candidate_environment.
Proof.
  intros id Hin;change (In id [2%nat;3%nat;4%nat;5%nat;6%nat;7%nat]) in Hin.
  repeat (destruct Hin as [<-|Hin];[reflexivity|]);contradiction.
Qed.
Example readset_source_order : readset_observations readset_source_environment readset_memory=
  Returned(1%nat,[Some(FloatingBinding(FloatBits Binary16 15360));
    Some(FloatingBinding(FloatBits Binary16 16384));Some(ScalarBinding(Bits(Integer W32)14));
    Some readset_source_carry;None;None;None]).
Proof. vm_compute;reflexivity. Qed.
Example readset_candidate_fresh_carries : readset_observations readset_candidate_environment readset_target_memory=
  Returned(1%nat,[Some(FloatingBinding(FloatBits Binary16 15360));
    Some(FloatingBinding(FloatBits Binary16 16384));Some(ScalarBinding(Bits(Integer W32)14));
    Some readset_changed_carry;Some(ScalarBinding(Bits(Integer W1)1));
    Some(FloatingBinding(FloatBits Binary32 1124073472));Some(FloatingBinding(FloatBits Binary32 3271557120))]).
Proof. vm_compute;reflexivity. Qed.
Example readset_same_allocation_changed_output : readset_memory 0%nat<>readset_target_memory 0%nat.
Proof.
  intro Equal;apply (f_equal (fun allocation=>option_map(fun a=>allocation_cells a 8)allocation)) in Equal.
  vm_compute in Equal;discriminate.
Qed.
Example readset_output_headers_preserved : memory_headers_equal readset_memory readset_target_memory.
Proof. intros id;unfold readset_memory,readset_target_memory;destruct(Nat.eqb id 0);reflexivity. Qed.
Example readset_output_cells_preserve_input_range : read_range_cells_agree readset_cells readset_target_cells 0 2.
Proof.
  intros i Hin;assert (i=0%nat \/ i=1%nat) by lia;destruct H as [-> | ->];reflexivity.
Qed.
Example readset_output_cells_preserve_actual_load : read_bytes readset_cells 0 2=
  read_bytes readset_target_cells 0 2.
Proof. apply read_bytes_read_range_agree,readset_output_cells_preserve_input_range. Qed.

Lemma readset_rank_zero_event_offset : forall args value event,
  traced_runtime_memref_load Index64 readset_cfg (execution_access_context readset_context)
    readset_memory (FloatingMemrefBinding Binary16 readset_view) args=Returned(value,event) ->
  event_allocation event=0%nat /\ event_offset event=0 /\ event_width event=Store16.
Proof.
  intros args value event Recorded.
  destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Recorded) as [view [container [Layout [Read Value]]]].
  cbn in Layout;inversion Layout;subst view.
  destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Read) as [_ [_ [_ [Allocation [Width [_ Resolve]]]]]].
  cbn in Allocation,Width;split;[exact Allocation|]. split;[|exact Width].
  unfold resolve_memref_access in Resolve.
  destruct(decode_indices Index64 args) as [indices|]  eqn:Indices;[|discriminate].
  destruct indices as [|index following];[|discriminate].
  vm_compute in Resolve;injection Resolve as Offset;symmetry;exact Offset.
Qed.
Lemma readset_changed_output_read_frame : prefix_recorded_read_cells_agree Index64 readset_cfg
  (execution_access_context readset_context) readset_prefix readset_source_environment readset_memory readset_target_memory.
Proof.
  intros id binding args value event Hin Known Recorded.
  change(In id [1%nat]) in Hin;destruct Hin as [<-|[]].
  cbn in Known;inversion Known;subst binding.
  destruct(readset_rank_zero_event_offset _ _ _ Recorded) as [Allocation [Offset Width]].
  exists readset_allocation,(with_cells readset_allocation readset_target_cells).
  rewrite Allocation,Offset,Width;split;[reflexivity|]. split;[reflexivity|].
  exact readset_output_cells_preserve_input_range.
Qed.
Example readset_full_ordered_transport : forall remaining local final lhs rhs,
  eval_instruction_prefix 7 Index64 readset_cfg readset_context readset_prefix readset_source_environment readset_memory=
    Returned(remaining,(local,final)) -> local 3%nat=Some lhs ->local 5%nat=Some rhs ->
  final=readset_memory /\ exists after,
    eval_instruction_prefix 7 Index64 readset_cfg readset_context readset_prefix readset_candidate_environment readset_target_memory=
      Returned(remaining,(after,readset_target_memory)) /\
    after 3%nat=Some lhs /\after 5%nat=Some rhs /\
    (forall id value,readset_candidate_environment id=Some value ->after id=Some value).
Proof.
  intros remaining local final lhs rhs Execute Lhs Rhs.
  eapply checked_readonly_prefix_ordered_operands;
    [exact readset_prefix_checked|exact readset_agreement_despite_new_bindings|
      exact readset_fresh_original_results|exact readset_output_headers_preserved|
      apply prefix_load_memory_from_recorded_cells;exact readset_changed_output_read_frame|
      exact Execute|exact Lhs|exact Rhs].
Qed.
Example readset_overlapping_changed_bytes_refused :
  ~read_range_cells_agree readset_cells (fun _=>Some 0) 0 2.
Proof. intro Agree;specialize(Agree 1%nat ltac:(lia));vm_compute in Agree;discriminate. Qed.
Example readset_overlap_changes_actual_operand : bind_execution
  (eval_instruction_prefix 7 Index64 readset_cfg readset_context readset_prefix readset_candidate_environment readset_bad_memory)
  (fun '(remaining,(local,_))=>Returned (local 3%nat))=Returned(Some(FloatingBinding(FloatBits Binary16 0))).
Proof. vm_compute;reflexivity. Qed.
Example readset_duplicate_source_result_refused : readonly_prefix_checkb
  [ScalarInstruction 2 (readset_constant Index 0) [];ScalarInstruction 2(readset_constant Index 1)[]]=false.
Proof. vm_compute;reflexivity. Qed.
Example readset_view_result_collision_refused : readonly_prefix_checkb
  [ScalarInstruction 1(readset_constant Index 0)[];LoadInstruction 3 1[]]=false.
Proof. vm_compute;reflexivity. Qed.
Example readset_store_refused : readonly_prefix_checkb [StoreInstruction 1 3 []]=false.
Proof. vm_compute;reflexivity. Qed.
Example readset_branch_refused : readonly_prefix_checkb
  [IfInstruction 90 [5%nat] [FloatingType Binary16] (RegionEnd YieldExit [3%nat]) (RegionEnd YieldExit [4%nat])]=false.
Proof. vm_compute;reflexivity. Qed.
Example readset_carry_dependency_is_visible : In 0%nat (readonly_prefix_required_ids
  [FloatingInstruction 3(FloatTruncate NearestEven)[0%nat]] [3%nat]).
Proof. vm_compute;auto. Qed.
Example readset_changed_live_carry_cannot_agree : ~environments_agree_on
  (readonly_prefix_required_ids [FloatingInstruction 3(FloatTruncate NearestEven)[0%nat]] [3%nat])
  readset_source_environment readset_candidate_environment.
Proof. intro Agree;specialize(Agree 0%nat readset_carry_dependency_is_visible);vm_compute in Agree;discriminate. Qed.
Definition readset_occupied_candidate : runtime_environment := fun id=>if Nat.eqb id 2 then
  Some(ScalarBinding(Bits Index 9))else readset_candidate_environment id.
Example readset_fresh_binding_collision_refused : ~prefix_results_fresh readset_prefix readset_occupied_candidate.
Proof. intro Fresh;specialize(Fresh 2%nat ltac:(cbn;auto));vm_compute in Fresh;discriminate. Qed.
Example readset_fresh_binding_collision_fails : readset_observations readset_occupied_candidate readset_memory=
  Unsupported "SSA identifier already bound".
Proof. vm_compute;reflexivity. Qed.
Example readset_empty_prefix : forall fuel,
  eval_instruction_prefix fuel Index64 readset_cfg readset_context [] readset_candidate_environment readset_target_memory=
    Returned(fuel,(readset_candidate_environment,readset_target_memory)).
Proof. intros;reflexivity. Qed.
Example readset_exhaustion_preserved : forall environment memory,
  eval_instruction_prefix 0 Index64 readset_cfg readset_context readset_prefix environment memory=Exhausted.
Proof. intros;reflexivity. Qed.

Definition readset_base_candidate : runtime_environment := fun id=>if Nat.eqb id 0 then
  Some readset_changed_carry else readset_source_environment id.
Example readset_checked_fresh_guard_extension : forall expanded,
  bind_runtime_values readset_base_candidate [90%nat;91%nat;92%nat]
    [ScalarBinding(Bits(Integer W1)1);FloatingBinding(FloatBits Binary32 1124073472);
     FloatingBinding(FloatBits Binary32 3271557120)]=Returned expanded ->
  environments_agree_on (readonly_prefix_required_ids readset_prefix [3%nat;5%nat])
    readset_source_environment expanded /\prefix_results_fresh readset_prefix expanded.
Proof.
  intros expanded Added;eapply readonly_prefix_fresh_additions;[| | | |exact Added].
  - rewrite readset_required_free_ids;intros id [<-|[]];reflexivity.
  - intros id Hin;change(In id [2%nat;3%nat;4%nat;5%nat;6%nat;7%nat])in Hin.
    repeat(destruct Hin as [<-|Hin];[reflexivity|]);contradiction.
  - rewrite readset_required_free_ids;intros id [<-|[]];cbn;intuition congruence.
  - intros id Hin;change(In id [2%nat;3%nat;4%nat;5%nat;6%nat;7%nat])in Hin.
    repeat(destruct Hin as [<-|Hin];[cbn;intuition congruence|]);contradiction.
Qed.

Definition readset_raw_half_memory raw : byte_memory := fun id=>if Nat.eqb id 0 then
  Some(with_cells readset_allocation(fun offset=>if Z.eqb offset 0 then Some(raw mod 256)
    else if Z.eqb offset 1 then Some(raw/256) else Some 0))else None.
Definition readset_pair_observation memory := bind_execution
  (eval_instruction_prefix 7 Index64 readset_cfg readset_context readset_prefix readset_candidate_environment memory)
  (fun '(remaining,(local,_))=>Returned(remaining,[local 3%nat;local 5%nat])).
Example readset_nonfinite_source_operand_keeps_bits : readset_pair_observation(readset_raw_half_memory 32257)=
  Returned(1%nat,[Some(FloatingBinding(FloatBits Binary16 32257));Some(FloatingBinding(FloatBits Binary16 32256))]).
Proof. vm_compute;reflexivity. Qed.
Example readset_infinite_source_operand : readset_pair_observation(readset_raw_half_memory 31744)=
  Returned(1%nat,[Some(FloatingBinding(FloatBits Binary16 31744));Some(FloatingBinding(FloatBits Binary16 31744))]).
Proof. vm_compute;reflexivity. Qed.
Example readset_subnormal_source_operand : readset_pair_observation(readset_raw_half_memory 1)=
  Returned(1%nat,[Some(FloatingBinding(FloatBits Binary16 1));Some(FloatingBinding(FloatBits Binary16 2))]).
Proof. vm_compute;reflexivity. Qed.
Example readset_negative_zero_source_operand : readset_pair_observation(readset_raw_half_memory 32768)=
  Returned(1%nat,[Some(FloatingBinding(FloatBits Binary16 32768));Some(FloatingBinding(FloatBits Binary16 32768))]).
Proof. vm_compute;reflexivity. Qed.
