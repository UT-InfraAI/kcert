From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref FiniteMemory KernelArguments MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import base.ContractArguments execution.IterationControl readonly.ReadonlyPrefixReadSetTransport memory.NumericalOutputStore memory.RankOneAccess.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots.
From Kcert.Analyses Require Import memory.DirectParameterReadFraming.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Domains.halfdot Require Import PairedRectangularOutputLoop.
From Kcert.Domains.halfdot Require Import ProcessedOutputReadFraming.
Import ListNotations.
Open Scope Z_scope.

Definition paired_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition paired_context:access_context:={|context_block:=0;context_thread:=0|}.
Definition paired_output_allocation:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=32;
 allocation_live:=true;allocation_readable:=false;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition paired_input_allocation:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=8192;allocation_size:=32;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _=>Some 0|}.
Definition paired_entries:=
 [{|entry_identity:=0;entry_allocation:=paired_output_allocation;entry_virtual_base:=4096|};
 {|entry_identity:=1;entry_allocation:=paired_input_allocation;entry_virtual_base:=8192|}].
Definition paired_memory:=listed_memory paired_entries.
Definition paired_view allocation:memref_descriptor:={|view_allocation:=allocation;view_element:=Store16;view_space:=GlobalSpace;
 view_offset:=0;view_extents:=[16];view_strides:=[1]|}.
Definition paired_parameters:= [(10%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 16));
 (11%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 16))].
Definition paired_values:=[FloatingMemrefBinding Binary16(paired_view 1);FloatingMemrefBinding Binary16(paired_view 0)].
Definition paired_schema:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=[(0%nat,1%nat)]|}.
Definition paired_env:runtime_environment:=fun id=>if Nat.eqb id 10 then Some(FloatingMemrefBinding Binary16(paired_view 1))
 else if Nat.eqb id 11 then Some(FloatingMemrefBinding Binary16(paired_view 0))
 else if Nat.eqb id 13 then Some(ScalarBinding(Bits Index 0))else None.
Definition paired_prefix:=[LoadInstruction 12 10[13%nat]].

Example checked_contract_with_undefined_outputs:
 input_contract_valid Index64 paired_cfg(map snd paired_parameters)paired_schema paired_values paired_entries.
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Lemma paired_parameter_environment:parameter_environment paired_parameters paired_values paired_env.
Proof.
 intros position id ty Known;destruct position as[|position].
 - cbn in Known;inversion Known;subst;exists(FloatingMemrefBinding Binary16(paired_view 1));split;reflexivity.
 - destruct position as[|position].
   + cbn in Known;inversion Known;subst;exists(FloatingMemrefBinding Binary16(paired_view 0));split;reflexivity.
   + destruct position;discriminate Known.
Qed.
Example checked_direct_read_separation:
 direct_parameter_reads_separatedb paired_parameters paired_schema 1 paired_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example output_parameter_read_rejected:
 direct_parameter_reads_separatedb paired_parameters paired_schema 1[LoadInstruction 12 11[13%nat]]=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_separation_rejected:
 direct_parameter_reads_separatedb paired_parameters
 {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}1 paired_prefix=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_view_rejected:
 direct_parameter_reads_separatedb paired_parameters paired_schema 1[LoadInstruction 12 99[13%nat]]=false.
Proof. vm_compute;reflexivity. Qed.
Example original_output_is_undefined:floating_slot_value LittleEndian paired_memory(ordered_output_slot Binary16 0 0 0)=None.
Proof. vm_compute;reflexivity. Qed.

Definition paired_after raw:=floating_write_memory LittleEndian paired_memory 0 paired_output_allocation 0 Binary16 raw.
Example paired_source_first_store:
 eval_runtime_memref_store Index64 paired_cfg paired_context paired_memory(FloatingMemrefBinding Binary16(paired_view 0))[Bits Index 0]
 (FloatingBinding(FloatBits Binary16 0))=Returned(paired_after 0).
Proof. vm_compute;reflexivity. Qed.
Example paired_candidate_first_store:
 eval_runtime_memref_store Index64 paired_cfg paired_context paired_memory(FloatingMemrefBinding Binary16(paired_view 0))[Bits Index 0]
 (FloatingBinding(FloatBits Binary16 1))=Returned(paired_after 1).
Proof. vm_compute;reflexivity. Qed.
Lemma paired_first_processed:
 processed_output_memory LittleEndian(fun _=>1)paired_memory paired_memory[ordered_output_slot Binary16 0 0 0](paired_after 0)(paired_after 1).
Proof.
 eapply processed_output_memory_store with(iw:=Index64)(cfg:=paired_cfg)(source_context:=paired_context)(candidate_context:=paired_context)(format:=Binary16).
 - apply processed_output_memory_empty;apply byte_memory_equiv_refl.
 - intros slot[].
 - exists(paired_view 0),(paired_view 0),[Bits Index 0],[Bits Index 0],0,1.
   split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[exact paired_source_first_store|].
   split;[exact paired_candidate_first_store|apply floating_budget_equivb_spec;vm_compute;reflexivity].
Qed.
Example changed_prior_outputs_have_derived_input_read_frame:
 prefix_load_memory_agreement Index64 paired_cfg paired_context paired_prefix paired_env(paired_after 0)(paired_after 1).
Proof.
 eapply processed_checked_source_candidate_reads with(order:=LittleEndian)(budget:=fun _=>1)(initial_source:=paired_memory)(initial_candidate:=paired_memory)
 (slots:=[ordered_output_slot Binary16 0 0 0])(signature:=map snd paired_parameters)(schema:=paired_schema)(values:=paired_values)
 (entries:=paired_entries)(parameters:=paired_parameters)(output:=1%nat)(output_view:=paired_view 0)(format:=Binary16)(base:=0)(index:=1).
 - exact checked_contract_with_undefined_outputs.
 - exact paired_parameter_environment.
 - reflexivity.
 - exact checked_direct_read_separation.
 - intros slot[<-|[]];cbn;split;[reflexivity|]. split;[reflexivity|lia].
 - exact paired_first_processed.
Qed.
Example future_output_remains_undefined:floating_slot_value LittleEndian(paired_after 1)(ordered_output_slot Binary16 0 0 1)=None.
Proof. vm_compute;reflexivity. Qed.
Example prior_approximate_output_differs:paired_after 0 0%nat<>paired_after 1 0%nat.
Proof.
 intros Equal;assert(Cells:option_map(fun allocation=>allocation_cells allocation 0)(paired_after 0 0%nat)=
 option_map(fun allocation=>allocation_cells allocation 0)(paired_after 1 0%nat))by(rewrite Equal;reflexivity).
 vm_compute in Cells;discriminate Cells.
Qed.

Definition simple_output_body raw:runtime_loop_body:=fun index _ memory=>
 bind_execution(eval_runtime_memref_store Index64 paired_cfg paired_context memory(FloatingMemrefBinding Binary16(paired_view 0))[Bits Index index]
   (FloatingBinding(FloatBits Binary16 raw)))(fun final=>Returned([],final)).
Definition simple_loop_final raw total:=match run_runtime_for 20 Index64[](simple_output_body raw)0 total 1[]paired_memory with
 | Returned(_,final)=>final|_=>paired_memory end.

Lemma paired_simple_store_constructor:forall initial_source initial_candidate lower upper,
 0<=lower ->upper<=16 ->
 paired_output_store_constructor Index64 paired_cfg paired_context paired_context Binary16 0 0(fun _=>1)
 initial_source initial_candidate(simple_output_body 0)(simple_output_body 1)lower upper.
Proof.
 intros initial_source initial_candidate lower upper Lower Upper index slots source candidate source_final candidate_final Range Before Prior Source Candidate.
 unfold simple_output_body in Source,Candidate.
 destruct(eval_runtime_memref_store Index64 paired_cfg paired_context source(FloatingMemrefBinding Binary16(paired_view 0))[Bits Index index]
   (FloatingBinding(FloatBits Binary16 0)))as[state|reason| |reason|reason]eqn:SourceStore;cbn[bind_execution]in Source;try discriminate.
 inversion Source;subst state.
 destruct(eval_runtime_memref_store Index64 paired_cfg paired_context candidate(FloatingMemrefBinding Binary16(paired_view 0))[Bits Index index]
   (FloatingBinding(FloatBits Binary16 1)))as[state|reason| |reason|reason]eqn:CandidateStore;cbn[bind_execution]in Candidate;try discriminate.
 inversion Candidate;subst state.
 assert(Resolved:resolve_memref_access Index64(paired_view 0)[Bits Index index]=Returned(2*index)).
 { eapply resolve_rank_one_access with(cfg:=paired_cfg)(memory:=paired_memory)(extent:=16);try reflexivity;lia. }
 exists(paired_view 0),(paired_view 0),[Bits Index index],[Bits Index index],0,1.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact Resolved|]. split;[exact Resolved|]. split;[exact SourceStore|]. split;[exact CandidateStore|].
 apply floating_budget_equivb_spec;vm_compute;reflexivity.
Qed.
Example six_actual_source_stores:
 run_runtime_for 20 Index64[](simple_output_body 0)0 6 1[]paired_memory=Returned([],simple_loop_final 0 6).
Proof. vm_compute;reflexivity. Qed.
Example six_actual_candidate_stores:
 run_runtime_for 11 Index64[](simple_output_body 1)0 6 1[]paired_memory=Returned([],simple_loop_final 1 6).
Proof. vm_compute;reflexivity. Qed.
Example six_actual_outputs_complete:
 budgeted_memory_observation LittleEndian(contiguous_source_slots Binary16 0 0 6)(fun _=>1)(simple_loop_final 0 6)(simple_loop_final 1 6) /\
 floating_observation_defined LittleEndian(contiguous_source_slots Binary16 0 0 6)(simple_loop_final 0 6).
Proof.
 destruct(actual_paired_output_loop_complete 20 11 Index64 paired_cfg paired_context paired_context Binary16 0 0(fun _=>1)
 (simple_output_body 0)(simple_output_body 1)6 paired_memory(simple_loop_final 0 6)(simple_loop_final 1 6)
 (paired_simple_store_constructor paired_memory paired_memory 0 6 ltac:(lia)ltac:(lia))six_actual_source_stores six_actual_candidate_stores)as[Observe[Defined Rest]].
 split;assumption.
Qed.
Example zero_output_loop_preserves_undefined_memory:
 budgeted_memory_observation LittleEndian(contiguous_source_slots Binary16 0 0 0)(fun _=>1)paired_memory paired_memory.
Proof.
 destruct(actual_paired_output_loop_complete 0 0 Index64 paired_cfg paired_context paired_context Binary16 0 0(fun _=>1)
 (simple_output_body 0)(simple_output_body 1)0 paired_memory paired_memory paired_memory
 (paired_simple_store_constructor paired_memory paired_memory 0 0 ltac:(lia)ltac:(lia))ltac:(reflexivity)ltac:(reflexivity))as[Observe Rest];exact Observe.
Qed.

Definition simple_rectangular_body raw(row:Z):runtime_loop_body:=fun column _ memory=>simple_output_body raw(row*3+column)[]memory.
Lemma two_three_actual_store_constructor:
 paired_rectangular_store_constructor Index64 paired_cfg paired_context paired_context Binary16 0 0(fun _=>1)
 paired_memory paired_memory(simple_rectangular_body 0)(simple_rectangular_body 1)0 2 3.
Proof.
 intros row Row column slots source candidate source_final candidate_final Column Before Prior Source Candidate.
 rewrite ordered_row_slot.
 unfold simple_rectangular_body in Source,Candidate.
 apply processed_row_before in Before.
 eapply paired_simple_store_constructor with(lower:=0)(upper:=6);[lia|lia|nia|exact Before|exact Prior|exact Source|exact Candidate].
Qed.
Example two_three_actual_source_loop:
 run_runtime_for 8 Index64[](nested_output_row_body 8 Index64 3(simple_rectangular_body 0))0 2 1[]paired_memory=
 Returned([],simple_loop_final 0 6).
Proof. vm_compute;reflexivity. Qed.
Example two_three_actual_candidate_loop:
 run_runtime_for 5 Index64[](nested_output_row_body 5 Index64 3(simple_rectangular_body 1))0 2 1[]paired_memory=
 Returned([],simple_loop_final 1 6).
Proof. vm_compute;reflexivity. Qed.
Example two_three_actual_stores_derive_complete_original_slots:
 processed_output_memory LittleEndian(fun _=>1)paired_memory paired_memory(rectangular_source_slots Binary16 0 0 2 3)
 (simple_loop_final 0 6)(simple_loop_final 1 6).
Proof.
 eapply actual_paired_rectangular_output_complete with(iw:=Index64)(cfg:=paired_cfg)(source_context:=paired_context)(candidate_context:=paired_context)
 (source_row_fuel:=8%nat)(candidate_row_fuel:=5%nat)(source_column_fuel:=8%nat)(candidate_column_fuel:=5%nat)
 (source_body:=simple_rectangular_body 0)(candidate_body:=simple_rectangular_body 1).
 - lia.
 - exact two_three_actual_store_constructor.
 - exact two_three_actual_source_loop.
 - exact two_three_actual_candidate_loop.
Qed.
Example empty_columns_preserve_uninitialized_output:
 processed_output_memory LittleEndian(fun _=>1)paired_memory paired_memory(rectangular_source_slots Binary16 0 0 2 0)paired_memory paired_memory.
Proof.
 eapply actual_paired_rectangular_output_complete with(iw:=Index64)(cfg:=paired_cfg)(source_context:=paired_context)(candidate_context:=paired_context)
 (source_row_fuel:=8%nat)(candidate_row_fuel:=5%nat)(source_column_fuel:=0%nat)(candidate_column_fuel:=0%nat)
 (source_body:=simple_rectangular_body 0)(candidate_body:=simple_rectangular_body 1).
 - lia.
 - intros row Row column slots source candidate source_final candidate_final Column;lia.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example empty_rows_preserve_uninitialized_output:
 processed_output_memory LittleEndian(fun _=>1)paired_memory paired_memory(rectangular_source_slots Binary16 0 0 0 3)paired_memory paired_memory.
Proof.
 eapply actual_paired_rectangular_output_complete with(iw:=Index64)(cfg:=paired_cfg)(source_context:=paired_context)(candidate_context:=paired_context)
 (source_row_fuel:=0%nat)(candidate_row_fuel:=0%nat)(source_column_fuel:=0%nat)(candidate_column_fuel:=0%nat)
 (source_body:=simple_rectangular_body 0)(candidate_body:=simple_rectangular_body 1).
 - lia.
 - intros row Row;lia.
 - reflexivity.
 - reflexivity.
Qed.

Definition four_input_output_parameters:=
 [(0%nat,MemrefType(rank_one_constraints Store32 512));(1%nat,MemrefType(rank_one_constraints Store32 4));
 (2%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 32));
 (3%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 256));
 (4%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 32))].
Definition four_input_output_schema:input_contract_schema:=
 {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[(0%nat,4%nat);(1%nat,4%nat);(2%nat,4%nat);(3%nat,4%nat)]|}.
Example existing_four_input_output_separations_accepted:
 direct_parameter_reads_separatedb four_input_output_parameters four_input_output_schema 4
 [LoadInstruction 20 0[15%nat];LoadInstruction 21 1[16%nat];LoadInstruction 22 2[17%nat];LoadInstruction 23 3[18%nat]]=true.
Proof. vm_compute;reflexivity. Qed.
