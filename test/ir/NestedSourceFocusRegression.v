(** Actual source execution, complete output focus, and source-derived dot data. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeStructured RuntimeBinding ScalarSemantics FloatingOps FloatingCompute ExecutionOutcome RuntimeMemory RuntimeTypes NormalizedTypes.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Spec.machine Require Import ByteMemory Memref ByteEncoding LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus mapping.NestedRowExecution execution.IterationControl memory.IndexProvenance execution.IterationFootprints mapping.OutputFoldAccess affine.AffineAccessFootprints base.ContractArguments.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceSlots.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition focus_index_constant id literal:=ScalarInstruction id {|scalar_instruction:=Constant literal;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[].
Definition focus_index_binary id opcode left right:=ScalarInstruction id {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}[left;right].
Definition focus_prefix rows columns count:=[focus_index_constant 40 0;focus_index_constant 41 1;
 focus_index_constant 42 rows;focus_index_constant 43 columns;focus_index_constant 44 count;
 FloatingInstruction 25(FloatConstant Binary32 0)[]].
Definition focus_setup:=[focus_index_binary 55 Mul 50 43].
Definition focus_postfix:=[focus_index_binary 28 Add 55 51].
Definition focus_output_body:=RegionDo(ForInstruction 40 44 41 12[0%nat][25%nat][26%nat][FloatingType Binary32]context_body)
 (RegionDo(FloatingInstruction 27(FloatTruncate NearestEven)[26%nat])
 (fold_right RegionDo(RegionDo(StoreInstruction 30 27[28%nat])(RegionEnd YieldExit[]))focus_postfix)).
Definition focus_source rows columns count:=iteration_prefix_region(focus_prefix rows columns count)40 42 41 50
 (readonly_row_region focus_setup 40 43 41 51 focus_output_body).
Definition focus_output_view:memref_descriptor:={|view_allocation:=2;view_element:=Store16;view_space:=GlobalSpace;
 view_offset:=0;view_extents:=[6];view_strides:=[1]|}.
Definition focus_initial:runtime_environment:=fun id=>if Nat.eqb id 30 then Some(FloatingMemrefBinding Binary16 focus_output_view)else context_parent id.
Definition focus_output_allocation:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=8192;allocation_size:=12;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition focus_memory:byte_memory:=fun id=>if Nat.eqb id 2 then Some focus_output_allocation else finite_input id.
Definition focus_prefix_environment:=match eval_instruction_prefix 100 Index64 context_cfg context_thread(focus_prefix 2 3 3)focus_initial focus_memory with
 Returned(_, (env,_))=>env | _=>focus_initial end.
Definition focus_final:=match eval_region_in_context 100 Index64 context_cfg context_thread ReturnExit[](focus_source 2 3 3)focus_initial focus_memory with
 Returned(_,memory)=>memory|_=>focus_memory end.
Definition focus_output_bytes memory:=match memory 2%nat with Some allocation=>read_bytes(allocation_cells allocation)0 12|None=>Unsupported EmptyString end.

Example focused_original_prefix_executes:
 eval_instruction_prefix 100 Index64 context_cfg context_thread(focus_prefix 2 3 3)focus_initial focus_memory=
 Returned(94%nat,(focus_prefix_environment,focus_memory)).
Proof. vm_compute;reflexivity. Qed.
Example focused_original_source_complete:
 eval_region_in_context 100 Index64 context_cfg context_thread ReturnExit[](focus_source 2 3 3)focus_initial focus_memory=Returned([],focus_final).
Proof. vm_compute;reflexivity. Qed.
Example focused_original_output_bytes:
 focus_output_bytes focus_final=Returned[0;188;0;188;0;188;0;188;0;188;0;188].
Proof. vm_compute;reflexivity. Qed.
Example focused_original_output_count_and_order:
 exists entries foci,
 collect_empty_source_loop 94 Index64
   (empty_source_region_body 94 Index64 context_cfg context_thread focus_prefix_environment 50
     (readonly_row_region focus_setup 40 43 41 51 focus_output_body))0 2 focus_memory=Returned(entries,focus_final) /\
 Forall2(fun entry focus=>focused_source_row_entry focus=entry /\
   source_rectangular_row_focus_valid Index64 context_cfg context_thread 94 focus_prefix_environment 50 focus_setup 40 43 41 51 focus_output_body 3 focus)entries foci /\
 source_rectangular_coordinates foci=[(0,0);(0,1);(0,2);(1,0);(1,1);(1,2)].
Proof.
 assert(Bounds:original_half_dot_source_bounds Index64 focus_prefix_environment 40 43 41=Returned(0,3))by(vm_compute;reflexivity).
 assert(Run:run_runtime_for 94 Index64[]
   (empty_source_region_body 94 Index64 context_cfg context_thread focus_prefix_environment 50
     (readonly_row_region focus_setup 40 43 41 51 focus_output_body))0 2 1[]focus_memory=Returned([],focus_final))by(vm_compute;reflexivity).
 destruct(actual_source_rectangular_focus_complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds Run)as[_[entries[foci[Collected[Relation Coordinates]]]]].
 exists entries,foci;split;[exact Collected|]. split;[exact Relation|exact Coordinates].
Qed.
Definition focused_source_checked:checked_serial_output_fold_form 64(focus_source 2 3 3).
Proof.
 destruct(certify_serial_output_fold_form 64(focus_source 2 3 3))as[checked|]eqn:Checked;[exact checked|].
 vm_compute in Checked;discriminate.
Defined.
Example focused_source_checked_producer:
 exists boundary foci,
 produce_original_rectangular_source_entries 64(focus_source 2 3 3)focused_source_checked Index64 context_cfg context_thread 100 focus_initial focus_memory=Returned boundary /\
 source_boundary_rows boundary=2 /\source_boundary_columns boundary=3 /\source_boundary_final boundary=focus_final /\
 source_rectangular_coordinates foci=[(0,0);(0,1);(0,2);(1,0);(1,1);(1,2)].
Proof.
 assert(Controls:forall remaining first state,
   eval_instruction_prefix 100 Index64 context_cfg context_thread
     (rectangular_prefix(serial_output_fold_data _ _ focused_source_checked))focus_initial focus_memory=Returned(remaining,(first,state))->
   original_half_dot_source_bounds Index64 first(rectangular_lower(serial_output_fold_data _ _ focused_source_checked))
     (rectangular_rows(serial_output_fold_data _ _ focused_source_checked))(rectangular_step(serial_output_fold_data _ _ focused_source_checked))=Returned(0,2) /\
   original_half_dot_source_bounds Index64 first(rectangular_lower(serial_output_fold_data _ _ focused_source_checked))
     (rectangular_columns(rectangular_row(serial_output_fold_data _ _ focused_source_checked)))
     (rectangular_step(serial_output_fold_data _ _ focused_source_checked))=Returned(0,3)).
 { intros remaining first state Prefix.
   change(eval_instruction_prefix 100 Index64 context_cfg context_thread(focus_prefix 2 3 3)focus_initial focus_memory=Returned(remaining,(first,state)))in Prefix.
   rewrite focused_original_prefix_executes in Prefix;inversion Prefix;subst;split;vm_compute;reflexivity. }
 destruct(original_rectangular_source_entries_complete _ _ focused_source_checked _ _ _ _ _ _ _ _ _ _ Controls focused_original_source_complete)
   as[boundary[foci[Produced[Rows[Columns[Final[Relation Coordinates]]]]]]].
 exists boundary,foci;repeat split;assumption.
Qed.
Example source_coordinates_are_complete:
 forall row column,In(row,column)(source_rectangular_active_coordinates 2 3)<->0<=row<2 /\0<=column<3.
Proof. intros;apply source_rectangular_active_membership;lia. Qed.
Example source_coordinates_are_unique:NoDup(source_rectangular_active_coordinates 2 3).
Proof. apply source_rectangular_coordinates_unique. Qed.
Example source_slots_are_complete:forall slot,
 In slot(rectangular_source_slots Binary16 2 0 2 3)<->In slot(contiguous_source_slots Binary16 2 0 6).
Proof. intros;apply(source_rectangular_slots_complete Binary16 2 0 2 3 slot);lia. Qed.
Example source_slots_are_unique:NoDup(rectangular_source_slots Binary16 2 0 2 3).
Proof. apply source_rectangular_slots_unique;lia. Qed.
Example source_slots_zero_rows:rectangular_source_slots Binary16 2 0 0 3=[].
Proof. reflexivity. Qed.
Example source_slots_zero_columns:rectangular_source_slots Binary16 2 0 2 0=[].
Proof. apply source_rectangular_slots_empty_columns. Qed.
Example source_slots_do_not_include_unused_capacity:
 ~In {|output_format:=Binary16;output_allocation:=2;output_offset:=12|}(rectangular_source_slots Binary16 2 0 2 3).
Proof. vm_compute;intuition discriminate. Qed.
Example original_source_empty_rows:
 eval_region_in_context 20 Index64 context_cfg context_thread ReturnExit[](focus_source 0 3 3)focus_initial focus_memory=Returned([],focus_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_source_empty_columns:
 eval_region_in_context 20 Index64 context_cfg context_thread ReturnExit[](focus_source 2 0 3)focus_initial focus_memory=Returned([],focus_memory).
Proof. vm_compute;reflexivity. Qed.
Example original_source_loop_exhaustion:
 eval_region_in_context 7 Index64 context_cfg context_thread ReturnExit[](focus_source 2 3 3)focus_initial focus_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example source_focus_refuses_wrong_result_shape:
 collect_empty_source_loop 1 Index64(fun _ _ memory=>Returned([source_half_dot_zero],memory))0 1 focus_memory=
 Unsupported "source output-loop result".
Proof. vm_compute;reflexivity. Qed.

Definition focus_row_environment:=match bind_runtime_values focus_prefix_environment[50%nat][ScalarBinding(make_bits Index64 Index 0)]with
 Returned env=>env|_=>focus_prefix_environment end.
Definition focus_setup_environment:=match eval_instruction_prefix 94 Index64 context_cfg context_thread focus_setup focus_row_environment focus_memory with
 Returned(_, (env,_))=>env|_=>focus_row_environment end.
Definition focus_local:=match bind_runtime_values focus_setup_environment[51%nat][ScalarBinding(make_bits Index64 Index 0)]with
 Returned env=>env|_=>focus_setup_environment end.
Definition focus_body_final:=match eval_region_in_context 93 Index64 context_cfg context_thread YieldExit[]focus_output_body focus_local focus_memory with
 Returned(_,memory)=>memory|_=>focus_memory end.
Example original_reached_output_body_complete:
 eval_region_in_context 93 Index64 context_cfg context_thread YieldExit[]focus_output_body focus_local focus_memory=Returned([],focus_body_final).
Proof. vm_compute;reflexivity. Qed.
Example actual_reached_output_body_constructs_dot_frame:
 exists frame:focused_half_dot_execution Index64 context_cfg context_thread[]40 44 41 12 0 25 26 context_body context_form 27 focus_postfix 30[28%nat]
 93 focus_local focus_memory focus_body_final,True.
Proof.
 eapply actual_focused_half_dot_execution.
 - exact source_context_description.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - exact original_reached_output_body_complete.
Qed.
Example reached_dot_context_uses_actual_source_operands:
 exists frame:focused_half_dot_execution Index64 context_cfg context_thread[]40 44 41 12 0 25 26 context_body context_form 27 focus_postfix 30[28%nat]
 93 focus_local focus_memory focus_body_final,
 produce_focused_half_dot_operand_context Index64 context_cfg context_thread[]40 44 41 12 0 25 26 context_body context_form 27 focus_postfix 30[28%nat]
 93 focus_local focus_memory focus_body_final frame=Returned(3%nat,Some 844424946909184,true).
Proof.
 destruct actual_reached_output_body_constructs_dot_frame as[frame _];exists frame.
 pose proof(focused_dot_prefix_reached frame)as Prefix;cbn[eval_instruction_prefix]in Prefix;inversion Prefix.
 assert(Upper:focused_dot_upper frame=3).
 { pose proof(focused_dot_bounds frame)as Bounds.
   rewrite <-H1 in Bounds.
   assert(Known:original_half_dot_source_bounds Index64 focus_local 40 44 41=Returned(0,3))by(vm_compute;reflexivity).
   rewrite Known in Bounds;inversion Bounds;reflexivity. }
 unfold produce_focused_half_dot_operand_context;rewrite <-H0,<-H1,Upper;vm_compute;reflexivity.
Qed.
Example reached_dot_store_is_actual_half_output:
 forall frame:focused_half_dot_execution Index64 context_cfg context_thread[]40 44 41 12 0 25 26 context_body context_form 27 focus_postfix 30[28%nat]
 93 focus_local focus_memory focus_body_final,
 exists slot arguments raw,
 output_format slot=Binary16 /\output_allocation slot=2%nat /\
 resolve_memref_access Index64 focus_output_view arguments=Returned(output_offset slot) /\
 lookup_scalars(focused_dot_store_environment frame)[28%nat]=Returned arguments /\
 focused_dot_store_environment frame 27%nat=Some(FloatingBinding(FloatBits Binary16 raw)) /\floating_raw_valid Binary16 raw /\
 eval_runtime_memref_store Index64 context_cfg(execution_access_context context_thread)focus_memory
   (FloatingMemrefBinding Binary16 focus_output_view)arguments(FloatingBinding(FloatBits Binary16 raw))=Returned focus_body_final.
Proof.
 intros frame.
 exact(focused_half_dot_actual_output_slot Index64 context_cfg context_thread [] 40 44 41 12 0 25 26
   context_body context_form 27 focus_postfix 30 [28%nat] 93 focus_local focus_memory focus_body_final frame
   focus_output_view ltac:(vm_compute;reflexivity)).
Qed.
Example invalid_unit_step_is_refused:
 original_half_dot_source_bounds Index64(fun id=>if Nat.eqb id 41 then Some(ScalarBinding(Bits Index 2))else focus_local id)40 44 41=
 Unsupported "original half-dot context needs unit step".
Proof. vm_compute;reflexivity. Qed.

Definition focus_parameters:=[(30%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 6))].
Definition focus_facts:=source_rectangular_affine_seed(focus_prefix 2 3 3)50 focus_setup 51.
Definition focus_writes:=match check_output_fold_writes focus_parameters focus_facts 3 focus_output_body with
 Some writes=>writes|None=>[]end.
Example reached_source_dot_has_checked_row_major_address:
 forall frame:focused_half_dot_execution Index64 context_cfg context_thread[]40 44 41 12 0 25 26 context_body context_form 27 focus_postfix 30[28%nat]
 93 focus_local focus_memory focus_body_final,
 exists raw,
 focused_dot_store_environment frame 27%nat=Some(FloatingBinding(FloatBits Binary16 raw)) /\floating_raw_valid Binary16 raw /\
 lookup_scalars(focused_dot_store_environment frame)[28%nat]=Returned[Bits Index 0] /\
 resolve_memref_access Index64 focus_output_view[Bits Index 0]=Returned 0 /\
 eval_runtime_memref_store Index64 context_cfg(execution_access_context context_thread)focus_memory
   (FloatingMemrefBinding Binary16 focus_output_view)[Bits Index 0](FloatingBinding(FloatBits Binary16 raw))=Returned focus_body_final.
Proof.
 intros frame.
 eapply(focused_original_dot_row_major_store Index64 context_cfg context_thread[]40 44 41 12 0 25 26
   context_body context_form 27 focus_postfix 30[28%nat]93 focus_local focus_memory focus_body_final frame
   focus_parameters focus_facts 3 0 0 focus_writes focus_output_view).
 - unfold affine_environment_models,focus_facts;intros id expression Member;vm_compute in Member.
   repeat match type of Member with _\/_=>destruct Member as[Member|Member]end;
     try contradiction;inversion Member;subst;vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - change(0<=0<18446744073709551616);lia.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Example every_active_slot_has_actual_source_body:
 exists(entries:list source_loop_entry)foci,
 forall slot,In slot(contiguous_source_slots Binary16 2 0 6)->
 exists focus column local,
 In focus foci /\In column(focused_source_column_entries focus) /\
 0<=source_entry_index(focused_source_row_entry focus)<2 /\0<=source_entry_index column<3 /\
 slot=rectangular_source_slot Binary16 2 0 3(source_entry_index(focused_source_row_entry focus),source_entry_index column) /\
 bind_runtime_values(focused_source_setup_environment focus)[51%nat]
   [ScalarBinding(make_bits Index64 Index(source_entry_index column))]=Returned local /\
 eval_region_in_context(focused_source_column_fuel focus)Index64 context_cfg context_thread YieldExit[]focus_output_body
   local(source_entry_before column)=Returned([],source_entry_after column).
Proof.
 destruct focused_original_output_count_and_order as[entries[foci[Collected[Relation Coordinates]]]].
 exists entries,foci;intros slot Member.
 eapply(original_source_slot_has_reached_body Index64 context_cfg context_thread 94 focus_prefix_environment 50 focus_setup 40 43 41 51
   focus_output_body 2 3 entries foci 2 slot).
 - lia.
 - lia.
 - exact Relation.
 - change(source_rectangular_coordinates foci=source_rectangular_active_coordinates 2 3);exact Coordinates.
 - exact Member.
Qed.

Example normalized_source_identity_supplies_actual_output_layout:
 view_element focus_output_view=Store16 /\view_offset focus_output_view=0 /\view_strides focus_output_view=[1].
Proof.
 eapply(normalized_identity_half_view_actual_layout Index64 GlobalSpace(Some 6)
   (rank_one_constraints Store16 6)focus_output_view).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
