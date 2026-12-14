(** Source-bound components, exact absent-name facts, and static tail entries. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Analyses.memory Require Import BoundedIndexArithmetic.
From Kcert.Analyses.affine Require Import AffineCarryCoordinates.
From Kcert.Domains.halfdot Require Import LaneCaptureInference.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Forms.distribute_carries Require Import PrefixedCarryComponent CarryComponentExecution CarryEntryBindings AdmissionCarryEntry CheckedCarryEntry CachedScopedRenaming.
From Kcert.Analyses.base Require Import EmptyOverflowProperties.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents IndependentCarryFamilies IndependentCarryCaptures.
Import ListNotations.
Open Scope nat_scope.
Definition component_roles:independent_worker_roles:={|
 independent_worker_induction:=1000;independent_worker_tile:=1001;independent_worker_address:=1002;
 independent_worker_carry:=1003;independent_worker_bookkeeping:=1004;
 independent_worker_group:=1005;independent_worker_shift:=1006;independent_worker_width:=1007;
 independent_worker_elements:=1007;independent_worker_lane_count:=32;
 independent_worker_group_formula:={|capture_scale:=1;capture_divisor:=4;capture_offset:=0|};
 independent_worker_shift_formula:={|capture_scale:=4;capture_divisor:=4;capture_offset:=0|}|}.
Definition little_component induction carry offset group shift fresh:=
 source_carry_address_prefix induction 0 offset fresh(S fresh)++
 [ScalarInstruction(fresh+2)(unsigned_index_binary_operation Add)[induction;group];
  ScalarInstruction(fresh+3){|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
    scalar_result:=Integer W32;scalar_properties:=[]|}[shift;11];
  ScalarInstruction(fresh+4)(unsigned_index_binary_operation Add)[S fresh;fresh+2];
  ForInstruction 1 2 3(fresh+5)[fresh+6][carry][fresh+7][FloatingType Binary32](RegionEnd YieldExit[fresh+6])].
Definition little_source:=carry_component_source[](little_component 20 21 4 6 8 40)
 (little_component 20 22 5 7 9 60)[47;67].
Definition little_worker:=fold_right RegionDo(RegionEnd YieldExit[100;1004])
 (worker_carry_address_prefix 1000 1007 1007 1001 1002++
  [ScalarInstruction 95(unsigned_index_binary_operation Add)[1001;1005];
   ScalarInstruction 96{|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
     scalar_result:=Integer W32;scalar_properties:=[]|}[1006;11];
   ScalarInstruction 97(unsigned_index_binary_operation Add)[1002;95];
   ForInstruction 1 2 3 98[99][1003][100][FloatingType Binary32](RegionEnd YieldExit[99])]).
Definition little_root:=map(fun pair=>capture_index_constant(fst pair)(snd pair))
 [(0,1024%Z);(1,0%Z);(2,4%Z);(3,1%Z);(4,0%Z);(5,32%Z);(6,0%Z);(7,0%Z)]++
 map(fun id=>ScalarInstruction id{|scalar_instruction:=Constant 0;scalar_operands:=[];
   scalar_result:=Integer W32;scalar_properties:=[]|}[])[8;9;11].
Definition address_flags nsw nuw instruction:=match instruction with
 |ScalarInstruction result operation operands=>ScalarInstruction result{|
   scalar_instruction:=scalar_instruction operation;scalar_operands:=scalar_operands operation;
   scalar_result:=scalar_result operation;scalar_properties:=[OverflowFlags nsw nuw]|}operands
 |_=>instruction end.
Definition explicit_flag_component nsw nuw:=
 map(address_flags nsw nuw)(firstn 2(little_component 20 21 4 6 8 40))++
 skipn 2(little_component 20 21 4 6 8 40).
Example actual_empty_overflow_flag_encoding_is_accepted:
 match prepare_independent_component 200[](carry_component_source[](explicit_flag_component false false)[][47])
   0 20 21 little_worker component_roles with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example a_requested_overflow_property_is_refused:
 match prepare_independent_component 200[](carry_component_source[](explicit_flag_component true false)[][47])
   0 20 21 little_worker component_roles with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_flag_normalization_covers_arbitrary_runtime_environments:forall iw context environment,
 eval_pure_prefix iw context(map(address_flags false false)(firstn 2(little_component 20 21 4 6 8 40)))environment=
 eval_pure_prefix iw context(source_carry_address_prefix 20 0 4 40 41)environment.
Proof. intros;apply strip_empty_overflow_prefix_execution;vm_compute;reflexivity. Qed.
Example both_actual_source_components_are_checked:
 match certify_independent_family 200[]little_root little_source 20[21;22]little_worker component_roles 2 with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example cached_images_accept_an_injective_mapping:
 cached_scoped_injectiveb[1;4;7](fun id=>id+100)=true.
Proof. vm_compute;reflexivity. Qed.
Example cached_images_refuse_an_alias:
 cached_scoped_injectiveb[1;4;7](fun _=>100)=false.
Proof. vm_compute;reflexivity. Qed.
Example repeated_scope_names_do_not_require_different_images:
 cached_scoped_injectiveb[1;4;1](fun id=>id+100)=true.
Proof. vm_compute;reflexivity. Qed.

Definition actual_capture_spine divisor:=[capture_index_constant 1007 32;capture_index_constant 1011 divisor;
 capture_index_binary 1005 DivU 1008 1011;capture_index_binary 1009 Mul 1005 1011;
 ScalarInstruction 1006{|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;
 scalar_properties:=[]|}[1009];capture_index_constant 1012 36].
Definition capture_parent_facts:=[(1008,AdmissionIndex 0 32)].
Example actual_group_and_shift_spine_is_checked_for_all_lanes:
 match certify_independent_worker_captures Index64 1008 32 component_roles capture_parent_facts(actual_capture_spine 4)with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example changing_the_group_divisor_is_refused:
 match certify_independent_worker_captures Index64 1008 32 component_roles capture_parent_facts(actual_capture_spine 8)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example an_already_bound_capture_result_is_refused:
 match certify_independent_worker_captures Index64 1008 32 component_roles((1005,AdmissionIndex 0 8)::capture_parent_facts)
   (actual_capture_spine 4)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.

Definition nf4_component_roles:=independent_profile_worker_roles component_roles
 {|capture_scale:=1;capture_divisor:=2;capture_offset:=0|}
 {|capture_scale:=0;capture_divisor:=1;capture_offset:=4|}.
Definition nf4_capture_spine divisor shift:=[capture_index_constant 1007 32;capture_index_constant 1011 divisor;
 capture_index_binary 1005 DivU 1008 1011;
 ScalarInstruction 1006{|scalar_instruction:=Constant shift;scalar_operands:=[];
   scalar_result:=Integer W32;scalar_properties:=[]|}[]].
Example nf4_group_and_constant_decode_shift_are_checked_for_all_lanes:
 match certify_independent_worker_captures Index64 1008 32 nf4_component_roles capture_parent_facts(nf4_capture_spine 2 4)with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example an_incorrect_nf4_group_divisor_is_refused:
 match certify_independent_worker_captures Index64 1008 32 nf4_component_roles capture_parent_facts(nf4_capture_spine 4 4)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example an_incorrect_nf4_fixed_shift_is_refused:
 match certify_independent_worker_captures Index64 1008 32 nf4_component_roles capture_parent_facts(nf4_capture_spine 2 5)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example inference_proposes_the_actual_nf4_group_formula:
 independent_infer_capture_formula Index64 1008 1005 Index(nf4_capture_spine 2 4)=
 {|capture_scale:=1;capture_divisor:=2;capture_offset:=0|}.
Proof. vm_compute;reflexivity. Qed.
Example inference_proposes_a_constant_capture_without_dummy_arithmetic:
 independent_infer_capture_formula Index64 1008 1006(Integer W32)(nf4_capture_spine 2 4)=
 {|capture_scale:=0;capture_divisor:=1;capture_offset:=4|}.
Proof. vm_compute;reflexivity. Qed.
Definition nf4_little_root:=map(fun pair=>capture_index_constant(fst pair)(snd pair))
 [(0,1024%Z);(1,0%Z);(2,4%Z);(3,1%Z);(4,0%Z);(5,32%Z);(6,0%Z);(7,0%Z)]++
 map(fun id=>ScalarInstruction id{|scalar_instruction:=Constant 4;scalar_operands:=[];
   scalar_result:=Integer W32;scalar_properties:=[]|}[])[8;9]++
 [ScalarInstruction 11{|scalar_instruction:=Constant 0;scalar_operands:=[];
   scalar_result:=Integer W32;scalar_properties:=[]|}[]].
Example nf4_literals_bind_both_actual_source_components:
 match certify_independent_family 200[]nf4_little_root little_source 20[21;22]little_worker nf4_component_roles 2 with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrong_lane_root:=firstn 5 little_root++skipn 6 little_root.
Example a_missing_lane_literal_is_refused:
 match certify_independent_family 200[]wrong_lane_root little_source 20[21;22]little_worker component_roles 2 with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_wrong_source_carry_is_refused:
 match prepare_independent_component 200[]little_source 1 20 21 little_worker component_roles with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition little_rename id:=if Nat.eqb id 4 then 104 else id.
Definition little_source_facts:=[(1,AdmissionIndex 0 5)].
Definition little_worker_facts:=[(1,AdmissionIndex 0 5)].
Example absent_fragment_results_have_a_checked_entry_partition:
 match certify_carry_entry[1;4]little_rename little_source_facts little_worker_facts[][][][][]with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example a_previously_bound_source_result_cannot_be_declared_fresh:
 match certify_carry_entry[1;4]little_rename((4,AdmissionIndex 0 5)::little_source_facts)
   little_worker_facts[][][][][]with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example another_loop_argument_is_not_fresh_at_the_component_entry:
 match certify_carry_entry[4]little_rename little_source_facts little_worker_facts[4][][][][]with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example an_earlier_component_result_is_not_fresh:
 match certify_carry_entry[4]little_rename little_source_facts little_worker_facts[][]
   [capture_index_constant 4 0][][]with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example an_existing_tail_control_may_be_a_checked_computed_binding:
 match certify_carry_entry[4]little_rename((4,AdmissionIndex 0 5)::little_source_facts)
   little_worker_facts[][][][][(4,104)]with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example a_future_reduction_result_uses_absence_on_both_sides:
 match certify_carry_entry[1;4](fun id=>id)little_source_facts little_worker_facts[][][][][]with
 |Some checked=>carry_entry_shared _ _ _ _ _ _ _ _ _ checked=[1]/\
   carry_entry_source_absent _ _ _ _ _ _ _ _ _ checked=[4]
 |None=>False end.
Proof. vm_compute;auto. Qed.
Example published_partials_are_compared_by_the_computed_case:
 match certify_carry_entry[1;4](fun id=>id)((4,AdmissionFloating Binary32)::little_source_facts)
   ((4,AdmissionFloating Binary32)::little_worker_facts)[][][][][(4,4)]with
 |Some checked=>carry_entry_shared _ _ _ _ _ _ _ _ _ checked=[1]
 |None=>False end.
Proof. vm_compute;reflexivity. Qed.

(** A 64-lane worker keeps the element count 32 in its own constant. *)
Definition wide_roles:independent_worker_roles:={|
 independent_worker_induction:=1000;independent_worker_tile:=1001;independent_worker_address:=1002;
 independent_worker_carry:=1003;independent_worker_bookkeeping:=1004;
 independent_worker_group:=1005;independent_worker_shift:=1006;independent_worker_width:=1007;
 independent_worker_elements:=1013;independent_worker_lane_count:=64;
 independent_worker_group_formula:={|capture_scale:=1;capture_divisor:=4;capture_offset:=0|};
 independent_worker_shift_formula:={|capture_scale:=4;capture_divisor:=4;capture_offset:=0|}|}.
Definition wide_capture_spine width elements:=[capture_index_constant 1007 width;capture_index_constant 1013 elements;
 capture_index_constant 1011 4;capture_index_binary 1005 DivU 1008 1011;capture_index_binary 1009 Mul 1005 1011;
 ScalarInstruction 1006{|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;
 scalar_properties:=[]|}[1009];capture_index_constant 1012 36].
Definition wide_parent_facts:=[(1008,AdmissionIndex 0 64)].
Example wide_captures_are_checked_for_all_64_lanes:
 match certify_independent_worker_captures Index64 1008 64 wide_roles wide_parent_facts(wide_capture_spine 64 32)with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example a_wide_width_literal_must_equal_the_lane_count:
 match certify_independent_worker_captures Index64 1008 64 wide_roles wide_parent_facts(wide_capture_spine 32 32)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_wide_element_literal_must_be_32:
 match certify_independent_worker_captures Index64 1008 64 wide_roles wide_parent_facts(wide_capture_spine 64 64)with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition little_wide_worker:=fold_right RegionDo(RegionEnd YieldExit[100;1004])
 (worker_carry_address_prefix 1000 1007 1013 1001 1002++
  [ScalarInstruction 95(unsigned_index_binary_operation Add)[1001;1005];
   ScalarInstruction 96{|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
     scalar_result:=Integer W32;scalar_properties:=[]|}[1006;11];
   ScalarInstruction 97(unsigned_index_binary_operation Add)[1002;95];
   ForInstruction 1 2 3 98[99][1003][100][FloatingType Binary32](RegionEnd YieldExit[99])]).
Definition wide_little_root:=map(fun pair=>capture_index_constant(fst pair)(snd pair))
 [(0,2048%Z);(1,0%Z);(2,4%Z);(3,1%Z);(4,0%Z);(5,32%Z);(6,0%Z);(7,0%Z)]++
 map(fun id=>ScalarInstruction id{|scalar_instruction:=Constant 0;scalar_operands:=[];
   scalar_result:=Integer W32;scalar_properties:=[]|}[])[8;9;11].
Example wide_source_components_bind_the_64_lane_width:
 match certify_independent_family 200[]wide_little_root little_source 20[21;22]little_wide_worker wide_roles 2 with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example a_32_lane_source_width_is_refused_for_64_lanes:
 match certify_independent_family 200[]little_root little_source 20[21;22]little_wide_worker wide_roles 2 with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_shared_width_and_element_name_is_refused_for_64_lanes:
 match certify_independent_family 200[]wide_little_root little_source 20[21;22]little_worker wide_roles 2 with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
