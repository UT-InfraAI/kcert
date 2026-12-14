(** The actual executed postguards select only physical lane zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeStructured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.IterationFootprints.
From Kcert.Domains.halfdot Require Import GuardedHalfDotOutputExecution.
From Kcert.Analyses Require Import contextual.ContextualAdmission.
From Kcert.Analyses Require Import prefix.ScalarPrefixProvenance.
From Kcert.Analyses Require Import boolean.BooleanGuardProvenance.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Test.ir Require Import AWQLocalPublicationEntry.
Import ListNotations.
Open Scope Z_scope.
Example actual_awq_selected_guard_id :awq_outer_condition=90%nat.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_postguard_provenance_nodes :
 In(ScalarInstruction 90 boolean_guard_and_operation[89%nat;88%nat])awq_postguard_prefix /\
 In(ScalarInstruction 89 boolean_guard_and_operation[86%nat;87%nat])awq_postguard_prefix /\
 In(ScalarInstruction 86 index_guard_equal_operation[62%nat;7%nat])awq_postguard_prefix.
Proof. vm_compute;intuition congruence. Qed.
Theorem actual_awq_postguard_true_implies_lane_zero :forall fuel cfg context env memory remaining local final lane flag,
 eval_instruction_prefix fuel Index64 cfg context awq_postguard_prefix env memory=Returned(remaining,(local,final))->
 env 62%nat=Some(ScalarBinding(Bits Index lane))->env 7%nat=Some(ScalarBinding(Bits Index 0))->
 lookup_scalar local awq_outer_condition=Returned(Bits(Integer W1)flag)->flag<>0 ->lane=0.
Proof.
 intros fuel cfg context env memory remaining local final lane flag Execute Tid Zero Selected Nonzero.
 rewrite actual_awq_selected_guard_id in Selected.
 eapply actual_conjoined_index_zero_guard_selects_leader with(instructions:=awq_postguard_prefix)(condition:=90%nat)(middle:=89%nat)(lane_equal:=86%nat)(batch_valid:=87%nat)(column_valid:=88%nat)(tid_id:=62%nat)(zero_id:=7%nat).
 - exact(proj1 actual_awq_postguard_provenance_nodes).
 - exact(proj1(proj2 actual_awq_postguard_provenance_nodes)).
 - exact(proj2(proj2 actual_awq_postguard_provenance_nodes)).
 - exact Execute.
 - exact Tid.
 - exact Zero.
 - exact Selected.
 - exact Nonzero.
Qed.
Definition awq_actual_thread_id_operation:gpu_identity_operation:=
 {|identity_kind:=GpuThreadId;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}.
Definition awq_actual_zero_operation:scalar_operation:=
 {|scalar_instruction:=Constant 0;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Example actual_awq_setup_contains_identity_and_zero :
 In(GpuIdentityInstruction 62 awq_actual_thread_id_operation[])awq_local_setup_prefix /\
 In(ScalarInstruction 7 awq_actual_zero_operation[])awq_local_setup_prefix.
Proof. vm_compute;intuition congruence. Qed.
Theorem actual_awq_physical_tid_instruction :forall cfg limits physical fuel run env memory local final,
 eval_instruction_in_context Index64 cfg(PhysicalContext limits physical)fuel run(GpuIdentityInstruction 62 awq_actual_thread_id_operation[])env memory=Returned(local,final)->
 local 62%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))).
Proof.
 intros cfg limits physical fuel run env memory local final Execute;unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context Index64(PhysicalContext limits physical))as[[]|reason| |reason|reason];cbn[bind_execution lookup_scalars]in Execute;try discriminate.
 destruct(eval_gpu_identity Index64 limits physical awq_actual_thread_id_operation[])as[value|reason| |reason|reason]eqn:Identity;cbn[bind_execution]in Execute;try discriminate.
 pose proof(eval_gpu_identity_exact _ _ _ _ _ _ Identity)as[_[_[_[_ Value]]]];cbn[awq_actual_thread_id_operation gpu_identity_value axis_component]in Value;subst value.
 change(bind_execution(bind_fresh env 62(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))))
 (fun next=>Returned(next,memory))=Returned(local,final))in Execute.
 destruct(bind_fresh env 62(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))))as[next|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst;eapply bind_fresh_lookup;exact Bind.
Qed.
Theorem actual_awq_setup_physical_tid_and_zero :forall fuel cfg limits physical env memory remaining local final,
 eval_instruction_prefix fuel Index64 cfg(PhysicalContext limits physical)awq_local_setup_prefix env memory=Returned(remaining,(local,final))->
 local 62%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))) /\
 local 7%nat=Some(ScalarBinding(Bits Index 0)).
Proof.
 intros;split.
 - eapply actual_prefix_defined_binding;[exact(proj1 actual_awq_setup_contains_identity_and_zero)| |exact H].
   intros;eapply actual_awq_physical_tid_instruction;exact H0.
 - eapply actual_prefix_defined_binding;[exact(proj2 actual_awq_setup_contains_identity_and_zero)| |exact H].
   intros fuel0 run0 env0 memory0 local0 final0 Execute.
   destruct(actual_scalar_instruction_provenance _ _ _ _ _ _ _ _ _ _ _ _ Execute)as(args&value&Args&Eval&Binding).
   cbn[lookup_scalars]in Args;injection Args as Values;subst args.
   vm_compute in Eval;inversion Eval;subst value;exact Binding.
Qed.
Theorem actual_awq_selected_leader_has_physical_lane_zero :forall fuel cfg limits physical env memory remaining local final flag,
 eval_instruction_prefix fuel Index64 cfg(PhysicalContext limits physical)awq_postguard_prefix env memory=Returned(remaining,(local,final))->
 env 62%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical))))->env 7%nat=Some(ScalarBinding(Bits Index 0))->
 lookup_scalar local awq_outer_condition=Returned(Bits(Integer W1)flag)->flag<>0 ->dim_x(context_thread_coordinates physical)=0.
Proof. intros;eapply actual_awq_postguard_true_implies_lane_zero;eassumption. Qed.
Theorem actual_awq_physical_lane_zero_has_owner_zero :forall limits physical,
 launch_context_scope awq_parallel_shape(PhysicalContext limits physical)->
 check_execution_context Index64(PhysicalContext limits physical)=Returned tt ->dim_x(context_thread_coordinates physical)=0 ->
 context_thread(execution_access_context(PhysicalContext limits physical))=0%N.
Proof.
 intros limits physical Scope Context Lane.
 assert(Shape:context_launch physical=awq_parallel_shape).
 { destruct Scope as(otherlimits&otherphysical&Same&Shape);inversion Same;subst;exact Shape. }
 pose proof(check_physical_execution_context_sound _ _ _ Context)as[_[_[_[_ Coordinates]]]].
 rewrite Shape in Coordinates;change(0<=dim_x(context_thread_coordinates physical)<32 /\
 0<=dim_y(context_thread_coordinates physical)<1 /\0<=dim_z(context_thread_coordinates physical)<1)in Coordinates.
 assert(Y:dim_y(context_thread_coordinates physical)=0)by lia;assert(Z:dim_z(context_thread_coordinates physical)=0)by lia.
 unfold execution_access_context,physical_access_context;cbn[context_thread];rewrite Shape.
 change(Z.to_N(dim_x(context_thread_coordinates physical)+32*(dim_y(context_thread_coordinates physical)+1*dim_z(context_thread_coordinates physical)))=0%N).
 rewrite Lane,Y,Z;reflexivity.
Qed.
