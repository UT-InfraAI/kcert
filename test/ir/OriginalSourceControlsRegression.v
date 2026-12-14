(** Dynamic admitted bounds and source literals use the same actual SSA prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR SequenceAdmission RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import FiniteMemory KernelArguments.
From Kcert.Analyses Require Import admission.ArgumentAdmission correspondence.OriginalSourceControls prefix.PrefixExecution prefix.PurePrefix prefix.ConstantPrefixBindings memory.RankOneAccess.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression NestedSourceFocusRegression.
Import ListNotations.
Open Scope Z_scope.
Definition origin_facts:=[(5%nat,AdmissionIndex 0 257)].
Definition origin_initial value:runtime_environment:=fun id=>if Nat.eqb id 5 then Some(ScalarBinding(Bits Index value))else None.
Definition origin_prefix:=[focus_index_constant 40 0;focus_index_constant 41 1;focus_index_constant 43 16].
Definition origin_after value:=match eval_instruction_prefix 10 Index64 context_cfg context_thread origin_prefix(origin_initial value)finite_input with
 Returned(_, (env,_))=>env|_=>origin_initial value end.
Example actual_contract_bound_is_accepted:
 original_index_originb Index64 origin_facts origin_prefix 5(OriginalAdmittedIndex 0 257)=true.
Proof. reflexivity. Qed.
Example foreign_contract_bound_is_refused:
 original_index_originb Index64 origin_facts origin_prefix 5(OriginalAdmittedIndex 0 258)=false.
Proof. reflexivity. Qed.
Example missing_caller_bound_is_refused:
 original_index_originb Index64[]origin_prefix 5(OriginalAdmittedIndex 0 257)=false.
Proof. reflexivity. Qed.
Example source_column_literal_is_accepted:
 original_index_originb Index64 origin_facts origin_prefix 43(OriginalLiteralIndex 16)=true.
Proof. reflexivity. Qed.
Example invented_source_column_literal_is_refused:
 original_index_originb Index64 origin_facts origin_prefix 43(OriginalLiteralIndex 17)=false.
Proof. reflexivity. Qed.
Example signed_overflow_literal_is_refused:
 original_index_originb Index32 origin_facts[focus_index_constant 43 2147483648]43(OriginalLiteralIndex 2147483648)=false.
Proof. reflexivity. Qed.
Lemma actual_origin_initial_model:forall value,
 0<=value<=256 ->admission_environment_models Index64 context_cfg(execution_access_context context_thread)finite_input origin_facts(origin_initial value).
Proof.
 intros value Range;unfold admission_environment_models,origin_initial;intro id;cbn[admission_lookup origin_facts].
 destruct(Nat.eqb id 5)eqn:Identity;[|reflexivity].
 exists(ScalarBinding(Bits Index value));split;[reflexivity|].
 exists value;split;[reflexivity|]. split;[cbn[value_well_formed];change(0<=value<18446744073709551616);lia|lia].
Qed.
Example admitted_parameter_replays_every_allowed_value:forall value,
 0<=value<=256 ->exists actual,
 origin_after value 5%nat=Some(ScalarBinding(Bits Index actual)) /\0<=actual<9223372036854775808 /\0<=actual<257.
Proof.
 intros value Range.
 eapply(actual_original_index_origin Index64 context_cfg context_thread origin_facts origin_prefix 5(OriginalAdmittedIndex 0 257)
   10(origin_initial value)finite_input 7(origin_after value)finite_input).
 - apply actual_origin_initial_model;exact Range.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
Qed.
Example empty_reduction_value_is_preserved:origin_after 0 5%nat=Some(ScalarBinding(Bits Index 0)).
Proof. vm_compute;reflexivity. Qed.
Example maximum_reduction_value_is_preserved:origin_after 256 5%nat=Some(ScalarBinding(Bits Index 256)).
Proof. vm_compute;reflexivity. Qed.
Example literal_and_dynamic_values_share_source_bounds:
 lookup_scalars(origin_after 256)[40%nat;5%nat;41%nat]=Returned[Bits Index 0;Bits Index 256;Bits Index 1] /\
 scalar_arguments_check Index64[Index;Index;Index][Bits Index 0;Bits Index 256;Bits Index 1]=true.
Proof. eapply original_zero_unit_bounds;try(vm_compute;reflexivity);change(0<=256<9223372036854775808);lia. Qed.

Definition origin_schema:input_contract_schema:={|contract_scalars:=[{|scalar_argument:=0;scalar_lower:=0;scalar_upper:=256|}];
 contract_buffers:=[];contract_separations:=[]|}.
Example dynamic_origin_fact_is_generated_from_existing_contract:
 derive_parameter_facts Index64 context_cfg origin_schema 0[(5%nat,ScalarType Index)]=Some origin_facts.
Proof. reflexivity. Qed.
Example existing_contract_accepts_empty_reduction:
 input_contract_valid Index64 context_cfg[ScalarType Index]origin_schema[ScalarBinding(Bits Index 0)][].
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Example existing_contract_accepts_maximum_reduction:
 input_contract_valid Index64 context_cfg[ScalarType Index]origin_schema[ScalarBinding(Bits Index 256)][].
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Example generated_maximum_origin_has_no_caller_fact_premise:
 admission_environment_models Index64 context_cfg(execution_access_context context_thread)(listed_memory[])origin_facts
   (argument_environment[{|argument_identity:=5;argument_type:=ScalarType Index;argument_binding:=ScalarBinding(Bits Index 256)|}]).
Proof.
 eapply generated_argument_environment with(parameters:=[(5%nat,ScalarType Index)])(schema:=origin_schema)
   (values:=[ScalarBinding(Bits Index 256)])(entries:=[]).
 - exact existing_contract_accepts_maximum_reduction.
 - reflexivity.
 - reflexivity.
Qed.
Example existing_contract_refuses_count_257:
 check_input_contract Index64 context_cfg[ScalarType Index]origin_schema[ScalarBinding(Bits Index 257)][]=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_admitted_control_scope_is_inapplicable:
 original_index_originb Index64[(5%nat,AdmissionIndex(-1)257)]origin_prefix 5(OriginalAdmittedIndex(-1)257)=false.
Proof. reflexivity. Qed.
