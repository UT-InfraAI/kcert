(** Real original-based owned initialization attaches immutable caller values
    and fresh scratch bindings to the selected physical participant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory LaunchContext Invocation Interleaving Barrier ThreadStep.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression ParallelHalfDotRewriteRegression.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
From Kcert.Domains.halfdot Require Import ActualOriginalOwnedEntry.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation pd_source := (pd_source (product_cap:=ProductCap128)).
Definition owned_origin_regression_shape:launch_shape:=
 {|launch_grid:={|dim_x:=16;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition owned_origin_regression(count:Z):option(launch_context*runtime_environment).
Proof.
 destruct(pd_source 32 16 1[13%nat;2%nat;8%nat]Kcert.Test.ir.ParallelHalfDotRewriteRegression.awq_input_module)as[source|];[|exact None].
 destruct(certify_owned_source_preparation awq_target source awq_selector owned_origin_regression_shape)as[preparation|];[|exact None].
 set(plan:=owned_preparation_candidate _ _ _ _ preparation).
 set(caller:=operand_entries operand_x_raw false).
 destruct(check_finite_memory(settings_memory(baseline_settings awq_target owned_origin_regression_shape))caller)eqn:Finite;[|exact None].
 destruct(caller_globalsb caller)eqn:Global;[|exact None].
 destruct(initialize_owned_candidate _ _ _ plan caller Finite Global(baseline_barriers(selected_contract awq_target))(operand_values count))
 as[initial|reason| |reason|reason];[|exact None|exact None|exact None|exact None].
 destruct(nth_error(collective_threads initial)295)as[thread|];[|exact None].
 destruct(thread_state(collective_thread thread))as[expected types body env continuation|];[|exact None].
 exact(Some(thread_context(collective_thread thread),env)).
Defined.

Example actual_zero_count_owned_member_keeps_source_arguments:
 match owned_origin_regression 0 with Some(physical,env)=>
 gpu_identity_value physical GpuBlockId AxisX=9 /\gpu_identity_value physical GpuBlockId AxisY=0 /\
 env 5%nat=Some(ScalarBinding(Bits Index 0)) /\env 6%nat=Some(ScalarBinding(Bits Index 1))|None=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example actual_interleaved_count_owned_member_keeps_source_arguments:
 match owned_origin_regression 64 with Some(physical,env)=>
 gpu_identity_value physical GpuBlockId AxisX=9 /\gpu_identity_value physical GpuThreadId AxisX=7 /\
 env 5%nat=Some(ScalarBinding(Bits Index 64))|None=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example actual_maximum_count_owned_member_keeps_source_arguments:
 match owned_origin_regression 256 with Some(_,env)=>
 env 5%nat=Some(ScalarBinding(Bits Index 256)) /\env 6%nat=Some(ScalarBinding(Bits Index 1))|None=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Example actual_owned_origin_attaches_scratch_without_replacing_input_views:
 match owned_origin_regression 64 with Some(_,env)=>
 env 3%nat=Some(FloatingMemrefBinding Binary16(operand_view 3 Store16 256)) /\
 match env 60%nat,env 61%nat with
 |Some(FloatingMemrefBinding Binary32 partial),Some(MemrefBinding flag)=>
 view_space partial=WorkgroupSpace /\view_extents partial=[32] /\view_space flag=WorkgroupSpace /\view_extents flag=[32]
 |_,_=>False end|None=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
