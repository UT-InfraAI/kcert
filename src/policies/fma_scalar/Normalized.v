(** * Checked normalized MLIR declarations and universal FMA initialization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingValue StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref ThreadStep Interleaving Barrier SingleThread FiniteMemory KernelArguments StaticAttributions AttributedInvocation NormalizedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier MemoryLayout Baseline.
From Kcert.Policies.fma_scalar Require Import Model.
Import ListNotations.
Open Scope list_scope.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition fma_normalized_parameters format :=
  [(0%nat,NormalizedFloatingMemref format GlobalSpace [Some 1] NormalizedIdentity);
   (1%nat,NormalizedFloating format);(2%nat,NormalizedFloating format);(3%nat,NormalizedFloating format);(4%nat,NormalizedIndex)].
Definition fma_normalized_op name operands results : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=0|}.
Definition fma_normalized_body format :=
  NormalizedDo (NormalizedPrimitiveInstruction (fma_normalized_op "math.fma"
    [(1%nat,NormalizedFloating format);(2%nat,NormalizedFloating format);(3%nat,NormalizedFloating format)] [(5%nat,NormalizedFloating format)]))
  (NormalizedDo (NormalizedPrimitiveInstruction (fma_normalized_op "memref.store"
    [(5%nat,NormalizedFloating format);(0%nat,NormalizedFloatingMemref format GlobalSpace [Some 1] NormalizedIdentity);(4%nat,NormalizedIndex)] []))
  (NormalizedEnd (fma_normalized_op "gpu.return" [] []))).
Definition fma_normalized_function format : normalized_function :=
  {|function_operation:="gpu.func";function_symbol:="fma_scalar";function_parameters:=fma_normalized_parameters format;
    function_returns:=[];function_workgroup:=[];function_private:=[];
    function_attributes:=[("gpu.kernel",UnitDeclaration);("known_grid_size",I32DimensionsDeclaration [1;1;1]);("known_block_size",I32DimensionsDeclaration [1;1;1])];
    function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
    function_body:=NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=fma_normalized_parameters format;
      normalized_region_attributes:=[]|} (fma_normalized_body format)|}.
Definition fma_envelope name : normalized_envelope_header := {|envelope_operation:=name;envelope_region_count:=1;
  envelope_block_count:=1;envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition fma_module format : normalized_module :=
  {|module_header:=fma_envelope "builtin.module";module_symbol:=None;module_attributes:=[("gpu.container_module",UnitDeclaration)];
    module_items:=[GpuModuleItem {|gpu_module_header:=fma_envelope "gpu.module";gpu_module_symbol:="device";
      gpu_module_attributes:=[];gpu_module_functions:=[fma_normalized_function format]|}]|}.
Definition fma_selector : kernel_selector := {|selector_module:="device";selector_function:="fma_scalar"|}.
Definition fma_input format x y z : normalized_invocation_input :=
  {|input_shape:=fma_shape;input_contexts:=[fma_context];input_values:=fma_values format x y z;
    input_caller:=fma_entries format;input_instances:=[]|}.
Theorem fma_normalized_selection : forall format,exists module kernel,
  decode_normalized_module Index64 (fma_module format)=Some module /\ select_decoded_kernel module fma_selector=Some kernel /\
  decoded_body (decoded_function_region kernel)=fma_body format /\ decoded_function_parameters kernel=fma_parameters format /\
  decoded_function_attributions kernel=[] /\ decoded_function_symbol kernel="fma_scalar" /\ function_launch_check kernel fma_shape=true /\
  decoded_argument_ids (decoded_function_region kernel)=map fst (fma_parameters format) /\
  decoded_argument_types (decoded_function_region kernel)=map snd (fma_parameters format).
Proof. intros [];vm_compute;eexists;eexists;repeat split;reflexivity. Qed.
Lemma fma_invocation_initialized : forall format x y z,fma_input_valid format x y z ->
  initialize_attributed_invocation fma_settings a100_barrier_capabilities (fma_body format) [fma_context] (fma_parameters format)
    (fma_values format x y z) (fma_entries format) [] []=Returned (fma_initial format x y z).
Proof.
  intros format x y z [Hx [Hy Hz]];apply floating_raw_validb_spec in Hx;apply floating_raw_validb_spec in Hy;apply floating_raw_validb_spec in Hz.
  destruct format;cbv -[floating_raw_validb];rewrite Hx,Hy,Hz;reflexivity.
Qed.
Lemma fma_initial_bindings_checked : forall format x y z kernel,
  decoded_argument_ids (decoded_function_region kernel)=map fst (fma_parameters format) ->
  decoded_argument_types (decoded_function_region kernel)=map snd (fma_parameters format) -> fma_input_valid format x y z ->
  initial_bindings_check Index64 kernel (fma_initial format x y z)=true.
Proof.
  intros format x y z kernel Eids Etypes [Hx [Hy Hz]].
  unfold initial_bindings_check;cbn [fma_initial fma_state single_thread_state collective_threads forallb initial_thread_binding_check
    single_thread collective_thread thread_state initial_thread_control].
  rewrite Eids,Etypes;apply floating_raw_validb_spec in Hx;apply floating_raw_validb_spec in Hy;apply floating_raw_validb_spec in Hz.
  destruct format;cbv -[floating_raw_validb];rewrite Hx,Hy,Hz;reflexivity.
Qed.
Theorem fma_invocation_prepared : forall device format `{Harith : floating_arithmetic_format format} x y z digest receipt,
  fma_input_valid format x y z ->
  check_target_request (a100_floating_default_target device) fma_shape [] 0 "fma_scalar" digest receipt=true ->
  exists prepared,prepare_normalized_invocation (a100_floating_default_target device) (fma_module format) fma_selector
    (fma_input format x y z) 0 digest receipt=Returned prepared /\ prepared_initial prepared=fma_initial format x y z.
Proof.
  intros device format Harith x y z digest receipt Hi Ht.
  destruct (fma_normalized_selection format) as [module [kernel [Em [Ek [Ebody [Eparams [Eattrs [Ename [Elaunch [Eids Etypes]]]]]]]]]].
  unfold prepare_normalized_invocation.
  cbn [a100_floating_default_target selected_contract a100_floating_baseline_contract baseline_launch a100_launch_limits launch_index_width].
  rewrite Em,Ek;cbn [fma_input input_shape input_contexts input_values input_caller input_instances].
  rewrite Elaunch,Eattrs,Ename,Ht,Ebody,Eparams.
  assert (Ep:check_target_program (a100_floating_default_target device) (fma_body format) (fma_parameters format) []=true).
  { destruct format;first [reflexivity|discriminate Harith]. }
  rewrite Ep;cbn [andb].
  change (exists prepared,bind_execution (initialize_attributed_invocation fma_settings a100_barrier_capabilities (fma_body format)
      [fma_context] (fma_parameters format) (fma_values format x y z) (fma_entries format) [] [])
    (fun initial=>if initial_bindings_check Index64 kernel initial then Returned
      {|prepared_module:=module;prepared_kernel:=kernel;prepared_initial:=initial|} else Unsupported "runtime entry signature")=Returned prepared /\
    prepared_initial prepared=fma_initial format x y z).
  rewrite fma_invocation_initialized by exact Hi;cbn [bind_execution].
  rewrite (fma_initial_bindings_checked _ _ _ _ _ Eids Etypes Hi);eexists;split;reflexivity.
Qed.
