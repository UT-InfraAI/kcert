From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes StaticStructured NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding Memref StaticAttributions.
From Kcert.Spec.target Require Import Launch.
From Kcert.Test.ir Require Import NormalizedPrimitiveRegression NormalizedStructuredRegression.
Import ListNotations.
Open Scope string_scope.
Definition function_source name symbol parameters returns workgroup private attrs count extra operands results body : normalized_function :=
 {|function_operation:=name;function_symbol:=symbol;function_parameters:=parameters;function_returns:=returns;
   function_workgroup:=workgroup;function_private:=private;function_attributes:=attrs;function_region_count:=count;
   function_extra_fields:=extra;function_operands:=operands;function_results:=results;function_body:=body|}.
Definition simple_function name symbol parameters returns workgroup private attrs body := function_source name symbol parameters returns workgroup private attrs 1 [] [] [] body.
Definition empty_kernel_body:=region [] (ending "gpu.return" []).
Definition empty_kernel attrs:=simple_function "gpu.func" "kernel0" [] [] [] [] attrs empty_kernel_body.
Definition kernel_attrs:=[("gpu.kernel",UnitDeclaration)].
Definition reference_body:=region [(0%nat,ni32)] (ending "func.return" [(0%nat,ni32)]).
Definition reference0:=simple_function "func.func" "reference0" [(0%nat,ni32)] [ni32] [] [] [] reference_body.
Definition accepted_function function:=match decode_normalized_function Index64 function with Some _=>true | None=>false end.
Definition global4:=NormalizedMemref 32 GlobalSpace [Some 4%Z] NormalizedIdentity.
Definition shared4:=NormalizedMemref 32 WorkgroupSpace [Some 4%Z] NormalizedIdentity.
Definition private4:=NormalizedMemref 8 PrivateSpace [Some 4%Z] NormalizedIdentity.
Definition attributed_body:=region [(0%nat,global4);(1%nat,shared4);(2%nat,private4)] (ending "gpu.return" []).
Definition attributed_kernel:=simple_function "gpu.func" "scratch0" [(0%nat,global4)] [] [(1%nat,shared4)] [(2%nat,private4)] kernel_attrs attributed_body.
Example reference_scalar_return : accepted_function reference0=true.
Proof. vm_compute;reflexivity. Qed.
Example kernel_void_return : accepted_function (empty_kernel kernel_attrs)=true.
Proof. vm_compute;reflexivity. Qed.
Example typed_static_attributions : accepted_function attributed_kernel=true.
Proof. vm_compute;reflexivity. Qed.
Example exact_attribution_translation : match decode_normalized_function Index64 attributed_kernel with
| Some decoded=>map (fun a=>(attribution_identity a,attribution_kind_id a,attribution_element a,attribution_offset a,attribution_extents a,attribution_strides a)) (decoded_function_attributions decoded)
| None=>[] end=[(1%nat,WorkgroupAttribution,Store32,0%Z,[4%Z],[1%Z]);(2%nat,PrivateAttribution,Store8,0%Z,[4%Z],[1%Z])].
Proof. vm_compute;reflexivity. Qed.
Example absent_kernel_marker : accepted_function (empty_kernel [])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_kernel_key : accepted_function (empty_kernel [("kernel",UnitDeclaration)])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_kernel_marker_type : accepted_function (empty_kernel [("gpu.kernel",StringDeclaration "true")])=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_function_attribute : accepted_function (empty_kernel (kernel_attrs++[("target",StringDeclaration "sm_80")]))=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_marker : accepted_function (empty_kernel (kernel_attrs++kernel_attrs))=false.
Proof. vm_compute;reflexivity. Qed.
Definition dims x y z:=I32DimensionsDeclaration [x;y;z].
Example known_launch_attributes : accepted_function (empty_kernel [("known_grid_size",dims 2 1 1);("gpu.kernel",UnitDeclaration);("sym_visibility",StringDeclaration "private");("known_block_size",dims 32 1 1)])=true.
Proof. vm_compute;reflexivity. Qed.
Example known_launch_preserved : match decode_normalized_function Index64 (empty_kernel (kernel_attrs++[("known_block_size",dims 32 1 1)])) with Some decoded=>property_known_block (decoded_function_properties decoded) | None=>None end=Some {|dim_x:=32;dim_y:=1;dim_z:=1|}.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_known_launch : accepted_function (empty_kernel (kernel_attrs++[("known_block_size",dims 32 1 1);("known_block_size",dims 64 1 1)]))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_known_launch_rank : accepted_function (empty_kernel (kernel_attrs++[("known_grid_size",I32DimensionsDeclaration [2%Z;1%Z])]))=false.
Proof. vm_compute;reflexivity. Qed.
Example known_launch_zero : accepted_function (empty_kernel (kernel_attrs++[("known_block_size",dims 0 1 1)]))=false.
Proof. vm_compute;reflexivity. Qed.
Example known_launch_negative : accepted_function (empty_kernel (kernel_attrs++[("known_grid_size",dims (-1) 1 1)]))=false.
Proof. vm_compute;reflexivity. Qed.
Example known_launch_i32_overflow : accepted_function (empty_kernel (kernel_attrs++[("known_grid_size",dims 2147483648 1 1)]))=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_visibility : accepted_function (empty_kernel (kernel_attrs++[("sym_visibility",StringDeclaration "hidden")]))=false.
Proof. vm_compute;reflexivity. Qed.
Example cluster_attribute_rejected : accepted_function (empty_kernel (kernel_attrs++[("known_cluster_size",dims 1 1 1)]))=false.
Proof. vm_compute;reflexivity. Qed.
Example reference_known_launch_namespaced : accepted_function (simple_function "func.func" "ref" [(0%nat,ni32)] [ni32] [] [] [("gpu.known_block_size",dims 32 1 1)] reference_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example reference_wrong_known_launch_key : accepted_function (simple_function "func.func" "ref" [(0%nat,ni32)] [ni32] [] [] [("known_block_size",dims 32 1 1)] reference_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example reference_memref_return_rejected : accepted_function (simple_function "func.func" "ref" [(0%nat,global4)] [global4] [] [] [] (region [(0%nat,global4)] (ending "func.return" [(0%nat,global4)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example kernel_result_rejected : accepted_function (simple_function "gpu.func" "k" [(0%nat,ni32)] [ni32] [] [] kernel_attrs (region [(0%nat,ni32)] (ending "gpu.return" [(0%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example reference_scratch_rejected : accepted_function (simple_function "func.func" "ref" [] [] [(1%nat,shared4)] [] [] (region [(1%nat,shared4)] (ending "func.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example dynamic_scratch_rejected : accepted_function (simple_function "gpu.func" "k" [] [] [(1%nat,NormalizedMemref 32 WorkgroupSpace [None] NormalizedIdentity)] [] kernel_attrs (region [(1%nat,NormalizedMemref 32 WorkgroupSpace [None] NormalizedIdentity)] (ending "gpu.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_scratch_space : accepted_function (simple_function "gpu.func" "k" [] [] [(1%nat,global4)] [] kernel_attrs (region [(1%nat,global4)] (ending "gpu.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example scalar_scratch_rejected : accepted_function (simple_function "gpu.func" "k" [] [] [(1%nat,ni32)] [] kernel_attrs (region [(1%nat,ni32)] (ending "gpu.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example scratch_dynamic_offset : decode_static_attribution Index64 WorkgroupAttribution (1%nat,NormalizedMemref 32 WorkgroupSpace [Some 4%Z] (NormalizedStrided None [Some 1%Z]))=None.
Proof. vm_compute;reflexivity. Qed.
Example scratch_dynamic_stride : decode_static_attribution Index64 PrivateAttribution (1%nat,NormalizedMemref 8 PrivateSpace [Some 4%Z] (NormalizedStrided (Some 0%Z) [None]))=None.
Proof. vm_compute;reflexivity. Qed.
Example caller_scratch_parameter_rejected : accepted_function (simple_function "gpu.func" "k" [(0%nat,shared4)] [] [] [] kernel_attrs (region [(0%nat,shared4)] (ending "gpu.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_entry_argument_type : accepted_function (simple_function "func.func" "ref" [(0%nat,ni32)] [ni32] [] [] [] (region [(0%nat,ni8)] (ending "func.return" [(0%nat,ni8)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_entry_argument_identity : accepted_function (simple_function "func.func" "ref" [(0%nat,ni32)] [ni32] [] [] [] (region [(1%nat,ni32)] (ending "func.return" [(1%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_entry_arguments : accepted_function (simple_function "gpu.func" "k" [(0%nat,ni32);(0%nat,ni32)] [] [] [] kernel_attrs (region [(0%nat,ni32);(0%nat,ni32)] (ending "gpu.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example function_capture_rejected : accepted_function (simple_function "func.func" "ref" [] [ni32] [] [] [] (region [] (ending "func.return" [(0%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example reordered_attribution_arguments : accepted_function (simple_function "gpu.func" "k" [(0%nat,global4)] [] [(1%nat,shared4)] [(2%nat,private4)] kernel_attrs (region [(0%nat,global4);(2%nat,private4);(1%nat,shared4)] (ending "gpu.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_function_operation : accepted_function (simple_function "llvm.func" "k" [] [] [] [] kernel_attrs empty_kernel_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_function_symbol : accepted_function (simple_function "gpu.func" "" [] [] [] [] kernel_attrs empty_kernel_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example extra_function_field : accepted_function (function_source "gpu.func" "k" [] [] [] [] kernel_attrs 1 ["arg_attrs"] [] [] empty_kernel_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_function_region_count : accepted_function (function_source "gpu.func" "k" [] [] [] [] kernel_attrs 0 [] [] [] empty_kernel_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example function_operands_rejected : accepted_function (function_source "gpu.func" "k" [] [] [] [] kernel_attrs 1 [] [0]%nat [] empty_kernel_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example function_operation_results_rejected : accepted_function (function_source "gpu.func" "k" [] [] [] [] kernel_attrs 1 [] [] [0]%nat empty_kernel_body)=false.
Proof. vm_compute;reflexivity. Qed.
Definition envelope name regions blocks arguments extra : normalized_envelope_header := {|envelope_operation:=name;envelope_region_count:=regions;envelope_block_count:=blocks;envelope_block_arguments:=arguments;envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=extra|}.
Definition gpu_module name attrs functions : normalized_gpu_module := {|gpu_module_header:=envelope "gpu.module" 1 1 [] [];gpu_module_symbol:=name;gpu_module_attributes:=attrs;gpu_module_functions:=functions|}.
Definition root symbol attrs items : normalized_module := {|module_header:=envelope "builtin.module" 1 1 [] [];module_symbol:=symbol;module_attributes:=attrs;module_items:=items|}.
Definition accepted_module source:=match decode_normalized_module Index64 source with Some _=>true | None=>false end.
Definition kernel0:=empty_kernel kernel_attrs.
Definition valid_root:=root None [("gpu.container_module",UnitDeclaration)] [ReferenceModuleItem reference0;GpuModuleItem (gpu_module "device" [] [kernel0;attributed_kernel])].
Example complete_module : accepted_module valid_root=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_gpu_function_symbols : accepted_module (root None [] [GpuModuleItem (gpu_module "device" [] [kernel0;kernel0])])=false.
Proof. vm_compute;reflexivity. Qed.
Example scoped_equal_function_symbols : accepted_module (root None [] [GpuModuleItem (gpu_module "device0" [] [kernel0]);GpuModuleItem (gpu_module "device1" [] [kernel0])])=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_top_symbols : accepted_module (root None [] [GpuModuleItem (gpu_module "reference0" [] [kernel0]);ReferenceModuleItem reference0])=false.
Proof. vm_compute;reflexivity. Qed.
Example reference_inside_gpu_rejected : accepted_module (root None [] [GpuModuleItem (gpu_module "device" [] [reference0])])=false.
Proof. vm_compute;reflexivity. Qed.
Example gpu_entry_outside_gpu_module : accepted_module (root None [] [ReferenceModuleItem kernel0])=false.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_top_operation : accepted_module (root None [] [UnsupportedModuleItem "llvm.mlir.global"])=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_gpu_target_attribute : accepted_module (root None [] [GpuModuleItem (gpu_module "device" [("targets",UnsupportedDeclaration "nvvm.target")] [kernel0])])=false.
Proof. vm_compute;reflexivity. Qed.
Example gpu_container_attribute_wrong_parent : accepted_module (root None [] [GpuModuleItem (gpu_module "device" [("gpu.container_module",UnitDeclaration)] [kernel0])])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_root_container_marker : accepted_module (root None [("gpu.container_module",StringDeclaration "true")] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_gpu_symbol : accepted_module (root None [] [GpuModuleItem (gpu_module "" [] [kernel0])])=false.
Proof. vm_compute;reflexivity. Qed.
Example anonymous_visibility_rejected : accepted_module (root None [("sym_visibility",StringDeclaration "private")] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example named_module_visibility : accepted_module (root (Some "root") [("sym_visibility",StringDeclaration "private")] [GpuModuleItem (gpu_module "device" [("sym_visibility",StringDeclaration "nested")] [kernel0])])=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_module_block_count : envelope_header_check "builtin.module" (envelope "builtin.module" 1 2 [] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example module_block_arguments : envelope_header_check "gpu.module" (envelope "gpu.module" 1 1 [(0%nat,ni32)] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_module_field : envelope_header_check "gpu.module" (envelope "gpu.module" 1 1 [] ["target"])=false.
Proof. vm_compute;reflexivity. Qed.
Example decoded_function_typing_evidence : forall decoded,decode_normalized_function Index64 attributed_kernel=Some decoded ->
 region_typed Index64 (decoded_local_environment (decoded_function_region decoded)) ReturnExit [] (decoded_body (decoded_function_region decoded)).
Proof. intros decoded H;pose proof (decode_normalized_function_sound _ _ _ H) as Hc.
 pose proof (normalized_function_typed _ _ _ Hc) as Ht. rewrite (normalized_kernel_returns_void _ _ _ Hc) in Ht;[exact Ht|].
 unfold decode_normalized_function in H;vm_compute in H;inversion H;reflexivity. Qed.
Example complete_module_correspondence : forall decoded,decode_normalized_module Index64 valid_root=Some decoded -> normalized_module_corresponds Index64 valid_root decoded.
Proof. intros;apply decode_normalized_module_sound;assumption. Qed.
