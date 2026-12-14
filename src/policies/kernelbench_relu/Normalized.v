(** * Checked normalized declarations for the fixed-shape ReLU registry. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingValue FloatingOps FloatingConversions StructuredIR
  NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref LaunchContext NormalizedInvocation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Policies.kernelbench_relu Require Import Program Model.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Definition relu_normalized_memref :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some relu_count] NormalizedIdentity.
Definition relu_normalized_parameters :=
  [(0%nat,relu_normalized_memref);(1%nat,relu_normalized_memref)].
Definition relu_normalized_operation name operands results attrs : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
    primitive_attributes:=attrs;primitive_region_count:=0;primitive_static_site:=0|}.
Definition relu_normalized_constant id value := relu_normalized_operation "arith.constant" []
  [(id,NormalizedIndex)] [("value",IntegerLiteral value NormalizedIndex)].
Definition relu_normalized_binary name id left right := relu_normalized_operation name
  [(left,NormalizedIndex);(right,NormalizedIndex)] [(id,NormalizedIndex)] [].
Definition relu_normalized_item program item :=
  [relu_normalized_constant (relu_item_id item 0) (Z.of_nat item*relu_threads program);
   relu_normalized_binary "arith.addi" (relu_item_id item 1) 6 (relu_item_id item 0);
   relu_normalized_operation "memref.load"
     [(0%nat,relu_normalized_memref);(relu_item_id item 1,NormalizedIndex)]
     [(relu_item_id item 2,NormalizedFloating Binary32)] [];
   relu_normalized_operation "arith.cmpf"
     [(relu_item_id item 2,NormalizedFloating Binary32);(7%nat,NormalizedFloating Binary32)]
     [(relu_item_id item 3,NormalizedInteger 1 Signless)]
     [("predicate",FloatingAttribute (FloatingPredicate FloatOrderedLessEqual))];
   relu_normalized_operation "arith.select"
     [(relu_item_id item 3,NormalizedInteger 1 Signless);(7%nat,NormalizedFloating Binary32);
      (relu_item_id item 2,NormalizedFloating Binary32)]
     [(relu_item_id item 4,NormalizedFloating Binary32)] [];
   relu_normalized_operation "memref.store"
     [(relu_item_id item 4,NormalizedFloating Binary32);(1%nat,relu_normalized_memref);
      (relu_item_id item 1,NormalizedIndex)] [] []].
Definition relu_normalized_instructions program :=
  [relu_normalized_operation "gpu.block_id" [] [(2%nat,NormalizedIndex)] [("dimension",DimensionAttribute AxisX)];
   relu_normalized_operation "gpu.thread_id" [] [(3%nat,NormalizedIndex)] [("dimension",DimensionAttribute AxisX)];
   relu_normalized_constant 4 (relu_threads program*relu_items_count program);
   relu_normalized_binary "arith.muli" 5 2 4;
   relu_normalized_binary "arith.addi" 6 5 3;
   relu_normalized_operation "arith.constant" [] [(7%nat,NormalizedFloating Binary32)]
     [("value",FloatingAttribute (FloatingLiteral 0 (NormalizedFloating Binary32)))]] ++
  List.concat (map (relu_normalized_item program) (seq 0 (relu_items_nat program))).
Definition relu_normalized_body program :=
  fold_right (fun operation tail=>NormalizedDo (NormalizedPrimitiveInstruction operation) tail)
    (NormalizedEnd (relu_normalized_operation "gpu.return" [] [] [])) (relu_normalized_instructions program).
Definition relu_normalized_function program : normalized_function :=
  {|function_operation:="gpu.func";function_symbol:="relu";
    function_parameters:=relu_normalized_parameters;function_returns:=[];
    function_workgroup:=[];function_private:=[];
    function_attributes:=[("gpu.kernel",UnitDeclaration);
      ("known_grid_size",I32DimensionsDeclaration [relu_grid program;1%Z;1%Z]);
      ("known_block_size",I32DimensionsDeclaration [relu_threads program;1%Z;1%Z])];
    function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
    function_body:=NormalizedRegion {|normalized_block_count:=1;
      normalized_block_arguments:=relu_normalized_parameters;normalized_region_attributes:=[]|}
      (relu_normalized_body program)|}.
Definition relu_envelope name : normalized_envelope_header :=
  {|envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;
    envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition relu_module program : normalized_module :=
  {|module_header:=relu_envelope "builtin.module";module_symbol:=None;
    module_attributes:=[("gpu.container_module",UnitDeclaration)];
    module_items:=[GpuModuleItem {|gpu_module_header:=relu_envelope "gpu.module";
      gpu_module_symbol:="device";gpu_module_attributes:=[];
      gpu_module_functions:=[relu_normalized_function program]|}]|}.
Definition relu_selector : kernel_selector :=
  {|selector_module:="device";selector_function:="relu"|}.

Theorem relu_normalized_selection : forall program,exists module kernel,
  decode_normalized_module Index64 (relu_module program)=Some module /\
  select_decoded_kernel module relu_selector=Some kernel /\
  decoded_body (decoded_function_region kernel)=relu_body program /\
  decoded_function_parameters kernel=relu_parameters /\
  decoded_function_attributions kernel=[] /\ decoded_function_symbol kernel="relu" /\
  function_launch_check kernel (relu_shape program)=true /\
  decoded_argument_ids (decoded_function_region kernel)=map fst relu_parameters /\
  decoded_argument_types (decoded_function_region kernel)=map snd relu_parameters.
Proof. intros [block items];destruct block,items;vm_compute;eexists;eexists;repeat split;reflexivity. Qed.

Definition relu_normalized_check program :=
  match decode_normalized_module Index64 (relu_module program) with Some _=>true | None=>false end.
Theorem relu_normalized_checked : forall program,relu_normalized_check program=true.
Proof.
  intros program;destruct (relu_normalized_selection program) as [module [kernel [E _]]].
  unfold relu_normalized_check;rewrite E;reflexivity.
Qed.
Theorem relu_normalized_correspondence : forall program module,
  decode_normalized_module Index64 (relu_module program)=Some module ->
  normalized_module_corresponds Index64 (relu_module program) module.
Proof. intros;apply decode_normalized_module_sound;assumption. Qed.
