From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding MixedOperands StructuredIR StaticTypes StaticOperations StaticStructured NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import ByteEncoding Memref LaunchContext.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition ni1:=NormalizedInteger 1 Signless.
Definition ni8:=NormalizedInteger 8 Signless.
Definition ni32:=NormalizedInteger 32 Signless.
Definition nview:=NormalizedMemref 32 GlobalSpace [None] NormalizedIdentity.
Definition view_type : memref_constraints :=
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[None];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition env : type_environment := fun id=>match id with
  | 0%nat | 1%nat=>Some (ScalarType (Integer W32)) | 2%nat=>Some (ScalarType (Integer W1))
  | 3%nat=>Some (ScalarType Index) | 4%nat=>Some (ScalarType (Integer W8))
  | 5%nat=>Some (MemrefType view_type) | _=>None end.
Definition source name operands results attrs : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attrs;
    primitive_region_count:=0;primitive_static_site:=7%N|}.
Definition accepted op : bool := match decode_normalized_primitive Index64 env op with Some _=>true | None=>false end.
Definition decoded op : option structured_instruction := match decode_normalized_primitive Index64 env op with Some (instruction,_)=>Some instruction | None=>None end.
Definition input32 := [(0%nat,ni32);(1%nat,ni32)].
Definition result32 := [(100%nat,ni32)].
Example all_binary_names : forallb (fun name=>accepted (source name input32 result32 []))
  ["arith.addi";"arith.subi";"arith.muli";"arith.divsi";"arith.divui";"arith.remsi";"arith.remui";
   "arith.andi";"arith.ori";"arith.xori";"arith.shli";"arith.shrsi";"arith.shrui"]=true.
Proof. vm_compute;reflexivity. Qed.
Example compare_name : accepted (source "arith.cmpi" input32 [(100%nat,ni1)] [("predicate",ComparisonPredicate SLt)])=true.
Proof. vm_compute;reflexivity. Qed.
Example all_cast_names : forallb accepted
  [source "arith.extsi" [(4%nat,ni8)] result32 [];source "arith.extui" [(4%nat,ni8)] result32 [];
   source "arith.trunci" [(0%nat,ni32)] [(100%nat,ni8)] [];
   source "arith.index_cast" [(3%nat,NormalizedIndex)] result32 [];
   source "arith.index_castui" [(0%nat,ni32)] [(100%nat,NormalizedIndex)] []]=true.
Proof. vm_compute;reflexivity. Qed.
Example select_name : accepted (source "arith.select" ((2%nat,ni1)::input32) result32 [])=true.
Proof. vm_compute;reflexivity. Qed.
Example constant_name : accepted (source "arith.constant" [] result32 [("value",IntegerLiteral 42 ni32)])=true.
Proof. vm_compute;reflexivity. Qed.
Example negative_integer_attribute : decoded (source "arith.constant" [] result32 [("value",IntegerLiteral (-1) ni32)])=
  Some (ScalarInstruction 100 (scalar_declaration (Constant 4294967295) [] (Integer W32) []) []).
Proof. vm_compute;reflexivity. Qed.
Example overflow_none : accepted (source "arith.addi" input32 result32 [("overflowFlags",IntegerOverflowFlags false false)])=true.
Proof. vm_compute;reflexivity. Qed.
Example overflow_nsw_rejected : accepted (source "arith.addi" input32 result32 [("overflowFlags",IntegerOverflowFlags true false)])=false.
Proof. vm_compute;reflexivity. Qed.
Example overflow_nuw_rejected : accepted (source "arith.muli" input32 result32 [("overflowFlags",IntegerOverflowFlags false true)])=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_property_rejected : accepted (source "arith.divui" input32 result32 [("exact",UnsupportedAttribute "unit")])=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_properties_rejected : accepted (source "arith.addi" input32 result32
  [("overflowFlags",IntegerOverflowFlags false false);("overflowFlags",IntegerOverflowFlags false false)])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_literal_type : accepted (source "arith.constant" [] result32 [("value",IntegerLiteral 42 ni8)])=false.
Proof. vm_compute;reflexivity. Qed.
Example comparison_missing_predicate : accepted (source "arith.cmpi" input32 [(100%nat,ni1)] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_operand_annotation : accepted (source "arith.addi" [(0%nat,ni8);(1%nat,ni32)] result32 [])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_result_annotation : accepted (source "arith.addi" input32 [(100%nat,ni8)] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_ssa_definition : accepted (source "arith.addi" input32 [(0%nat,ni32)] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_name_rejected : accepted (source "arith.addf" input32 result32 [])=false.
Proof. vm_compute;reflexivity. Qed.
Example primitive_region_rejected : accepted
  {|primitive_name:="arith.addi";primitive_operands:=input32;primitive_results:=result32;primitive_attributes:=[];
    primitive_region_count:=1;primitive_static_site:=7%N|}=false.
Proof. vm_compute;reflexivity. Qed.
Example load_name : decoded (source "memref.load" [(5%nat,nview);(3%nat,NormalizedIndex)] result32 [])=Some (LoadInstruction 100 5 [3]%nat).
Proof. vm_compute;reflexivity. Qed.
Example store_operand_order : decoded (source "memref.store" [(0%nat,ni32);(5%nat,nview);(3%nat,NormalizedIndex)] [] [])=Some (StoreInstruction 5 0 [3]%nat).
Proof. vm_compute;reflexivity. Qed.
Example swapped_store_operands_rejected : accepted (source "memref.store" [(5%nat,nview);(0%nat,ni32);(3%nat,NormalizedIndex)] [] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example memory_rank_rejected : accepted (source "memref.load" [(5%nat,nview);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex)] result32 [])=false.
Proof. vm_compute;reflexivity. Qed.
Example dim_name : decoded (source "memref.dim" [(5%nat,nview);(3%nat,NormalizedIndex)] [(100%nat,NormalizedIndex)] [])=Some (DimInstruction 100 5 3).
Proof. vm_compute;reflexivity. Qed.
Example memory_hints_rejected : accepted (source "memref.load" [(5%nat,nview);(3%nat,NormalizedIndex)] result32 [("nontemporal",UnsupportedAttribute "unit")])=false.
Proof. vm_compute;reflexivity. Qed.
Definition strided_view:=NormalizedMemref 32 GlobalSpace [None] (NormalizedStrided None [None]).
Example view_cast_name : accepted (source "memref.cast" [(5%nat,nview)] [(100%nat,strided_view)] [])=true.
Proof. vm_compute;reflexivity. Qed.
Definition mixed_attrs := [("static_offsets",StaticIndexArray [None]);("static_sizes",StaticIndexArray [Some 8]);("static_strides",StaticIndexArray [Some 1])].
Definition mixed_result:=NormalizedMemref 32 GlobalSpace [Some 8] (NormalizedStrided None [Some 1]).
Example subview_name : accepted (source "memref.subview" [(5%nat,nview);(3%nat,NormalizedIndex)] [(100%nat,mixed_result)] mixed_attrs)=true.
Proof. vm_compute;reflexivity. Qed.
Example mixed_subview_operand_order : decoded (source "memref.subview" [(5%nat,nview);(3%nat,NormalizedIndex)] [(100%nat,mixed_result)] mixed_attrs)=Some
  (SubViewInstruction 100 5 [DynamicIndex 3] [StaticIndex 8] [StaticIndex 1]
    {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=None;
      constraint_extents:=[Some 8];constraint_strides:=[Some 1];constraint_identity:=false|}).
Proof. vm_compute;reflexivity. Qed.
Example too_few_dynamic_operands : accepted (source "memref.subview" [(5%nat,nview)] [(100%nat,mixed_result)] mixed_attrs)=false.
Proof. vm_compute;reflexivity. Qed.
Example extra_dynamic_operands : accepted (source "memref.subview" [(5%nat,nview);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex)] [(100%nat,mixed_result)] mixed_attrs)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_dynamic_type : accepted (source "memref.subview" [(5%nat,nview);(0%nat,ni32)] [(100%nat,mixed_result)] mixed_attrs)=false.
Proof. vm_compute;reflexivity. Qed.
Example rank_reduction_rejected : accepted (source "memref.subview" [(5%nat,nview);(3%nat,NormalizedIndex)]
  [(100%nat,NormalizedMemref 32 GlobalSpace [] NormalizedIdentity)] mixed_attrs)=false.
Proof. vm_compute;reflexivity. Qed.
Example identity_axes : forallb (fun axis=>accepted (source "gpu.thread_id" [] [(100%nat,NormalizedIndex)] [("dimension",DimensionAttribute axis)])) [AxisX;AxisY;AxisZ]=true.
Proof. vm_compute;reflexivity. Qed.
Example all_identity_names : forallb (fun name=>accepted (source name [] [(100%nat,NormalizedIndex)] [("dimension",DimensionAttribute AxisX)]))
  ["gpu.thread_id";"gpu.block_id";"gpu.block_dim";"gpu.grid_dim"]=true.
Proof. vm_compute;reflexivity. Qed.
Example identity_upper_bound_rejected : accepted (source "gpu.thread_id" [] [(100%nat,NormalizedIndex)]
  [("dimension",DimensionAttribute AxisX);("upper_bound",UnsupportedAttribute "32")])=false.
Proof. vm_compute;reflexivity. Qed.
Example barrier_name : accepted (source "gpu.barrier" [] [] [])=true.
Proof. vm_compute;reflexivity. Qed.
Example barrier_operand_rejected : accepted (source "gpu.barrier" [(0%nat,ni32)] [] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_scalar_result_rejected : accepted (source "arith.addi" input32 [] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example two_scalar_results_rejected : accepted (source "arith.addi" input32 [(100%nat,ni32);(101%nat,ni32)] [])=false.
Proof. vm_compute;reflexivity. Qed.
Example store_result_rejected : accepted (source "memref.store" [(0%nat,ni32);(5%nat,nview);(3%nat,NormalizedIndex)] result32 [])=false.
Proof. vm_compute;reflexivity. Qed.
Example mixed_segmentation : decode_mixed_indices [Some 4;None;Some 8;None] [3;7;9]%nat=
  Some ([StaticIndex 4;DynamicIndex 3;StaticIndex 8;DynamicIndex 7],[9]%nat).
Proof. vm_compute;reflexivity. Qed.
Example primitive_name_count : List.length primitive_codes=52%nat.
Proof. vm_compute;reflexivity. Qed.
