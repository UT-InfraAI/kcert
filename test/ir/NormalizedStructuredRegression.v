From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes StaticStructured NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Test.ir Require Import NormalizedPrimitiveRegression.
Import ListNotations.
Open Scope string_scope.
Definition header count arguments attrs : normalized_block_header :=
  {|normalized_block_count:=count;normalized_block_arguments:=arguments;normalized_region_attributes:=attrs|}.
Definition region arguments body:=NormalizedRegion (header 1 arguments []) body.
Definition ending name values:=NormalizedEnd (source name values [] []).
Definition yield32:=ending "scf.yield" [(0%nat,ni32)].
Definition branch32:=region [] yield32.
Definition structured_source name count operands results attrs : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attrs;
    primitive_region_count:=count;primitive_static_site:=7%N|}.
Definition if_header:=structured_source "scf.if" 2 [(2%nat,ni1)] result32 [].
Definition if32:=NormalizedIfInstruction if_header branch32 branch32.
Definition accepted_instruction instruction := match decode_normalized_instruction Index64 env instruction with Some _=>true | None=>false end.
Definition accepted_region parent expected returns body := match decode_normalized_region Index64 parent expected returns body with Some _=>true | None=>false end.
Definition translated_instruction instruction := match decode_normalized_instruction Index64 env instruction with Some (decoded,_)=>Some decoded | None=>None end.
Definition translated_region parent expected returns body := match decode_normalized_region Index64 parent expected returns body with Some decoded=>Some (decoded_body decoded) | None=>None end.
Example if_translation : translated_instruction if32=Some (IfInstruction 2 [100]%nat [ScalarType (Integer W32)] (RegionEnd YieldExit [0]%nat) (RegionEnd YieldExit [0]%nat)).
Proof. vm_compute;reflexivity. Qed.
Example false_branch_type_rejected : accepted_instruction
  (NormalizedIfInstruction if_header branch32 (region [] (ending "scf.yield" [(4%nat,ni8)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example condition_type_rejected : accepted_instruction
  (NormalizedIfInstruction (structured_source "scf.if" 2 [(0%nat,ni32)] result32 []) branch32 branch32)=false.
Proof. vm_compute;reflexivity. Qed.
Example condition_arity_rejected : accepted_instruction
  (NormalizedIfInstruction (structured_source "scf.if" 2 [(2%nat,ni1);(2%nat,ni1)] result32 []) branch32 branch32)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_if_region_count : accepted_instruction
  (NormalizedIfInstruction (structured_source "scf.if" 1 [(2%nat,ni1)] result32 []) branch32 branch32)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_structured_name : accepted_instruction
  (NormalizedIfInstruction (structured_source "arith.select" 2 [(2%nat,ni1)] result32 []) branch32 branch32)=false.
Proof. vm_compute;reflexivity. Qed.
Example if_block_arguments_rejected : accepted_instruction
  (NormalizedIfInstruction if_header (region [(10%nat,ni32)] (ending "scf.yield" [(10%nat,ni32)])) branch32)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_branch_terminator : accepted_instruction
  (NormalizedIfInstruction if_header branch32 (region [] (ending "func.return" [(0%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Definition loop_header:=structured_source "scf.for" 1
  [(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(0%nat,ni32)] result32 [].
Definition loop_body:=region [(10%nat,NormalizedIndex);(11%nat,ni32)]
  (NormalizedDo (NormalizedPrimitiveInstruction (source "arith.addi" [(11%nat,ni32);(0%nat,ni32)] [(12%nat,ni32)] []))
    (ending "scf.yield" [(12%nat,ni32)])).
Definition loop32:=NormalizedForInstruction loop_header loop_body.
Example scalar_carried_loop : accepted_instruction loop32=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_induction_type : accepted_instruction (NormalizedForInstruction loop_header
  (region [(10%nat,ni32);(11%nat,ni32)] (ending "scf.yield" [(11%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_induction_argument : accepted_instruction (NormalizedForInstruction loop_header
  (region [(11%nat,ni32)] (ending "scf.yield" [(11%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_loop_arguments : accepted_instruction (NormalizedForInstruction loop_header
  (region [(10%nat,NormalizedIndex);(10%nat,ni32)] (ending "scf.yield" [(10%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_argument_capture_rejected : accepted_instruction (NormalizedForInstruction loop_header
  (region [(3%nat,NormalizedIndex);(11%nat,ni32)] (ending "scf.yield" [(11%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_loop_initial_type : accepted_instruction (NormalizedForInstruction
  (structured_source "scf.for" 1 [(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(4%nat,ni8)] result32 []) loop_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_unsigned_comparison_rejected : accepted_instruction (NormalizedForInstruction
  (structured_source "scf.for" 1 [(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(0%nat,ni32)] result32 [("unsignedCmp",UnsupportedAttribute "unit")]) loop_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_loop_yield_type : accepted_instruction (NormalizedForInstruction loop_header
  (region [(10%nat,NormalizedIndex);(11%nat,ni32)] (ending "scf.yield" [(4%nat,ni8)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_loop_region_count : accepted_instruction (NormalizedForInstruction
  (structured_source "scf.for" 2 [(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(0%nat,ni32)] result32 []) loop_body)=false.
Proof. vm_compute;reflexivity. Qed.
Definition memref_loop:=NormalizedForInstruction
  (structured_source "scf.for" 1 [(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(5%nat,nview)] [(100%nat,nview)] [])
  (region [(10%nat,NormalizedIndex);(11%nat,nview)]
    (NormalizedDo (NormalizedPrimitiveInstruction (source "memref.load" [(11%nat,nview);(10%nat,NormalizedIndex)] [(12%nat,ni32)] []))
      (ending "scf.yield" [(11%nat,nview)]))).
Example memref_carried_loop : accepted_instruction memref_loop=true.
Proof. vm_compute;reflexivity. Qed.
Definition nested_branch:=region []
  (NormalizedDo (NormalizedForInstruction
    (structured_source "scf.for" 1 [(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(3%nat,NormalizedIndex);(0%nat,ni32)] [(20%nat,ni32)] []) loop_body)
    (ending "scf.yield" [(20%nat,ni32)])).
Example nested_if_loop : accepted_instruction (NormalizedIfInstruction if_header nested_branch branch32)=true.
Proof. vm_compute;reflexivity. Qed.
Example loop_locals_do_not_escape : accepted_region env FunctionTerminator [ScalarType (Integer W32)]
  (region [] (NormalizedDo loop32 (ending "func.return" [(12%nat,ni32)])))=false.
Proof. vm_compute;reflexivity. Qed.
Example declared_loop_result_escapes : accepted_region env FunctionTerminator [ScalarType (Integer W32)]
  (region [] (NormalizedDo loop32 (ending "func.return" result32)))=true.
Proof. vm_compute;reflexivity. Qed.
Example function_return_translation : translated_region empty_type_environment FunctionTerminator [ScalarType (Integer W32)]
  (region [(0%nat,ni32)] (ending "func.return" [(0%nat,ni32)]))=Some (RegionEnd ReturnExit [0]%nat).
Proof. vm_compute;reflexivity. Qed.
Example kernel_return_translation : translated_region env KernelTerminator [] (region [] (ending "gpu.return" []))=Some (RegionEnd ReturnExit []).
Proof. vm_compute;reflexivity. Qed.
Example kernel_return_values_rejected : accepted_region env KernelTerminator [] (region [] (ending "gpu.return" [(0%nat,ni32)]))=false.
Proof. vm_compute;reflexivity. Qed.
Example crossed_return_kind_rejected : accepted_region env KernelTerminator [] (region [] (ending "func.return" []))=false.
Proof. vm_compute;reflexivity. Qed.
Example top_level_yield_rejected : accepted_region env FunctionTerminator [] (region [] (ending "scf.yield" []))=false.
Proof. vm_compute;reflexivity. Qed.
Example multiblock_region_rejected : accepted_region env KernelTerminator []
  (NormalizedRegion (header 2 [] []) (ending "gpu.return" []))=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_region_rejected : accepted_region env KernelTerminator []
  (NormalizedRegion (header 0 [] []) (ending "gpu.return" []))=false.
Proof. vm_compute;reflexivity. Qed.
Example region_attributes_rejected : accepted_region env KernelTerminator []
  (NormalizedRegion (header 1 [] [("unknown",UnsupportedAttribute "unit")]) (ending "gpu.return" []))=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_instruction_rejected : accepted_region env FunctionTerminator []
  (region [] (NormalizedDo (UnsupportedStructuredInstruction "scf.while") (ending "func.return" [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_return_annotation_rejected : accepted_region env FunctionTerminator [ScalarType (Integer W8)]
  (region [] (ending "func.return" [(0%nat,ni8)]))=false.
Proof. vm_compute;reflexivity. Qed.
Example terminator_results_rejected : accepted_region env FunctionTerminator [ScalarType (Integer W32)]
  (region [] (NormalizedEnd (source "func.return" [(0%nat,ni32)] [(100%nat,ni32)] [])))=false.
Proof. vm_compute;reflexivity. Qed.
Example terminator_attributes_rejected : accepted_region env FunctionTerminator [ScalarType (Integer W32)]
  (region [] (NormalizedEnd (source "func.return" [(0%nat,ni32)] [] [("unknown",UnsupportedAttribute "unit")])) )=false.
Proof. vm_compute;reflexivity. Qed.
Example if_typed_correspondence : exists instruction final,
  normalized_instruction_corresponds Index64 env if32 instruction final /\ instruction_typed Index64 env instruction final.
Proof.
  assert (E:exists instruction final,decode_normalized_instruction Index64 env if32=Some (instruction,final)).
  { destruct (decode_normalized_instruction Index64 env if32) as [[instruction final]|] eqn:E.
    - exists instruction,final;reflexivity.
    - vm_compute in E;discriminate. }
  destruct E as [instruction [final E]];exists instruction,final.
  pose proof (decode_normalized_instruction_sound _ _ _ _ _ E) as H;split;[exact H|exact (normalized_instruction_typed _ _ _ _ _ H)].
Qed.
