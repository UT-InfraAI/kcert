(** Ordered scalar carry lists in checked loop metadata, decoding, and text. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes FloatingValue StructuredIR StaticTypes NormalizedTypes NormalizedPrimitive NormalizedStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Emit Require Import NormalizedPrinter ScalarCarries.
Import ListNotations.
Open Scope string_scope.
Definition two_carry_for : normalized_primitive :=
  {|primitive_name:="scf.for";primitive_operands:=[(0%nat,NormalizedIndex);(1%nat,NormalizedIndex);(2%nat,NormalizedIndex);
    (3%nat,NormalizedFloating Binary16);(4%nat,NormalizedInteger 1 Signless)];
    primitive_results:=[(15%nat,NormalizedFloating Binary16);(16%nat,NormalizedInteger 1 Signless)];
    primitive_attributes:=[];primitive_region_count:=1;primitive_static_site:=0|}.
Definition two_carry_shape := {|scalar_for_lower:=0;scalar_for_upper:=1;scalar_for_step:=2;
  scalar_for_initial:=[(3%nat,NormalizedFloating Binary16);(4%nat,NormalizedInteger 1 Signless)];
  scalar_for_results:=[(15%nat,NormalizedFloating Binary16);(16%nat,NormalizedInteger 1 Signless)]|}.
Definition two_carry_yield : normalized_primitive := {|primitive_name:="scf.yield";
  primitive_operands:=[(6%nat,NormalizedFloating Binary16);(7%nat,NormalizedInteger 1 Signless)];primitive_results:=[];
  primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=1|}.
Definition two_carry_region := NormalizedRegion {|normalized_block_count:=1;
  normalized_block_arguments:=[(5%nat,NormalizedIndex);(6%nat,NormalizedFloating Binary16);(7%nat,NormalizedInteger 1 Signless)];
  normalized_region_attributes:=[]|} (NormalizedEnd two_carry_yield).
Definition two_carry_types : type_environment := fun id=>match id with
  | 0%nat | 1%nat | 2%nat=>Some (ScalarType Index) | 3%nat=>Some (FloatingType Binary16)
  | 4%nat=>Some (ScalarType (Integer W1)) | _=>None end.
Definition two_carry_decoded := ForInstruction 0 1 2 5 [6%nat;7%nat] [3%nat;4%nat] [15%nat;16%nat]
  [FloatingType Binary16;ScalarType (Integer W1)] (RegionEnd YieldExit [6%nat;7%nat]).
Example two_carry_shape_checked : describe_normalized_scalar_for two_carry_for=Some two_carry_shape.
Proof. vm_compute;reflexivity. Qed.
Example two_carry_ordered_metadata : forall iw env instruction final,
  decode_normalized_instruction iw env (NormalizedForInstruction two_carry_for two_carry_region)=Some (instruction,final) ->
  exists induction arguments types body,
    instruction=ForInstruction 0 1 2 induction arguments [3%nat;4%nat] [15%nat;16%nat] types body.
Proof. intros iw env instruction final H.
  exact (normalized_scalar_for_decoded_order iw env two_carry_for two_carry_region two_carry_shape instruction final two_carry_shape_checked H). Qed.
Example two_carry_decodes : option_map fst (decode_normalized_instruction Index64 two_carry_types
  (NormalizedForInstruction two_carry_for two_carry_region))=Some two_carry_decoded.
Proof. vm_compute;reflexivity. Qed.
Example two_carry_results_text : normalized_for_result_text (primitive_results two_carry_for)="%v15, %v16 = ".
Proof. vm_compute;reflexivity. Qed.
Example two_carry_header_prints : normalized_print_for two_carry_for "BODY"=Some
  ("      %v15, %v16 = ""scf.for""(%v0, %v1, %v2, %v3, %v4) ({"++normalized_newline++
   "BODY      }) : (index, index, index, f16, i1) -> (f16, i1)"++normalized_newline).
Proof. vm_compute;reflexivity. Qed.
Definition malformed_for operands results := {|primitive_name:="scf.for";primitive_operands:=operands;
  primitive_results:=results;primitive_attributes:=[];primitive_region_count:=1;primitive_static_site:=0|}.
Example scalar_carry_wrong_arity_refused : describe_normalized_scalar_for
  (malformed_for (primitive_operands two_carry_for) [(15%nat,NormalizedFloating Binary16)])=None.
Proof. vm_compute;reflexivity. Qed.
Example scalar_carry_wrong_type_order_refused : describe_normalized_scalar_for
  (malformed_for (primitive_operands two_carry_for) [(15%nat,NormalizedInteger 1 Signless);(16%nat,NormalizedFloating Binary16)])=None.
Proof. vm_compute;reflexivity. Qed.
Definition carry_view := NormalizedFloatingMemref Binary16 GlobalSpace [Some 4%Z] NormalizedIdentity.
Example scalar_carry_memref_refused : describe_normalized_scalar_for
  (malformed_for [(0%nat,NormalizedIndex);(1%nat,NormalizedIndex);(2%nat,NormalizedIndex);(3%nat,carry_view)] [(15%nat,carry_view)])=None.
Proof. vm_compute;reflexivity. Qed.
Example scalar_carry_non_index_control_refused : describe_normalized_scalar_for
  (malformed_for [(0%nat,NormalizedInteger 64 Signless);(1%nat,NormalizedIndex);(2%nat,NormalizedIndex)] [])=None.
Proof. vm_compute;reflexivity. Qed.
Example scalar_carry_unsupported_width_refused : describe_normalized_scalar_for
  (malformed_for [(0%nat,NormalizedIndex);(1%nat,NormalizedIndex);(2%nat,NormalizedIndex);(3%nat,NormalizedInteger 7 Signless)]
    [(15%nat,NormalizedInteger 7 Signless)])=None.
Proof. vm_compute;reflexivity. Qed.
Example scalar_carry_empty_supported : describe_normalized_scalar_for
  (malformed_for [(0%nat,NormalizedIndex);(1%nat,NormalizedIndex);(2%nat,NormalizedIndex)] [])=
  Some {|scalar_for_lower:=0;scalar_for_upper:=1;scalar_for_step:=2;scalar_for_initial:=[];scalar_for_results:=[]|}.
Proof. vm_compute;reflexivity. Qed.
Example scalar_carry_three_supported : describe_normalized_scalar_for
  (malformed_for [(0%nat,NormalizedIndex);(1%nat,NormalizedIndex);(2%nat,NormalizedIndex);
    (3%nat,NormalizedInteger 32 Signless);(4%nat,NormalizedFloating Binary32);(5%nat,NormalizedIndex)]
    [(15%nat,NormalizedInteger 32 Signless);(16%nat,NormalizedFloating Binary32);(17%nat,NormalizedIndex)])=
  Some {|scalar_for_lower:=0;scalar_for_upper:=1;scalar_for_step:=2;
    scalar_for_initial:=[(3%nat,NormalizedInteger 32 Signless);(4%nat,NormalizedFloating Binary32);(5%nat,NormalizedIndex)];
    scalar_for_results:=[(15%nat,NormalizedInteger 32 Signless);(16%nat,NormalizedFloating Binary32);(17%nat,NormalizedIndex)]|}.
Proof. vm_compute;reflexivity. Qed.
Definition carry_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition carry_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition carry_memory : byte_memory := fun _=>None.
Definition carry_env count : runtime_environment := fun id=>match id with
  | 0%nat=>Some (ScalarBinding (Bits Index 0)) | 1%nat=>Some (ScalarBinding (Bits Index count))
  | 2%nat=>Some (ScalarBinding (Bits Index 1)) | 3%nat=>Some (FloatingBinding (FloatBits Binary16 32768))
  | 4%nat=>Some (ScalarBinding (Bits (Integer W1) 1)) | _=>None end.
Definition carry_run count := bind_execution (eval_instruction_in_context Index64 carry_cfg carry_context 5
  (eval_region_in_context 5 Index64 carry_cfg carry_context) two_carry_decoded (carry_env count) carry_memory)
  (fun '(local,_)=>Returned [local 15%nat;local 16%nat]).
Example scalar_carry_empty_execution_preserves_both_seeds : carry_run 0=
  Returned [Some (FloatingBinding (FloatBits Binary16 32768));Some (ScalarBinding (Bits (Integer W1) 1))].
Proof. vm_compute;reflexivity. Qed.
Example scalar_carry_nonempty_execution_preserves_order : carry_run 3=
  Returned [Some (FloatingBinding (FloatBits Binary16 32768));Some (ScalarBinding (Bits (Integer W1) 1))].
Proof. vm_compute;reflexivity. Qed.

(** Integrated bounded hints retain all carries and their printed order. *)
Definition two_carry_hint attrs : normalized_primitive :=
  {|primitive_name:=primitive_name two_carry_for;primitive_operands:=primitive_operands two_carry_for;
    primitive_results:=primitive_results two_carry_for;primitive_attributes:=attrs;
    primitive_region_count:=1;primitive_static_site:=0|}.
Example two_carry_hint_shape_checked : describe_normalized_scalar_for
  (two_carry_hint [("loop_annotation",LoopUnrollCount 8)])=Some two_carry_shape.
Proof. vm_compute;reflexivity. Qed.
Example two_carry_hint_header_prints : normalized_print_for
  (two_carry_hint [("loop_annotation",LoopUnrollCount 8)]) "BODY"=Some
  ("      %v15, %v16 = ""scf.for""(%v0, %v1, %v2, %v3, %v4) ({"++normalized_newline++
   "BODY      }) {loop_annotation = #llvm.loop_annotation<unroll = <count = 8 : i32>>} : (index, index, index, f16, i1) -> (f16, i1)"++normalized_newline).
Proof. vm_compute;reflexivity. Qed.
Example two_carry_hint_decodes_identically : option_map fst (decode_normalized_instruction Index64 two_carry_types
  (NormalizedForInstruction (two_carry_hint [("loop_annotation",LoopUnrollCount 8)]) two_carry_region))=Some two_carry_decoded.
Proof. vm_compute;reflexivity. Qed.
Example two_carry_hint_duplicate_refused : describe_normalized_scalar_for
  (two_carry_hint [("loop_annotation",LoopUnrollCount 8);("loop_annotation",LoopUnrollCount 8)])=None.
Proof. vm_compute;reflexivity. Qed.
Example two_carry_hint_wrong_key_refused : describe_normalized_scalar_for
  (two_carry_hint [("llvm.loop_annotation",LoopUnrollCount 8)])=None.
Proof. vm_compute;reflexivity. Qed.
Example two_carry_hint_invalid_count_refused : describe_normalized_scalar_for
  (two_carry_hint [("loop_annotation",LoopUnrollCount 65)])=None.
Proof. vm_compute;reflexivity. Qed.
