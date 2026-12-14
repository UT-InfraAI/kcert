From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite Decoded.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition index_type := ScalarType Index.
Definition fixture_types:type_environment:=fun id=>if existsb(Nat.eqb id)[0;1;2;3;8]%nat then Some index_type else None.
Definition fixture_environment lane upper stride:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits Index lane))|1%nat=>Some(ScalarBinding(Bits Index upper))
 |2%nat=>Some(ScalarBinding(Bits Index stride))|3%nat=>Some(ScalarBinding(Bits Index 0))
 |8%nat=>Some(ScalarBinding(Bits Index 2))|_=>None end.
Definition fixture_memory:byte_memory:=fun _=>None.
Definition fixture_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun w=>Z.of_nat(storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition fixture_context:access_context:={|context_block:=0;context_thread:=0|}.
Definition fixture_header:=ordered_tile_header 0 1 2[(3%nat,NormalizedIndex)][(7%nat,NormalizedIndex)].
Definition fixture_loop_body:=NormalizedRegion(ordered_tile_block[(4%nat,NormalizedIndex);(5%nat,NormalizedIndex)])
 (NormalizedDo(normalized_rewrite_index_binary "arith.muli" 6 5 8)
  (NormalizedDo(normalized_rewrite_index_binary "arith.addi" 9 6 4)(ordered_tile_yield[(9%nat,NormalizedIndex)]))).
Definition fixture_return:=NormalizedEnd{|primitive_name:="func.return";primitive_operands:=[(7%nat,NormalizedIndex)];
 primitive_results:=[];primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition fixture_original:=NormalizedDo(NormalizedForInstruction fixture_header fixture_loop_body)fixture_return.
Definition fixture_rewrite base width stride:=ordered_tile_selected[(2%nat,stride)]base width stride fixture_header fixture_loop_body fixture_return.
Definition fixture_values source lane upper stride:=match decode_normalized_body Index64 fixture_types FunctionTerminator[index_type]source with
 |Some body=>bind_execution(eval_function 128 Index64 fixture_config fixture_context[index_type]body(fixture_environment lane upper stride)fixture_memory)
 (fun '(values,_)=>Returned values)
 |None=>Unsupported "fixture decode" end.
Definition tiled_values lane upper stride:=match fixture_rewrite 100 4 stride with
 |Some body=>fixture_values body lane upper stride|None=>Unsupported "fixture rewrite"end.
Example tiled_decode_has_real_nested_loops :match fixture_rewrite 100 4 2 with
 |Some body=>match decode_normalized_body Index64 fixture_types FunctionTerminator[index_type]body with
 |Some _=>true|None=>false end|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example ordered_carried_fold_full_tile :tiled_values 1 8 2=Returned[ScalarBinding(Bits Index 37)].
Proof. vm_compute;reflexivity. Qed.
Example ordered_full_tiles_and_cleanup :
 map(fun upper=>tiled_values 1 upper 2)[0;1;2;7;8;9;16;19]=
 map(fun upper=>fixture_values fixture_original 1 upper 2)[0;1;2;7;8;9;16;19].
Proof. vm_compute;reflexivity. Qed.
Example zero_lane_keeps_every_source_row :
 map(fun upper=>tiled_values 0 upper 2)[0;1;2;7;8;9;16;19]=
 map(fun upper=>fixture_values fixture_original 0 upper 2)[0;1;2;7;8;9;16;19].
Proof. vm_compute;reflexivity. Qed.
Example widths_have_same_source_order :
 map(fun width=>match fixture_rewrite 100 width 2 with Some body=>fixture_values body 1 19 2|None=>Unsupported "rewrite"end)[2;4;8]=
 repeat(fixture_values fixture_original 1 19 2)3.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_tile_parameters_refused :
 map(fun '(width,stride)=>match fixture_rewrite 100 width stride with Some _=>true|None=>false end)[(0,2);(1,2);(65,2);(4,0);(4,-1)]=repeat false 5.
Proof. vm_compute;reflexivity. Qed.
Example captured_generated_id_fails_decode :match fixture_rewrite 4 4 2 with
 |Some body=>match decode_normalized_body Index64 fixture_types FunctionTerminator[index_type]body with Some _=>true|None=>false end|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_instruction_path_refused :ordered_tile_body 100 4 2[][1]%nat fixture_original=None.
Proof. vm_compute;reflexivity. Qed.
Definition floating_fixture_types:type_environment:=fun id=>match id with
 |0%nat|1%nat|2%nat=>Some(ScalarType Index)|3%nat=>Some(FloatingType Binary32)|8%nat=>Some(ScalarType(Integer W1))|_=>None end.
Definition floating_fixture_header:=ordered_tile_header 0 1 2
 [(3%nat,NormalizedFloating Binary32);(8%nat,NormalizedInteger 1 Signless)]
 [(7%nat,NormalizedFloating Binary32);(9%nat,NormalizedInteger 1 Signless)].
Definition floating_fixture_body:=NormalizedRegion(ordered_tile_block
 [(4%nat,NormalizedIndex);(5%nat,NormalizedFloating Binary32);(6%nat,NormalizedInteger 1 Signless)])
 (ordered_tile_yield[(5%nat,NormalizedFloating Binary32);(6%nat,NormalizedInteger 1 Signless)]).
Definition floating_fixture_return:=NormalizedEnd{|primitive_name:="func.return";
 primitive_operands:=[(7%nat,NormalizedFloating Binary32);(9%nat,NormalizedInteger 1 Signless)];
 primitive_results:=[];primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition floating_fixture_rewrite:=ordered_tile_selected[(2%nat,32)]100 4 32 floating_fixture_header floating_fixture_body floating_fixture_return.
Definition floating_fixture_environment raw flag:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits Index 31))|1%nat=>Some(ScalarBinding(Bits Index 255))|2%nat=>Some(ScalarBinding(Bits Index 32))
 |3%nat=>Some(FloatingBinding(FloatBits Binary32 raw))|8%nat=>Some(ScalarBinding(Bits(Integer W1)flag))|_=>None end.
Definition floating_fixture_values raw flag:=match floating_fixture_rewrite with Some body=>
 match decode_normalized_body Index64 floating_fixture_types FunctionTerminator[FloatingType Binary32;ScalarType(Integer W1)]body with
 |Some decoded=>bind_execution(eval_function 128 Index64 fixture_config fixture_context[FloatingType Binary32;ScalarType(Integer W1)]decoded
 (floating_fixture_environment raw flag)fixture_memory)(fun '(values,_)=>Returned values)
 |None=>Unsupported "floating decode"end|None=>Unsupported "floating rewrite"end.
Example floating_storage_and_flag_are_exact :
 map(fun '(raw,flag)=>floating_fixture_values raw flag)[(0,1);(2147483648,1);(1,0);(2139095040,0);(2143289345,1)]=
 map(fun '(raw,flag)=>Returned[FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)flag)])
 [(0,1);(2147483648,1);(1,0);(2139095040,0);(2143289345,1)].
Proof. vm_compute;reflexivity. Qed.

Example rewrite_leaves_stride_premise_to_checked_admission :
 match ordered_tile_selected[(2%nat,32)]100 4 16 floating_fixture_header floating_fixture_body floating_fixture_return with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example source_prefix_supplies_checked_stride :
 match ordered_tile_body 100 4 2[][1]%nat(NormalizedDo(ordered_tile_constant 2 2)fixture_original)with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example rewrite_accepts_stride_from_runtime_admission_facts :
 match ordered_tile_body 100 4 2[][0]%nat fixture_original with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Example integer_candidate_matches_decoded_constructor :
 match decode_normalized_body Index64 fixture_types FunctionTerminator[index_type]fixture_original,fixture_rewrite 100 4 2 with
 |Some(RegionDo before following),Some rewritten=>
  match decode_normalized_body Index64 fixture_types FunctionTerminator[index_type]rewritten with
  |Some(RegionDo after tail)=>ordered_tile_runtime_instruction 100 4 2 before=Some after /\following=tail
  |_=>False end
 |_,_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example floating_candidate_matches_decoded_constructor :
 match decode_normalized_body Index64 floating_fixture_types FunctionTerminator[FloatingType Binary32;ScalarType(Integer W1)]
 (NormalizedDo(NormalizedForInstruction floating_fixture_header floating_fixture_body)floating_fixture_return),floating_fixture_rewrite with
 |Some(RegionDo before following),Some rewritten=>
  match decode_normalized_body Index64 floating_fixture_types FunctionTerminator[FloatingType Binary32;ScalarType(Integer W1)]rewritten with
  |Some(RegionDo after tail)=>ordered_tile_runtime_instruction 100 4 32 before=Some after /\following=tail
  |_=>False end
 |_,_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
