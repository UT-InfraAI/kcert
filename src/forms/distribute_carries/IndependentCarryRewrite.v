(** A normalized proposal for independent ordered carries. Every numerical
    operation is copied from the selected source component and reduction.
    This generator is not a registered transformation: its result must pass
    source-bound syntax, admission, and exact execution-refinement checks. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue NormalizedTypes NormalizedPrimitive NormalizedInt4RawPair NormalizedMacro NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite.
From Kcert.Analyses.halfdot Require Import ParallelHalfDotRewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition carry_rename_primitive rename operation:normalized_primitive:={|
 primitive_name:=primitive_name operation;
 primitive_operands:=map(fun pair=>(rename(fst pair),snd pair))(primitive_operands operation);
 primitive_results:=map(fun pair=>(rename(fst pair),snd pair))(primitive_results operation);
 primitive_attributes:=primitive_attributes operation;primitive_region_count:=primitive_region_count operation;
 primitive_static_site:=primitive_static_site operation|}.
Definition carry_rename_header rename header:normalized_block_header:={|
 normalized_block_count:=normalized_block_count header;
 normalized_block_arguments:=map(fun pair=>(rename(fst pair),snd pair))(normalized_block_arguments header);
 normalized_region_attributes:=normalized_region_attributes header|}.
Definition carry_rename_raw rename pair:normalized_int4_raw_pair:={|
 raw_int4_low_source:=rename(raw_int4_low_source pair);raw_int4_high_source:=rename(raw_int4_high_source pair);
 raw_int4_low_result:=rename(raw_int4_low_result pair);raw_int4_high_result:=rename(raw_int4_high_result pair);
 raw_int4_word:=rename(raw_int4_word pair);raw_int4_shift:=rename(raw_int4_shift pair);
 raw_int4_fresh_base:=raw_int4_fresh_base pair|}.
Definition carry_rename_packet rename packet:normalized_fp16_packet:={|
 fp16_packet_mode:=fp16_packet_mode packet;fp16_packet_view:=rename(fp16_packet_view packet);
 fp16_packet_view_type:=fp16_packet_view_type packet;fp16_packet_index:=rename(fp16_packet_index packet);
 fp16_packet_lanes:=map rename(fp16_packet_lanes packet);fp16_packet_fresh_base:=fp16_packet_fresh_base packet|}.
Fixpoint carry_rename_region rename region:option normalized_region:=match region with
 |NormalizedRegion header body=>option_map(NormalizedRegion(carry_rename_header rename header))(carry_rename_body rename body)end
with carry_rename_body rename body:option normalized_body:=match body with
 |NormalizedEnd operation=>Some(NormalizedEnd(carry_rename_primitive rename operation))
 |NormalizedDo operation following=>match carry_rename_instruction rename operation,carry_rename_body rename following with
   |Some next,Some rest=>Some(NormalizedDo next rest)|_,_=>None end
 |NormalizedMacroDo(NormalizedInt4RawPairMacro raw_pair)following=>option_map
   (NormalizedMacroDo(NormalizedInt4RawPairMacro(carry_rename_raw rename raw_pair)))(carry_rename_body rename following)
 |NormalizedPacketDo packet following=>option_map
   (NormalizedPacketDo(carry_rename_packet rename packet))(carry_rename_body rename following)
 |_=>None end
with carry_rename_instruction rename instruction:option normalized_instruction:=match instruction with
 |NormalizedPrimitiveInstruction operation=>Some(NormalizedPrimitiveInstruction(carry_rename_primitive rename operation))
 |NormalizedForInstruction operation body=>option_map(NormalizedForInstruction(carry_rename_primitive rename operation))
   (carry_rename_region rename body)
 |NormalizedIfInstruction operation yes no=>match carry_rename_region rename yes,carry_rename_region rename no with
   |Some next_yes,Some next_no=>Some(NormalizedIfInstruction(carry_rename_primitive rename operation)next_yes next_no)
   |_,_=>None end
 |_=>None end.
Fixpoint carry_rename_id pairs id:=match pairs with
 |[]=>id|(source,target)::following=>if Nat.eqb source id then target else carry_rename_id following id end.

(** Component boundaries are selected from the actual normalized spine. The
    semantic checker separately verifies the decoded source slice and yield. *)
Fixpoint carry_take_component body:option(list normalized_instruction*normalized_instruction*normalized_body):=
 match body with
 |NormalizedDo(NormalizedPrimitiveInstruction operation)following=>match carry_take_component following with
   |Some(prefix,selected,rest)=>Some(pd_do operation::prefix,selected,rest)|None=>None end
 |NormalizedDo(NormalizedForInstruction operation region)following=>match primitive_results operation with
   |[(_,NormalizedFloating Binary32)]=>Some([],NormalizedForInstruction operation region,following)|_=>None end
 |_=>None end.

Fixpoint carry_take_tail count body:option(list nat*normalized_body):=match count with
 |O=>Some([],body)
 |S rest=>match carry_take_component body with
   |Some(_,NormalizedForInstruction operation _,following)=>match primitive_results operation,carry_take_tail rest following with
     |[(result,NormalizedFloating Binary32)],Some(results,after)=>Some(result::results,after)|_,_=>None end
   |_=>None end end.
Fixpoint carry_final_ids(tails full:list nat):=match tails,full with
 |tail::remaining,_::following=>tail::carry_final_ids remaining following
 |[],_=>full|_,_=>[]end.
Fixpoint carry_load_partials base lanes index ids following:=match ids with
 |[]=>following
 |id::rest=>pd_instructions[
   pd_integer(base+64+index)%nat NormalizedIndex(Z.of_nat index);
   pd_do(pd_primitive id "memref.load"[(base,pd_partial_type lanes);((base+64+index)%nat,NormalizedIndex)]
     [(id,NormalizedFloating Binary32)][]0)](carry_load_partials base lanes(S index)rest following)end.

(** Lane count [lanes] is the source's carry count. Each carry still covers
    32 source elements. With 32 lanes both roles use the identity [base+5];
    any other width adds the element constant [base+33]. *)
Definition carry_elements_id lanes base:=if Nat.eqb lanes 32 then(base+5)%nat else(base+33)%nat.
Definition carry_width_constants lanes base:=
 pd_integer(base+5)%nat NormalizedIndex(Z.of_nat lanes)::
 (if Nat.eqb lanes 32 then[]else[pd_integer(base+33)%nat NormalizedIndex 32]).
Definition carry_dynamic_setup lanes base:=
 ([pd_query(base+2)%nat "gpu.thread_id" AxisX;
  pd_query(base+3)%nat "gpu.block_dim" AxisX;
  pd_integer(base+4)%nat(NormalizedInteger 1 Signless)1]++carry_width_constants lanes base++[
  pd_integer(base+6)%nat NormalizedIndex 4;
  normalized_rewrite_index_binary "arith.divui"(base+7)%nat(base+2)%nat(base+6)%nat;
  normalized_rewrite_index_binary "arith.muli"(base+8)%nat(base+7)%nat(base+6)%nat;
  pd_do(pd_primitive(base+9)%nat "arith.index_castui"[((base+8)%nat,NormalizedIndex)]
    [((base+9)%nat,NormalizedInteger 32 Signless)][]0)])%list.

(** A general scalar capture prefix. All arithmetic and the source's literal
    captures are independently checked against the admitted candidate. *)
Definition carry_profiled_dynamic_setup group_scale group_divisor group_offset
 shift_scale shift_divisor shift_offset lanes base:=
 ([pd_query(base+2)%nat "gpu.thread_id" AxisX;
  pd_query(base+3)%nat "gpu.block_dim" AxisX;
  pd_integer(base+4)%nat(NormalizedInteger 1 Signless)1]++carry_width_constants lanes base++[
  pd_integer(base+24)%nat NormalizedIndex group_divisor;
  normalized_rewrite_index_binary "arith.divui"(base+25)%nat(base+2)%nat(base+24)%nat;
  pd_integer(base+26)%nat NormalizedIndex group_scale;
  normalized_rewrite_index_binary "arith.muli"(base+27)%nat(base+25)%nat(base+26)%nat;
  pd_integer(base+28)%nat NormalizedIndex group_offset;
  normalized_rewrite_index_binary "arith.addi"(base+7)%nat(base+27)%nat(base+28)%nat;
  pd_integer(base+29)%nat NormalizedIndex shift_divisor;
  normalized_rewrite_index_binary "arith.divui"(base+30)%nat(base+2)%nat(base+29)%nat;
  pd_integer(base+31)%nat NormalizedIndex shift_scale;
  normalized_rewrite_index_binary "arith.muli"(base+8)%nat(base+30)%nat(base+31)%nat;
  pd_integer(base+6)%nat NormalizedIndex shift_offset;
  normalized_rewrite_index_binary "arith.addi"(base+32)%nat(base+8)%nat(base+6)%nat;
  pd_do(pd_primitive(base+9)%nat "arith.index_castui"[((base+32)%nat,NormalizedIndex)]
    [((base+9)%nat,NormalizedInteger 32 Signless)][]0)])%list.

Definition carry_output tail_count full_operation full_header full_body following:=
 match primitive_operands full_operation,normalized_block_arguments full_header,
   carry_take_component full_body,carry_take_tail tail_count following with
 |(lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::(seed,NormalizedFloating Binary32)::seeds,
  (source_tile,NormalizedIndex)::(source_carry,NormalizedFloating Binary32)::arguments,
  Some(address_prefix,word_loop,_),Some(tail_results,reduction)=>
  match address_prefix with
  |NormalizedPrimitiveInstruction tile_operation::NormalizedPrimitiveInstruction base_operation::rest=>
   match primitive_operands tile_operation,primitive_results base_operation with
   |[(tile_operand,NormalizedIndex);(_,NormalizedIndex)],[(source_base,NormalizedIndex)]=>
    Some(source_tile,source_carry,source_base,lower,upper,step,seed,seeds,arguments,rest,word_loop,tail_results,reduction)
   |_,_=>None end
  |_=>None end
 |_,_,_,_=>None end.

Definition carry_local_and_post_with_setup capture_setup lanes base groups row row_upper column column_upper
 source_tile source_carry source_base group_source shift_source lower seed full_results tail_results rest word_loop reduction:=
 let rename:=carry_rename_id[(source_tile,(base+12)%nat);(source_carry,(base+13)%nat);
   (source_base,(base+15)%nat);(group_source,(base+7)%nat);(shift_source,(base+9)%nat)]in
 match word_loop with
 |NormalizedForInstruction operation _=>match primitive_results operation with
  |[(next,NormalizedFloating Binary32)]=>
   match carry_rename_body rename(pd_instructions(rest++[word_loop])
     (pd_yield base[(next,NormalizedFloating Binary32);((base+14)%nat,NormalizedInteger 1 Signless)]))with
   |Some component=>
    let local:=pd_instructions[
      normalized_rewrite_index_binary "arith.divui"(base+12)%nat(base+11)%nat(base+5)%nat;
      normalized_rewrite_index_binary "arith.muli"(base+15)%nat(base+11)%nat(carry_elements_id lanes base)]component in
    let local_loop:=pd_primitive base "scf.for"[
      ((base+2)%nat,NormalizedIndex);((base+10)%nat,NormalizedIndex);((base+3)%nat,NormalizedIndex);
      (seed,NormalizedFloating Binary32);((base+4)%nat,NormalizedInteger 1 Signless)]
      [((base+16)%nat,NormalizedFloating Binary32);((base+17)%nat,NormalizedInteger 1 Signless)][]1 in
    let leader:=carry_load_partials base(Z.of_nat lanes)0(carry_final_ids tail_results full_results)reduction in
    Some(pd_instructions(capture_setup lanes base++[
       pd_integer(base+10)%nat NormalizedIndex groups])
      (NormalizedDo(NormalizedForInstruction local_loop(pd_region[
       ((base+11)%nat,NormalizedIndex);((base+13)%nat,NormalizedFloating Binary32);
       ((base+14)%nat,NormalizedInteger 1 Signless)]local))
       (pd_instructions[
        pd_do(pd_primitive(base+18)%nat "arith.extui"[((base+17)%nat,NormalizedInteger 1 Signless)]
          [((base+18)%nat,NormalizedInteger 32 Signless)][]0);
        pd_do(pd_primitive base "memref.store"[((base+16)%nat,NormalizedFloating Binary32);
          (base,pd_partial_type(Z.of_nat lanes));((base+2)%nat,NormalizedIndex)][][]0);
        pd_do(pd_primitive base "memref.store"[((base+18)%nat,NormalizedInteger 32 Signless);
          ((base+1)%nat,pd_flag_type(Z.of_nat lanes));((base+2)%nat,NormalizedIndex)][][]0);
        pd_do(pd_primitive base "gpu.barrier"[][][]0);
        pd_compare(base+19)%nat Eq NormalizedIndex(base+2)%nat lower;
        pd_compare(base+20)%nat ULt NormalizedIndex row row_upper;
        pd_compare(base+21)%nat ULt NormalizedIndex column column_upper;
        pd_and(base+22)%nat 1(base+19)%nat(base+20)%nat;
        pd_and(base+23)%nat 1(base+22)%nat(base+21)%nat]
        (NormalizedDo(NormalizedIfInstruction(pd_primitive base "scf.if"[((base+23)%nat,NormalizedInteger 1 Signless)][][]2)
          (pd_region[]leader)(pd_region[](pd_yield base[])))
          (NormalizedEnd(pd_primitive base "gpu.return"[][][]0))))))
   |None=>None end
  |_=>None end
 |_=>None end.

Definition carry_output_body_with_setup capture_setup lanes base groups row row_upper column column_upper group_source shift_source body:=
 match body with
 |NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header full))following=>
   match carry_output(Z.to_nat(groups mod Z.of_nat lanes))operation header full following with
   |Some(source_tile,source_carry,source_base,lower,upper,step,seed,seeds,arguments,rest,word_loop,tail_results,reduction)=>
     if Nat.eqb(List.length(primitive_results operation))lanes&&Nat.eqb(List.length seeds)(pred lanes)&&Nat.eqb(List.length arguments)(pred lanes) then
     carry_local_and_post_with_setup capture_setup lanes base groups row row_upper column column_upper source_tile source_carry source_base
       group_source shift_source lower seed(map fst(primitive_results operation))tail_results rest word_loop reduction
     else None
   |None=>None end
 |_=>None end.
Definition carry_row_with_setup capture_setup lanes base groups group_source shift_source row_site fold_site row row_upper lower step body:=
 match pd_split_at row_site body with
 |Some(setup,NormalizedForInstruction columns(NormalizedRegion header output),NormalizedEnd final)=>
   match pd_void_loop columns header with
   |Some(lo,column_upper,delta,column)=>
     if Nat.eqb lo lower&&Nat.eqb delta step&&normalized_rewrite_empty_end "scf.yield" final then
     match pd_split_at fold_site output with
     |Some(prefix,selected,following)=>match carry_output_body_with_setup capture_setup lanes base groups row row_upper column column_upper
       group_source shift_source(NormalizedDo selected following)with
       |Some changed=>Some(pd_instructions setup(NormalizedDo(pd_query column "gpu.block_id" AxisX)
          (pd_instructions prefix changed)))|None=>None end
     |None=>None end else None
   |None=>None end
 |_=>None end.
Definition carry_root_with_setup capture_setup lanes base groups group_source shift_source outer_site row_site fold_site body:=
 match pd_split_at outer_site body with
 |Some(prefix,NormalizedForInstruction rows(NormalizedRegion header output),NormalizedEnd final)=>
   match pd_void_loop rows header with
   |Some(lower,row_upper,step,row)=>
     if normalized_rewrite_empty_end "gpu.return" final then
     match carry_row_with_setup capture_setup lanes base groups group_source shift_source row_site fold_site row row_upper lower step output with
     |Some changed=>Some(pd_instructions prefix(NormalizedDo(pd_query row "gpu.block_id" AxisY)changed))
     |None=>None end else None
   |None=>None end
 |_=>None end.
Definition carry_function_with_setup capture_setup lanes groups columns rows group_source shift_source outer_site row_site fold_site function:=
 match function_body function with NormalizedRegion header body=>
 let base:=normalized_rewrite_fresh_base function in
 match carry_root_with_setup capture_setup lanes base groups group_source shift_source outer_site row_site fold_site body with
 |Some changed=>Some{|
   function_operation:=function_operation function;function_symbol:=function_symbol function;
   function_parameters:=function_parameters function;function_returns:=function_returns function;
   function_workgroup:=function_workgroup function++[(base,pd_partial_type(Z.of_nat lanes));((base+1)%nat,pd_flag_type(Z.of_nat lanes))];
   function_private:=function_private function;
   function_attributes:=normalized_rewrite_launch_attributes
     {|launch_grid:={|dim_x:=columns;dim_y:=rows;dim_z:=1|};launch_block:={|dim_x:=Z.of_nat lanes;dim_y:=1;dim_z:=1|}|}
     (function_attributes function);
   function_region_count:=function_region_count function;function_extra_fields:=function_extra_fields function;
   function_operands:=function_operands function;function_results:=function_results function;
   function_body:=NormalizedRegion{|
     normalized_block_count:=normalized_block_count header;
     normalized_block_arguments:=normalized_block_arguments header++[(base,pd_partial_type(Z.of_nat lanes));((base+1)%nat,pd_flag_type(Z.of_nat lanes))];
     normalized_region_attributes:=normalized_region_attributes header|}changed|}
 |None=>None end end.
Definition carry_source_with_setup capture_setup lanes groups columns rows group_source shift_source path source:=match path,module_items source with
 |[outer_site;row_site;fold_site],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
   |[function]=>match carry_function_with_setup capture_setup lanes groups columns rows group_source shift_source outer_site row_site fold_site function with
     |Some changed=>Some{|
       module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
       module_items:=[GpuModuleItem{|
         gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
         gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[changed]|}]|}
     |None=>None end
   |_=>None end
 |_,_=>None end.

Definition carry_local_and_post:=carry_local_and_post_with_setup carry_dynamic_setup.
Definition carry_output_body:=carry_output_body_with_setup carry_dynamic_setup.
Definition carry_row:=carry_row_with_setup carry_dynamic_setup.
Definition carry_root:=carry_root_with_setup carry_dynamic_setup.
Definition carry_function:=carry_function_with_setup carry_dynamic_setup.
Definition carry_source:=carry_source_with_setup carry_dynamic_setup.

End OutputProfile.
