(** * Ordinary normalized proposal for exact private output carries.
    It is not registered until decoded source/candidate shape, caller facts,
    contextual completion and physical collective refinement are certified. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite staging.RegisterProductRegion.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Record normalized_product_reduction := {
 np_k_operation:normalized_primitive;np_k_lower:nat;np_k_upper:nat;np_k_step:nat;
 np_k_induction:nat;np_k_argument:nat;np_k_initial:nat;np_k_result:nat;
 np_dot_body:normalized_body;np_store_body:normalized_body
}.
Record normalized_product_row := {
 np_row_setup:list normalized_instruction;
 np_column_lower:nat;np_columns:nat;np_column_step:nat;np_column_induction:nat;
 np_reduction:normalized_product_reduction
}.
Record normalized_product_grid := {
 np_prefix:list normalized_instruction;
 np_row_lower:nat;np_rows:nat;np_row_step:nat;np_row_induction:nat;
 np_row:normalized_product_row
}.
Definition describe_normalized_product_reduction body:=match body with
 |NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header dot_body))following=>
  match primitive_operands operation,primitive_results operation,normalized_block_arguments header with
  |[(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex);(initial,NormalizedFloating Binary32)],
   [(result,NormalizedFloating Binary32)],[(induction,NormalizedIndex);(argument,NormalizedFloating Binary32)]=>
   Some{|np_k_operation:=operation;np_k_lower:=lower;np_k_upper:=upper;np_k_step:=step;
    np_k_induction:=induction;np_k_argument:=argument;np_k_initial:=initial;np_k_result:=result;
    np_dot_body:=dot_body;np_store_body:=following|}
  |_,_,_=>None end
 |_=>None end.
Definition prepend_normalized_product_setup instruction row:=
 {|np_row_setup:=instruction::np_row_setup row;np_column_lower:=np_column_lower row;
 np_columns:=np_columns row;np_column_step:=np_column_step row;np_column_induction:=np_column_induction row;
 np_reduction:=np_reduction row|}.
Fixpoint describe_normalized_product_row body:=match body with
 |NormalizedDo(NormalizedPrimitiveInstruction operation)following=>
  match describe_normalized_product_row following with
  |Some row=>Some(prepend_normalized_product_setup(NormalizedPrimitiveInstruction operation)row)|None=>None end
 |NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header inner_body))(NormalizedEnd final)=>
  match primitive_operands operation,primitive_results operation,normalized_block_arguments header with
  |[(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)],[],[(induction,NormalizedIndex)]=>
   if normalized_rewrite_empty_end"scf.yield"final then
    match describe_normalized_product_reduction inner_body with
    |Some reduction=>Some{|np_row_setup:=[];np_column_lower:=lower;np_columns:=upper;np_column_step:=step;
     np_column_induction:=induction;np_reduction:=reduction|}|None=>None end else None
  |_,_,_=>None end
 |_=>None end.
Definition prepend_normalized_product_prefix instruction grid:=
 {|np_prefix:=instruction::np_prefix grid;np_row_lower:=np_row_lower grid;np_rows:=np_rows grid;
 np_row_step:=np_row_step grid;np_row_induction:=np_row_induction grid;np_row:=np_row grid|}.
Fixpoint describe_normalized_product_grid body:=match body with
 |NormalizedDo(NormalizedPrimitiveInstruction operation)following=>
  match describe_normalized_product_grid following with
  |Some grid=>Some(prepend_normalized_product_prefix(NormalizedPrimitiveInstruction operation)grid)|None=>None end
 |NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header row_body))(NormalizedEnd final)=>
  match primitive_operands operation,primitive_results operation,normalized_block_arguments header with
  |[(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)],[],[(induction,NormalizedIndex)]=>
   if normalized_rewrite_empty_end"gpu.return"final then
    match describe_normalized_product_row row_body with
    |Some row=>Some{|np_prefix:=[];np_row_lower:=lower;np_rows:=upper;np_row_step:=step;np_row_induction:=induction;np_row:=row|}
    |None=>None end else None
  |_,_,_=>None end
 |_=>None end.
Definition normalized_product_offset base start stride member:=
 [ordered_tile_constant base(Z.of_nat member);
  normalized_rewrite_index_binary"arith.muli"(base+1)%nat base stride;
  normalized_rewrite_index_binary"arith.addi"(base+2)%nat start(base+1)%nat].
Definition normalized_product_prefix base geometry grid:=
 [ordered_tile_constant base(product_maximum_rows geometry+1);
  ordered_tile_constant(base+1)%nat(product_maximum_columns geometry+1);
  NormalizedPrimitiveInstruction{|primitive_name:="arith.constant";primitive_operands:=[];
   primitive_results:=[((base+2)%nat,NormalizedInteger 1%nat Signless)];
   primitive_attributes:=[("value",IntegerLiteral 1(NormalizedInteger 1%nat Signless))];
   primitive_region_count:=0;primitive_static_site:=N.of_nat(base+2)%nat|}]++
 flat_map(fun member=>normalized_product_offset(base+3+3*member)%nat(np_row_lower grid)(np_row_step grid)member)
  (seq 0(product_member_rows geometry))++
 flat_map(fun member=>normalized_product_offset(base+3+3*product_member_rows geometry+3*member)%nat
  (np_column_lower(np_row grid))(np_column_step(np_row grid))member)(seq 0(product_member_columns geometry)).
Definition normalized_product_if condition results:=
 {|primitive_name:="scf.if";primitive_operands:=[(condition,NormalizedInteger 1%nat Signless)];primitive_results:=results;
 primitive_attributes:=[];primitive_region_count:=2;primitive_static_site:=N.of_nat condition|}.
Definition normalized_product_alias condition arguments operands:=
 NormalizedIfInstruction(normalized_product_if condition arguments)
  (NormalizedRegion(ordered_tile_block[])(ordered_tile_yield operands))
  (NormalizedRegion(ordered_tile_block[])(ordered_tile_yield operands)).
Definition normalized_product_application condition arguments operands results body fallback:=
 NormalizedIfInstruction(normalized_product_if condition results)
  (NormalizedRegion(ordered_tile_block[])(NormalizedDo(normalized_product_alias condition arguments operands)body))
  (NormalizedRegion(ordered_tile_block[])(ordered_tile_yield fallback)).
Definition normalized_product_member_body base geometry grid member:=
 let row:=np_row grid in let reduction:=np_reduction row in
 let row_start:=product_row_start base(member/product_member_columns geometry)%nat in
 let column_start:=product_column_start base geometry(member mod product_member_columns geometry)%nat in
 let input:=product_private_input base geometry in
 let row_argument:=(input+1)%nat in let member_result:=(input+2)%nat in
 let column:=NormalizedForInstruction
  (ordered_tile_header column_start(np_columns row)(base+1)%nat[(row_argument,NormalizedFloating Binary32)]
   [(np_k_result reduction,NormalizedFloating Binary32)])
  (NormalizedRegion(ordered_tile_block[(np_column_induction row,NormalizedIndex);(np_k_argument reduction,NormalizedFloating Binary32)])
   (np_dot_body reduction))in
 let outer:=NormalizedForInstruction
  (ordered_tile_header row_start(np_rows grid)base[(input,NormalizedFloating Binary32)][(member_result,NormalizedFloating Binary32)])
  (NormalizedRegion(ordered_tile_block[(np_row_induction grid,NormalizedIndex);(row_argument,NormalizedFloating Binary32)])
   (fold_right NormalizedDo(NormalizedDo column(ordered_tile_yield[(np_k_result reduction,NormalizedFloating Binary32)]))(np_row_setup row)))in
 NormalizedDo outer(ordered_tile_yield[(member_result,NormalizedFloating Binary32)]).
Definition normalized_product_member base geometry grid member:=
 let reduction:=np_reduction(np_row grid)in
 normalized_product_application(base+2)%nat
  [(np_k_induction reduction,NormalizedIndex);(product_private_input base geometry,NormalizedFloating Binary32)]
  [(product_common_induction base geometry,NormalizedIndex);(product_carry_argument base geometry member,NormalizedFloating Binary32)]
  [(product_callback_result base geometry member,NormalizedFloating Binary32)]
  (normalized_product_member_body base geometry grid member)[(product_carry_argument base geometry member,NormalizedFloating Binary32)].
Definition normalized_product_store_body base geometry grid member:=
 let row:=np_row grid in let reduction:=np_reduction row in
 let column:=NormalizedForInstruction(ordered_tile_header
  (product_column_start base geometry(member mod product_member_columns geometry)%nat)(np_columns row)(base+1)%nat[][])
  (NormalizedRegion(ordered_tile_block[(np_column_induction row,NormalizedIndex)])(np_store_body reduction))in
 let outer:=NormalizedForInstruction(ordered_tile_header
  (product_row_start base(member/product_member_columns geometry)%nat)(np_rows grid)base[][])
  (NormalizedRegion(ordered_tile_block[(np_row_induction grid,NormalizedIndex)])
   (fold_right NormalizedDo(NormalizedDo column(ordered_tile_yield[]))(np_row_setup row)))in
 NormalizedDo outer(ordered_tile_yield[]).
Definition normalized_product_store base geometry grid member:=
 normalized_product_application(base+2)%nat[(np_k_result(np_reduction(np_row grid)),NormalizedFloating Binary32)]
  [(product_final_result base geometry member,NormalizedFloating Binary32)][]
  (normalized_product_store_body base geometry grid member)[].
Definition normalized_register_product_body base geometry grid:=
 let members:=seq 0(product_member_count geometry)in let reduction:=np_reduction(np_row grid)in
 let arguments:=map(fun member=>(product_carry_argument base geometry member,NormalizedFloating Binary32))members in
 let results:=map(fun member=>(product_final_result base geometry member,NormalizedFloating Binary32))members in
 let body:=fold_right NormalizedDo
  (ordered_tile_yield(map(fun member=>(product_callback_result base geometry member,NormalizedFloating Binary32))members))
  (map(normalized_product_member base geometry grid)members)in
 let original:=np_k_operation reduction in
 let common:=NormalizedForInstruction
  {|primitive_name:="scf.for";primitive_operands:=[(np_k_lower reduction,NormalizedIndex);(np_k_upper reduction,NormalizedIndex);
    (np_k_step reduction,NormalizedIndex)]++repeat(np_k_initial reduction,NormalizedFloating Binary32)(product_member_count geometry);
   primitive_results:=results;primitive_attributes:=primitive_attributes original;primitive_region_count:=1;
   primitive_static_site:=primitive_static_site original|}
  (NormalizedRegion(ordered_tile_block((product_common_induction base geometry,NormalizedIndex)::arguments))body)in
 fold_right NormalizedDo
  (NormalizedDo common(fold_right NormalizedDo(NormalizedEnd
   {|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=0|})(map(normalized_product_store base geometry grid)members)))
  (np_prefix grid++normalized_product_prefix base geometry grid).
Definition replace_product_function_body function body:normalized_function:=
 {|function_operation:=function_operation function;function_symbol:=function_symbol function;
 function_parameters:=function_parameters function;function_returns:=function_returns function;
 function_workgroup:=function_workgroup function;function_private:=function_private function;
 function_attributes:=function_attributes function;function_region_count:=function_region_count function;
 function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
 function_results:=function_results function;function_body:=body|}.
Definition register_product_parameter_schema parameters:=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[site],[rows;columns;maximum_rows;maximum_columns],[]=>
  if(0<?rows)&&(rows<=?64)&&(0<?columns)&&(columns<=?64)&&(rows*columns<=?64)&&
   (0<=?maximum_rows)&&(0<=?maximum_columns)
  then Some(site,{|product_member_rows:=Z.to_nat rows;product_member_columns:=Z.to_nat columns;
   product_maximum_rows:=maximum_rows;product_maximum_columns:=maximum_columns|})else None
 |_,_,_=>None end.
Definition register_product_rewrite_source parameters source:=
 match register_product_parameter_schema parameters,module_items source with
 |Some(site,geometry),[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match function_body function with NormalizedRegion header body=>
  match describe_normalized_product_grid body with
  |Some grid=>if Nat.eqb site(List.length(np_prefix grid))then
   Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
   module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
    gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[replace_product_function_body function
     (NormalizedRegion header(normalized_register_product_body(normalized_rewrite_fresh_base function)geometry grid))]|}]|}else None
  |None=>None end end
 |_=>None end
 |_,_=>None end.
