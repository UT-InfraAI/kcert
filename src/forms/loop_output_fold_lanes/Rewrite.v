(** * Structural ordinary-source rewrite for two-dimensional lane mapping.
    Source/candidate decode equality, admission and complete refinement are
    checked separately before this proposal can become a registered step. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite mapping.RectangularLaneGroups.
From Kcert.Forms.loop_output_fold_tiled Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition lane_parameter_schema parameters:=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 |[site],[groups;tiles;rows;columns],[]=>
  if(0<?groups)&&(0<?tiles)&&(0<?rows)&&(0<?columns)&&
   known_dimensions_validb(launch_grid(lane_group_launch groups tiles rows columns))&&
   known_dimensions_validb(launch_block(lane_group_launch groups tiles rows columns))
  then Some(site,groups,tiles,rows,columns)else None
 |_,_,_=>None end.
Definition lane_normalized_prefix base groups tiles rows columns:=
 [normalized_rewrite_gpu_query"gpu.block_id"(base+4)%nat;
  normalized_rewrite_gpu_query"gpu.thread_id"(base+5)%nat;
  tiled_output_fold_index_literal(base+6)%nat tiles;
  tiled_output_fold_index_literal(base+7)%nat rows;
  tiled_output_fold_index_literal(base+8)%nat columns;
  tiled_output_fold_index_literal(base+9)%nat groups;
  normalized_rewrite_index_binary"arith.divui"(base+10)%nat(base+4)%nat(base+6)%nat;
  normalized_rewrite_index_binary"arith.remui"(base+11)%nat(base+4)%nat(base+6)%nat;
  normalized_rewrite_index_binary"arith.divui"(base+12)%nat(base+5)%nat(base+8)%nat;
  normalized_rewrite_index_binary"arith.remui"(base+13)%nat(base+5)%nat(base+8)%nat;
  normalized_rewrite_index_binary"arith.muli"(base+14)%nat(base+10)%nat(base+7)%nat;
  normalized_rewrite_index_binary"arith.addi"base(base+14)%nat(base+12)%nat;
  normalized_rewrite_index_binary"arith.muli"(base+15)%nat(base+11)%nat(base+8)%nat;
  normalized_rewrite_index_binary"arith.addi"(base+2)%nat(base+15)%nat(base+13)%nat;
  normalized_rewrite_index_binary"arith.muli"(base+1)%nat(base+9)%nat(base+7)%nat;
  normalized_rewrite_index_binary"arith.muli"(base+3)%nat(base+6)%nat(base+8)%nat].
Definition lane_rewrite_outer base groups tiles rows columns constants operation region tail:=
 match primitive_operands operation,region,tail with
 |[(lower,NormalizedIndex);(_,NormalizedIndex);(step,NormalizedIndex)],NormalizedRegion header body,NormalizedEnd final=>
  if tiled_output_fold_void_loopb lower step operation region&&
   normalized_rewrite_has_constant constants lower 0&&normalized_rewrite_has_constant constants step 1&&
   normalized_rewrite_empty_end"gpu.return"final then
   match tiled_output_fold_rewrite_row base lower step body,normalized_rewrite_loop_header operation base(base+1)%nat with
   |Some next,Some outer=>Some(fold_right NormalizedDo
    (NormalizedDo(NormalizedForInstruction outer(NormalizedRegion header next))tail)
    (lane_normalized_prefix base groups tiles rows columns))
   |_,_=>None end else None
 |_,_,_=>None end.
Fixpoint lane_rewrite_body base groups tiles rows columns site constants body:=match body,site with
 |NormalizedDo(NormalizedForInstruction operation region)following,O=>
  lane_rewrite_outer base groups tiles rows columns constants operation region following
 |NormalizedDo(NormalizedPrimitiveInstruction operation)following,S rest=>
  let next_constants:=match normalized_rewrite_index_constant operation with Some binding=>binding::constants|None=>constants end in
  match lane_rewrite_body base groups tiles rows columns rest next_constants following with
  |Some next=>Some(NormalizedDo(NormalizedPrimitiveInstruction operation)next)|None=>None end
 |_,_=>None end.
Definition lane_rewrite_source parameters source:=
 match lane_parameter_schema parameters,module_items source with
 |Some(site,groups,tiles,rows,columns),[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match function_body function with NormalizedRegion header body=>
  match lane_rewrite_body(normalized_rewrite_fresh_base function)groups tiles rows columns site[]body with
  |Some next=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
    {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;gpu_module_attributes:=gpu_module_attributes gpu;
    gpu_module_functions:=[normalized_rewrite_replace_function function(lane_group_launch groups tiles rows columns)(NormalizedRegion header next)]|}]|}
  |None=>None end end|_=>None end
 |_,_=>None end.
