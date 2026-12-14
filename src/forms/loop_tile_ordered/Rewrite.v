(** Candidate construction for ordered lane-based tiling. A public extension
    must also check decoded correspondence, admission and complete refinement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite rewrite.NormalizedMacroFreshening.
From Kcert.Forms.integer_operands Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition ordered_tile_constant id value : normalized_instruction :=
 NormalizedPrimitiveInstruction{|primitive_name:="arith.constant";primitive_operands:=[];
 primitive_results:=[(id,NormalizedIndex)];primitive_attributes:=[("value",IntegerLiteral value NormalizedIndex)];
 primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition ordered_tile_header lower upper step initial results : normalized_primitive :=
 {|primitive_name:="scf.for";primitive_operands:=[(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)]++initial;
 primitive_results:=results;primitive_attributes:=[];primitive_region_count:=1;primitive_static_site:=N.of_nat lower|}.
Definition ordered_tile_block arguments : normalized_block_header:=
 {|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|}.
Definition ordered_tile_yield operands : normalized_body:=NormalizedEnd
 {|primitive_name:="scf.yield";primitive_operands:=operands;primitive_results:=[];
 primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition ordered_tile_bindings base (types:list normalized_type) :=combine(seq base(List.length types))types.
Definition ordered_tile_selected (constants:list(nat*Z)) base width stride operation region following : option normalized_body:=
 match primitive_operands operation,region with
 |(lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::initial,
  NormalizedRegion header body=>match normalized_block_arguments header with
  |(induction,NormalizedIndex)::arguments=>
   if String.eqb(primitive_name operation)"scf.for" && Nat.eqb(primitive_region_count operation)1 &&
    no_attributes(primitive_attributes operation) && Nat.eqb(normalized_block_count header)1 &&
    no_attributes(normalized_region_attributes header) &&
    Nat.eqb(List.length initial)(List.length arguments) &&
    Nat.eqb(List.length(primitive_results operation))(List.length arguments) &&
    (2<=?width) && (width<=?64) &&(0<?stride)
   then
    let n:=List.length arguments in
    let types:=map snd arguments in
    let outer_args:=ordered_tile_bindings(base+16)%nat types in
    let group_args:=ordered_tile_bindings(base+16+n)%nat types in
    let group_results:=ordered_tile_bindings(base+16+2*n)%nat types in
    let inner_results:=ordered_tile_bindings(base+16+3*n)%nat types in
    let tail_results:=ordered_tile_bindings(base+16+4*n)%nat types in
    let inner_body:=fold_right NormalizedDo(fst(freshen_normalized_macro_body(base+16+5*n)%nat body))
     [normalized_rewrite_index_binary "arith.muli"(base+7)%nat(base+11)%nat(base+3)%nat;
      normalized_rewrite_index_binary "arith.addi"(base+8)%nat lower(base+7)%nat;
      normalized_rewrite_index_binary "arith.muli"(base+9)%nat(base+12)%nat step;
      normalized_rewrite_index_binary "arith.addi" induction(base+8)%nat(base+9)%nat]in
    let inner:=NormalizedForInstruction
     (ordered_tile_header base(base+2)%nat(base+1)%nat group_args inner_results)
     (NormalizedRegion(ordered_tile_block(((base+12)%nat,NormalizedIndex)::arguments))inner_body)in
    let groups:=NormalizedForInstruction
     (ordered_tile_header base(base+4)%nat(base+1)%nat outer_args group_results)
     (NormalizedRegion(ordered_tile_block(((base+11)%nat,NormalizedIndex)::group_args))
      (NormalizedDo inner(ordered_tile_yield inner_results)))in
    let tail:=NormalizedForInstruction
     (ordered_tile_header(base+6)%nat upper step group_results tail_results)
     (NormalizedRegion header body)in
    let controls:=
     [ordered_tile_constant base 0;ordered_tile_constant(base+1)%nat 1;
      ordered_tile_constant(base+2)%nat width;ordered_tile_constant(base+3)%nat(width*stride);
      normalized_rewrite_index_binary "arith.divui"(base+4)%nat upper(base+3)%nat;
      normalized_rewrite_index_binary "arith.muli"(base+13)%nat(base+4)%nat(base+3)%nat;
      normalized_rewrite_index_binary "arith.addi"(base+6)%nat lower(base+13)%nat]in
    let wrapper:=NormalizedForInstruction
     (ordered_tile_header lower step step initial(primitive_results operation))
     (NormalizedRegion(ordered_tile_block(((base+10)%nat,NormalizedIndex)::outer_args))
      (fold_right NormalizedDo(NormalizedDo groups(NormalizedDo tail(ordered_tile_yield tail_results)))controls))in
    Some(NormalizedDo wrapper following)

   else None
  |_=>None end
 |_,_=>None end.
Fixpoint ordered_tile_region base width stride constants path(region:normalized_region){struct region}:option normalized_region:=
 match region with NormalizedRegion header body=>match ordered_tile_body base width stride constants path body with
 |Some next=>Some(NormalizedRegion header next)|None=>None end end
with ordered_tile_body base width stride constants path(body:normalized_body){struct body}:option normalized_body:=
 match body,path with
 |NormalizedDo(NormalizedForInstruction operation region)following,[0%nat]=>
  ordered_tile_selected constants base width stride operation region following
 |NormalizedDo instruction following,0%nat::rest=>match ordered_tile_instruction base width stride constants rest instruction with
  |Some next=>Some(NormalizedDo next following)|None=>None end
 |NormalizedDo instruction following,S position::rest=>match ordered_tile_body base width stride
   (match instruction with NormalizedPrimitiveInstruction operation=>match normalized_rewrite_index_constant operation with Some binding=>binding::constants|None=>constants end|_=>constants end)
   (position::rest)following with
  |Some next=>Some(NormalizedDo instruction next)|None=>None end
 |_,_=>None end
with ordered_tile_instruction base width stride constants path(instruction:normalized_instruction){struct instruction}:option normalized_instruction:=
 match instruction,path with
 |NormalizedForInstruction operation body,_::_=>match ordered_tile_region base width stride constants path body with
  |Some next=>Some(NormalizedForInstruction operation next)|None=>None end
 |NormalizedIfInstruction operation yes no,0%nat::rest=>match ordered_tile_region base width stride constants rest yes with
  |Some next=>Some(NormalizedIfInstruction operation next no)|None=>None end
 |NormalizedIfInstruction operation yes no,1%nat::rest=>match ordered_tile_region base width stride constants rest no with
  |Some next=>Some(NormalizedIfInstruction operation yes next)|None=>None end
 |_,_=>None end.
Definition ordered_tile_source parameters source:=
 match parameter_integers parameters,parameter_strings parameters,module_items source with
 |[width;stride],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match ordered_tile_region(normalized_rewrite_fresh_base function)width stride[](parameter_sites parameters)(function_body function)with
 |Some body=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[operand_function_body function body]|}]|}
 |None=>None end
 |_=>None end
 |_,_,_=>None end.

(** All generated controls stay in the selected loop's scoped body. *)
Theorem ordered_tile_selected_keeps_parent_scope : forall constants base width stride operation header body following next lower upper step initial induction arguments,
 primitive_operands operation=(lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::initial ->
 normalized_block_arguments header=(induction,NormalizedIndex)::arguments ->
 ordered_tile_selected constants base width stride operation(NormalizedRegion header body)following=Some next ->
 exists wrapper nested,
 next=NormalizedDo(NormalizedForInstruction wrapper nested)following /\
 primitive_operands wrapper=[(lower,NormalizedIndex);(step,NormalizedIndex);(step,NormalizedIndex)]++initial /\
 primitive_results wrapper=primitive_results operation.
Proof.
 intros constants base width stride operation header body following next lower upper step initial induction arguments Operands Arguments Rewritten.
 unfold ordered_tile_selected in Rewritten;rewrite Operands,Arguments in Rewritten.
 destruct(_ && _)%bool;[|discriminate].
 inversion Rewritten;subst next;eexists;eexists;repeat split;reflexivity.
Qed.
Theorem ordered_tile_selected_checks_parameters : forall constants base width stride operation header body following next lower upper step initial induction arguments,
 primitive_operands operation=(lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::initial ->
 normalized_block_arguments header=(induction,NormalizedIndex)::arguments ->
 ordered_tile_selected constants base width stride operation(NormalizedRegion header body)following=Some next ->
 (2<=?width)=true /\(width<=?64)=true /\(0<?stride)=true.
Proof.
 intros constants base width stride operation header body following next lower upper step initial induction arguments Operands Arguments Rewritten.
 unfold ordered_tile_selected in Rewritten;rewrite Operands,Arguments in Rewritten.
 destruct(_ && _)%bool eqn:Checked;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Checked;tauto.
Qed.
