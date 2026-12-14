(** * Candidate construction for [floating.reassociate_fma_carries].
    The serial output fold [%r = scf.for %b ... iter_args(%acc = %zero)] is
    replaced by a tile loop with [lanes] interleaved carries and a balanced
    XOR join tree whose root binds [%r]. Lane [l] of tile [t] runs the original
    block body for block [t*lanes+l]: a capture prefix computes the block and an
    activity flag, the original body is copied with fresh SSA names, and each
    sub-block iteration of the copy runs the original sub-block body when the
    lane is active and yields its carry otherwise. The root receives the
    constants used by the capture prefix, in the layout that
    [loop.distribute_carries] reads.
    This module only builds syntax. The registered pass re-admits the candidate,
    checks its decoded body against the original and proves the numerical
    budget; nothing here is trusted. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.

(** ** Identity renaming of normalized syntax *)
Definition fma_rename_pairs (rename:nat->nat) (pairs:list (nat*normalized_type)) :=
  map (fun pair=>(rename (fst pair),snd pair)) pairs.
Definition fma_rename_primitive (rename:nat->nat) operation : normalized_primitive :=
  {|primitive_name:=primitive_name operation;primitive_operands:=fma_rename_pairs rename (primitive_operands operation);
    primitive_results:=fma_rename_pairs rename (primitive_results operation);primitive_attributes:=primitive_attributes operation;
    primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Fixpoint fma_rename_region (rename:nat->nat) (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match fma_rename_body rename body with
  | Some next=>Some (NormalizedRegion {|normalized_block_count:=normalized_block_count header;
      normalized_block_arguments:=fma_rename_pairs rename (normalized_block_arguments header);
      normalized_region_attributes:=normalized_region_attributes header|} next)
  | None=>None end end
with fma_rename_body (rename:nat->nat) (body:normalized_body) {struct body} : option normalized_body :=
  match body with
  | NormalizedEnd operation=>Some (NormalizedEnd (fma_rename_primitive rename operation))
  | NormalizedDo instruction following=>match fma_rename_instruction rename instruction,fma_rename_body rename following with
    | Some head,Some tail=>Some (NormalizedDo head tail) | _,_=>None end
  | _=>None end
with fma_rename_instruction (rename:nat->nat) (instruction:normalized_instruction) {struct instruction} : option normalized_instruction :=
  match instruction with
  | NormalizedPrimitiveInstruction operation=>Some (NormalizedPrimitiveInstruction (fma_rename_primitive rename operation))
  | NormalizedForInstruction operation body=>match fma_rename_region rename body with
    | Some next=>Some (NormalizedForInstruction (fma_rename_primitive rename operation) next) | None=>None end
  | NormalizedIfInstruction operation yes no=>match fma_rename_region rename yes,fma_rename_region rename no with
    | Some first,Some second=>Some (NormalizedIfInstruction (fma_rename_primitive rename operation) first second)
    | _,_=>None end
  | UnsupportedStructuredInstruction _=>None end.

(** Identities defined inside a region: block arguments and results, in order. *)
Fixpoint fma_defined_region (region:normalized_region) {struct region} : list nat :=
  match region with NormalizedRegion header body=>map fst (normalized_block_arguments header)++fma_defined_body body end
with fma_defined_body (body:normalized_body) {struct body} : list nat :=
  match body with
  | NormalizedEnd _=>[]
  | NormalizedDo instruction following=>fma_defined_instruction instruction++fma_defined_body following
  | NormalizedVectorDo _ following | NormalizedPacketDo _ following | NormalizedMacroDo _ following=>fma_defined_body following end
with fma_defined_instruction (instruction:normalized_instruction) {struct instruction} : list nat :=
  match instruction with
  | NormalizedPrimitiveInstruction operation=>map fst (primitive_results operation)
  | NormalizedForInstruction operation body=>map fst (primitive_results operation)++fma_defined_region body
  | NormalizedIfInstruction operation yes no=>map fst (primitive_results operation)++fma_defined_region yes++fma_defined_region no
  | UnsupportedStructuredInstruction _=>[] end.
Fixpoint fma_index_of (id:nat) (ids:list nat) : option nat :=
  match ids with []=>None | head::tail=>if Nat.eqb id head then Some 0 else option_map S (fma_index_of id tail) end.
(** Lane renaming: the carry argument becomes the lane carry, every other
    identity defined in the block body moves to the lane block, the rest stays. *)
Definition fma_lane_rename (defined:list nat) (acc carry base:nat) (id:nat) : nat :=
  if Nat.eqb id acc then carry else match fma_index_of id defined with Some k=>base+k | None=>id end.

(** ** Normalized constructors *)
Definition fma_type_i32 := NormalizedInteger 32 Signless.
Definition fma_type_i1 := NormalizedInteger 1 Signless.
Definition fma_type_f32 := NormalizedFloating Binary32.
Definition fma_primitive name operands results attributes regions site : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attributes;
    primitive_region_count:=regions;primitive_static_site:=site|}.
Definition fma_constant id ty (value:Z) : normalized_instruction :=
  NormalizedPrimitiveInstruction (fma_primitive "arith.constant" [] [(id,ty)] [("value",IntegerLiteral value ty)] 0 (N.of_nat id)).
Definition fma_binary name attributes ty id first second : normalized_instruction :=
  NormalizedPrimitiveInstruction (fma_primitive name [(first,ty);(second,ty)] [(id,ty)] attributes 0 (N.of_nat id)).
Definition fma_compare_ult id first second : normalized_instruction :=
  NormalizedPrimitiveInstruction (fma_primitive "arith.cmpi" [(first,NormalizedIndex);(second,NormalizedIndex)] [(id,fma_type_i1)]
    [("predicate",ComparisonPredicate ULt)] 0 (N.of_nat id)).
Definition fma_yield operands : normalized_body :=
  NormalizedEnd (fma_primitive "scf.yield" operands [] [] 0 0).
Definition fma_block arguments : normalized_block_header :=
  {|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|}.
Definition fma_floats (ids:list nat) := map (fun id=>(id,fma_type_f32)) ids.
Fixpoint fma_chain_body (instructions:list normalized_instruction) (tail:normalized_body) :=
  match instructions with []=>tail | head::rest=>NormalizedDo head (fma_chain_body rest tail) end.

(** ** Decoding the selected fold *)
Record fma_fold_syntax := {
  fold_lower:nat; fold_upper:nat; fold_step:nat; fold_initial:nat; fold_result:nat;
  fold_induction:nat; fold_carry:nat; fold_body:normalized_body;
  fold_operation:normalized_primitive
}.
Definition decode_fma_fold (instruction:normalized_instruction) : option fma_fold_syntax :=
  match instruction with
  | NormalizedForInstruction operation (NormalizedRegion header body)=>
    match primitive_operands operation,primitive_results operation,normalized_block_arguments header with
    | [(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex);(initial,NormalizedFloating Binary32)],
      [(result,NormalizedFloating Binary32)],[(induction,NormalizedIndex);(carry,NormalizedFloating Binary32)]=>
      if String.eqb (primitive_name operation) "scf.for" && no_attributes (primitive_attributes operation) then
        Some {|fold_lower:=lower;fold_upper:=upper;fold_step:=step;fold_initial:=initial;fold_result:=result;
          fold_induction:=induction;fold_carry:=carry;fold_body:=body;fold_operation:=operation|}
      else None
    | _,_,_=>None end
  | _=>None end.
(** The block body ends with one carried sub-block loop and yields its result. *)
Record fma_block_syntax := {
  block_prefix:list normalized_instruction;
  block_operation:normalized_primitive;
  block_header:normalized_block_header;
  block_inner:normalized_body;
  block_inner_end:normalized_primitive;
  block_end:normalized_primitive
}.
Fixpoint fma_split_end (body:normalized_body) : option normalized_primitive :=
  match body with NormalizedEnd last=>Some last | NormalizedDo _ following=>fma_split_end following | _=>None end.
Fixpoint decode_fma_block (body:normalized_body) : option fma_block_syntax :=
  match body with
  | NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header inner)) (NormalizedEnd last)=>
    match fma_split_end inner with
    | Some inner_end=>Some {|block_prefix:=[];block_operation:=operation;block_header:=header;block_inner:=inner;
        block_inner_end:=inner_end;block_end:=last|}
    | None=>None end
  | NormalizedDo instruction following=>match decode_fma_block following with
    | Some block=>Some {|block_prefix:=instruction::block_prefix block;block_operation:=block_operation block;
        block_header:=block_header block;block_inner:=block_inner block;block_inner_end:=block_inner_end block;
        block_end:=block_end block|}
    | None=>None end
  | _=>None end.

(** ** Construction *)
Record fma_candidate_plan := {
  plan_lanes:nat;
  plan_blocks:Z;          (* constant value of the fold upper bound *)
  plan_base:nat;          (* first fresh identity *)
  plan_add_attributes:list (string*normalized_attribute);
  plan_index_attributes:list (string*normalized_attribute)
}.
(* Fresh identity layout: global constants first, then one block per lane. *)
Definition plan_tiles plan := plan_base plan.
Definition plan_width plan := plan_base plan+1.
Definition plan_capture_zero plan := plan_base plan+2.
Definition plan_thirty_two plan := plan_base plan+3.
Definition plan_mask plan := plan_base plan+4.
Definition plan_tile plan := plan_base plan+5.
Definition plan_global plan lane slot := plan_base plan+8+3*lane+slot.
Definition plan_lane_offset plan lane := plan_global plan lane 0.
Definition plan_group plan lane := plan_global plan lane 1.
Definition plan_shift plan lane := plan_global plan lane 2.
Definition plan_lane_block plan (defined:nat) lane := plan_base plan+8+3*plan_lanes plan+(defined+16)*lane.
Definition plan_carry plan defined lane := plan_lane_block plan defined lane.
Definition plan_full plan defined lane := plan_lane_block plan defined lane+1.
Definition plan_tile_base plan defined lane := plan_lane_block plan defined lane+2.
Definition plan_virtual plan defined lane := plan_lane_block plan defined lane+3.
Definition plan_raw plan defined lane := plan_lane_block plan defined lane+4.
Definition plan_active plan defined lane := plan_lane_block plan defined lane+5.
Definition plan_capture_tile plan defined lane := plan_lane_block plan defined lane+6.
Definition plan_capture_group plan defined lane := plan_lane_block plan defined lane+7.
Definition plan_capture_shift plan defined lane := plan_lane_block plan defined lane+8.
Definition plan_guard plan defined lane := plan_lane_block plan defined lane+9.
Definition plan_renamed plan defined lane := plan_lane_block plan defined lane+16.
Definition plan_tree_base plan defined := plan_lane_block plan defined (plan_lanes plan).

Definition fma_root_constants plan : list normalized_instruction :=
  [fma_constant (plan_tiles plan) NormalizedIndex ((plan_blocks plan+Z.of_nat (plan_lanes plan)-1)/Z.of_nat (plan_lanes plan))%Z;
   fma_constant (plan_width plan) NormalizedIndex (32*Z.of_nat (plan_lanes plan))%Z;
   fma_constant (plan_capture_zero plan) NormalizedIndex 0%Z;
   fma_constant (plan_thirty_two plan) NormalizedIndex 32%Z;
   fma_constant (plan_mask plan) fma_type_i32 255%Z]++
  flat_map (fun lane=>[fma_constant (plan_lane_offset plan lane) NormalizedIndex (32*Z.of_nat lane)%Z;
    fma_constant (plan_group plan lane) NormalizedIndex (Z.of_nat (lane/4));
    fma_constant (plan_shift plan lane) fma_type_i32 (Z.of_nat (4*(lane/4)))]) (seq 0 (plan_lanes plan)).

(** One lane component. [defined] lists the identities defined in the block body. *)
Definition fma_lane_component plan (fold:fma_fold_syntax) (block:fma_block_syntax) (defined:list nat) lane
  : option (list normalized_instruction*nat) :=
  let count:=List.length defined in
  let rename:=fma_lane_rename defined (fold_carry fold) (plan_carry plan count lane) (plan_renamed plan count lane) in
  let block_id:=rename (fold_induction fold) in
  let index_attributes:=plan_index_attributes plan in
  let prefix:=[fma_binary "arith.muli" index_attributes NormalizedIndex (plan_tile_base plan count lane) (plan_tile plan) (plan_width plan);
    fma_binary "arith.addi" index_attributes NormalizedIndex (plan_virtual plan count lane) (plan_tile_base plan count lane) (plan_lane_offset plan lane);
    fma_binary "arith.divui" [] NormalizedIndex (plan_raw plan count lane) (plan_virtual plan count lane) (plan_thirty_two plan);
    fma_binary "arith.remui" [] NormalizedIndex block_id (plan_raw plan count lane) (fold_upper fold);
    fma_compare_ult (plan_active plan count lane) (plan_raw plan count lane) (fold_upper fold);
    fma_binary "arith.addi" index_attributes NormalizedIndex (plan_capture_tile plan count lane) (plan_tile plan) (plan_capture_zero plan);
    fma_binary "arith.addi" index_attributes NormalizedIndex (plan_capture_group plan count lane) (plan_group plan lane) (fold_lower fold);
    fma_binary "arith.andi" [] fma_type_i32 (plan_capture_shift plan count lane) (plan_shift plan lane) (plan_mask plan)] in
  match block_header block with
  | {|normalized_block_count:=_;normalized_block_arguments:=[(_,NormalizedIndex);(carried,NormalizedFloating Binary32)]|} as header=>
    match fma_rename_body rename (fma_chain_body (block_prefix block) (NormalizedEnd (block_end block))),
      fma_rename_body rename (block_inner block) with
    | Some renamed_prefix,Some renamed_inner=>
      let guard:=NormalizedIfInstruction
        (fma_primitive "scf.if" [(plan_active plan count lane,fma_type_i1)] [(plan_guard plan count lane,fma_type_f32)] [] 2 (N.of_nat (plan_guard plan count lane)))
        (NormalizedRegion (fma_block []) renamed_inner)
        (NormalizedRegion (fma_block []) (fma_yield [(rename carried,fma_type_f32)])) in
      let loop:=NormalizedForInstruction (fma_rename_primitive rename (block_operation block))
        (NormalizedRegion {|normalized_block_count:=normalized_block_count header;
            normalized_block_arguments:=fma_rename_pairs rename (normalized_block_arguments header);
            normalized_region_attributes:=normalized_region_attributes header|}
          (NormalizedDo guard (fma_yield [(plan_guard plan count lane,fma_type_f32)]))) in
      let fix instructions body := match body with
        | NormalizedDo instruction following=>instruction::instructions following | _=>[] end in
      match fma_rename_primitive rename (block_operation block) with
      | {|primitive_results:=[(sum,_)]|}=>Some (prefix++instructions renamed_prefix++[loop],sum)
      | _=>None end
    | _,_=>None end
  | _=>None end.

(** Balanced XOR join: level [mask] node [i] joins nodes [i] and [i+mask] of the level above. *)
Fixpoint fma_tree_levels plan (defined:nat) (root:nat) (fuel:nat) (mask:nat) (previous:list nat) (next:nat) : list normalized_instruction :=
  match fuel with O=>[] | S fuel=>
    if Nat.eqb mask 0 then [] else
    let names:=map (fun lane=>if Nat.eqb mask 1 then root else next+lane) (seq 0 mask) in
    map (fun lane=>fma_binary "arith.addf" (plan_add_attributes plan) fma_type_f32 (nth lane names 0)
        (nth lane previous 0) (nth (lane+mask) previous 0)) (seq 0 mask)++
    fma_tree_levels plan defined root fuel (Nat.div2 mask) names (next+mask) end.

Definition fma_reassociated_fold plan (fold:fma_fold_syntax) : option (list normalized_instruction) :=
  match decode_fma_block (fold_body fold) with
  | None=>None
  | Some block=>
    let defined:=fma_defined_body (fold_body fold) in
    let count:=List.length defined in
    let lanes:=seq 0 (plan_lanes plan) in
    let components:=map (fma_lane_component plan fold block (fold_induction fold::fold_carry fold::defined)) lanes in
    if forallb (fun component=>match component with Some _=>true | None=>false end) components then
      let pieces:=flat_map (fun component=>match component with Some (instructions,_)=>instructions | None=>[] end) components in
      let sums:=map (fun component=>match component with Some (_,sum)=>sum | None=>0 end) components in
      let count:=S (S count) in
      let carries:=map (plan_carry plan count) lanes in
      let fulls:=map (plan_full plan count) lanes in
      let loop:=NormalizedForInstruction
        (fma_primitive "scf.for" ([(fold_lower fold,NormalizedIndex);(plan_tiles plan,NormalizedIndex);(fold_step fold,NormalizedIndex)]++
            fma_floats (repeat (fold_initial fold) (plan_lanes plan))) (fma_floats fulls) [] 1 (primitive_static_site (fold_operation fold)))
        (NormalizedRegion (fma_block ((plan_tile plan,NormalizedIndex)::fma_floats carries))
          (fma_chain_body pieces (fma_yield (fma_floats sums)))) in
      Some (loop::fma_tree_levels plan count (fold_result fold) (plan_lanes plan) (Nat.div2 (plan_lanes plan)) fulls (plan_tree_base plan count))
    else None end.

(** ** Locating the fold: sites [root; batch; row] index the operations of the
    kernel body, of the outer loop body and of the row loop body. *)
Fixpoint fma_body_split (position:nat) (body:normalized_body) : option (list normalized_instruction*normalized_instruction*normalized_body) :=
  match body,position with
  | NormalizedDo instruction following,O=>Some ([],instruction,following)
  | NormalizedDo instruction following,S rest=>match fma_body_split rest following with
    | Some (before,selected,after)=>Some (instruction::before,selected,after) | None=>None end
  | _,_=>None end.
Definition fma_body_join (before:list normalized_instruction) (tail:normalized_body) := fma_chain_body before tail.
Definition fma_replace_in_loop (instruction:normalized_instruction) (position:nat)
  (edit:list normalized_instruction->normalized_instruction->normalized_body->option normalized_body) : option normalized_instruction :=
  match instruction with
  | NormalizedForInstruction operation (NormalizedRegion header body)=>
    match fma_body_split position body with
    | Some (before,selected,after)=>match edit before selected after with
      | Some next=>Some (NormalizedForInstruction operation (NormalizedRegion header next)) | None=>None end
    | None=>None end
  | _=>None end.
(* Blocks value of the fold upper bound, found among root index constants. *)
Fixpoint fma_root_constant (instructions:list normalized_instruction) (id:nat) : option Z :=
  match instructions with
  | []=>None
  | NormalizedPrimitiveInstruction operation::rest=>match normalized_rewrite_index_constant operation with
    | Some (key,value)=>if Nat.eqb key id then Some value else fma_root_constant rest id
    | None=>fma_root_constant rest id end
  | _::rest=>fma_root_constant rest id end.
Fixpoint fma_first_attributes (name:string) (body:normalized_body) : option (list (string*normalized_attribute)) :=
  match body with
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
    if String.eqb (primitive_name operation) name then Some (primitive_attributes operation) else fma_first_attributes name following
  | NormalizedDo (NormalizedForInstruction _ (NormalizedRegion _ inner)) following=>
    match fma_first_attributes name inner with Some found=>Some found | None=>fma_first_attributes name following end
  | NormalizedDo _ following=>fma_first_attributes name following
  | _=>None end.

Definition fma_loop_body (instruction:normalized_instruction) : option normalized_body :=
  match instruction with NormalizedForInstruction _ (NormalizedRegion _ body)=>Some body | _=>None end.
(** The selected fold and the root instructions before the outer loop. *)
Definition fma_locate_fold (sites:list nat) (body:normalized_body) :
  option (list normalized_instruction*fma_fold_syntax) :=
  match sites with
  | [root_site;batch_site;row_site]=>
    match fma_body_split root_site body with
    | Some (root_before,batch,_)=>match fma_loop_body batch with
      | Some batch_body=>match fma_body_split batch_site batch_body with
        | Some (_,row,_)=>match fma_loop_body row with
          | Some row_body=>match fma_body_split row_site row_body with
            | Some (_,selected,_)=>match decode_fma_fold selected with
              | Some fold=>Some (root_before,fold) | None=>None end
            | None=>None end
          | None=>None end
        | None=>None end
      | None=>None end
    | None=>None end
  | _=>None end.
Definition fma_candidate_plan_of (base lanes:nat) (body:normalized_body) (root_before:list normalized_instruction)
  (fold:fma_fold_syntax) : option fma_candidate_plan :=
  match fma_root_constant root_before (fold_upper fold),
    fma_first_attributes "arith.mulf" (fold_body fold),fma_first_attributes "arith.muli" body with
  | Some blocks,Some add_attributes,Some index_attributes=>
    Some {|plan_lanes:=lanes;plan_blocks:=blocks;plan_base:=base;plan_add_attributes:=add_attributes;
      plan_index_attributes:=index_attributes|}
  | _,_,_=>None end.
Definition fma_reassociated_body (base lanes:nat) (sites:list nat) (body:normalized_body) : option normalized_body :=
  match sites,fma_locate_fold sites body with
  | [root_site;batch_site;row_site],Some (root_before,fold)=>
    match fma_candidate_plan_of base lanes body root_before fold with
    | None=>None
    | Some plan=>match fma_reassociated_fold plan fold,fma_body_split root_site body with
      | Some replacement,Some (before,batch,after)=>
        let edit_row before selected after:=Some (fma_body_join before (fma_chain_body replacement after)) in
        let edit_batch before selected after:=match fma_replace_in_loop selected row_site edit_row with
          | Some next=>Some (fma_body_join before (NormalizedDo next after)) | None=>None end in
        match fma_replace_in_loop batch batch_site edit_batch with
        | Some next=>Some (fma_body_join (before++fma_root_constants plan) (NormalizedDo next after))
        | None=>None end
      | _,_=>None end end
  | _,_=>None end.
Definition fma_reassociated_function (lanes:nat) (sites:list nat) (function:normalized_function) : option normalized_function :=
  match function_body function with
  | NormalizedRegion header body=>
    match fma_reassociated_body (normalized_rewrite_fresh_base function) lanes sites body with
    | Some next=>Some {|function_operation:=function_operation function;function_symbol:=function_symbol function;
        function_parameters:=function_parameters function;function_returns:=function_returns function;
        function_workgroup:=function_workgroup function;function_private:=function_private function;
        function_attributes:=function_attributes function;function_region_count:=function_region_count function;
        function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
        function_results:=function_results function;function_body:=NormalizedRegion header next|}
    | None=>None end end.
Definition fma_reassociated_source (lanes:nat) (sites:list nat) (source:normalized_module) : option normalized_module :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>match fma_reassociated_function lanes sites function with
      | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;
          module_items:=[GpuModuleItem {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
            gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
      | None=>None end
    | _=>None end
  | _=>None end.
