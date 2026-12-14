(** * Normalized staged row-scan candidate.
    One workgroup of 32 lanes owns [rows_per_block] consecutive rows. Each tile of
    [32*chunks] columns is copied into FP32 workgroup scratch from registers loaded
    one tile ahead, scanned by the row owner with the source's own operation, and
    copied out. Three barriers separate the phases of each tile. Identifiers follow a
    fixed layout above the three source parameters. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingOps NormalizedTypes NormalizedFloating NormalizedPrimitive
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.

(** ** Identifier layout *)
Definition id_input:=0%nat. Definition id_output:=1%nat. Definition id_rows:=2%nat. Definition id_tile:=2000%nat.
Definition id_zero:=4%nat. Definition id_one:=5%nat. Definition id_group:=6%nat. Definition id_width:=7%nat.
Definition id_pitch:=8%nat. Definition id_columns:=9%nat. Definition id_initial:=10%nat. Definition id_filler:=11%nat.
Definition id_lane:=12%nat. Definition id_block:=13%nat. Definition id_first:=14%nat. Definition id_own_row:=15%nat.
Definition id_owner_lane:=16%nat. Definition id_owner_active:=17%nat. Definition id_owner:=18%nat. Definition id_own_base:=19%nat.
Definition id_scan_bound:=20%nat.
Definition id_start:=40%nat. Definition id_carry:=41%nat. Definition id_last:=42%nat. Definition id_next_start:=43%nat.
Definition id_more:=44%nat. Definition id_next:=45%nat. Definition id_j:=47%nat.
Definition id_acc:=48%nat. Definition id_cell:=49%nat. Definition id_x:=50%nat. Definition id_sum:=51%nat.
Definition id_branch:=52%nat.
Definition id_member member:=(60+4*member)%nat. Definition id_row member:=(61+4*member)%nat.
Definition id_active member:=(62+4*member)%nat. Definition id_row_base member:=(63+4*member)%nat.
Definition id_fetch member:=(130+member)%nat.
Definition id_offset chunk:=(150+2*chunk)%nat. Definition id_column chunk:=(151+2*chunk)%nat.
Definition id_out_index chunk:=(170+2*chunk)%nat. Definition id_out_value chunk:=(171+2*chunk)%nat.
Definition id_global pair:=(200+4*pair)%nat. Definition id_cell_offset pair:=(201+4*pair)%nat.
Definition id_tile_cell pair:=(202+4*pair)%nat. Definition id_first_value pair:=(203+4*pair)%nat.
Definition id_carried pair:=(460+pair)%nat. Definition id_result pair:=(530+pair)%nat.
Definition id_next_index pair:=(600+2*pair)%nat. Definition id_next_value pair:=(601+2*pair)%nat.
Definition site_copy:=9001%N. Definition site_scan:=9002%N. Definition site_out:=9003%N.
(** A masked scan's mask parameter, mask-word tile and mask-word identifiers. *)
Definition id_mask:=3%nat. Definition id_mtile:=2001%nat.
Definition id_four:=21%nat. Definition id_eight:=22%nat. Definition id_byte_mask:=23%nat. Definition id_mpitch:=24%nat.
Definition id_wcolumns:=25%nat. Definition id_own_mbase:=26%nat. Definition id_next_wstart:=46%nat.
Definition id_jq:=53%nat. Definition id_jr:=54%nat. Definition id_mc:=55%nat. Definition id_wf:=56%nat. Definition id_word:=57%nat.
Definition id_shift_index:=58%nat. Definition id_shift:=59%nat.
Definition id_wraw:=1064%nat. Definition id_wbranch:=1065%nat.
Definition id_shifted:=1066%nat. Definition id_byte:=1067%nat. Definition id_weight:=1068%nat. Definition id_product:=1069%nat.
Definition id_row_wbase member:=(740+member)%nat.
Definition id_woffset chunk:=(1050+2*chunk)%nat. Definition id_wcolumn chunk:=(1051+2*chunk)%nat.
Definition id_wglobal pair:=(760+4*pair)%nat. Definition id_wcell_offset pair:=(761+4*pair)%nat.
Definition id_wcell pair:=(762+4*pair)%nat. Definition id_wfirst pair:=(763+4*pair)%nat.
Definition id_wcarried pair:=(900+pair)%nat. Definition id_wresult pair:=(940+pair)%nat.
Definition id_wnext_index pair:=(980+2*pair)%nat. Definition id_wnext_value pair:=(981+2*pair)%nat.

Record staged_layout := {
  staged_rows_per_block:nat;
  staged_chunks:nat;
  staged_columns:Z;
  staged_input_type:normalized_type;
  staged_output_type:normalized_type;
  staged_initial_bits:Z;
  staged_operation:normalized_primitive;   (* the source operation, with its own operands *)
  staged_operation_acc:nat;                (* source identifiers of the carry and the loaded value *)
  staged_operation_value:nat;
  staged_exclusive:bool;                   (* store the carry, not the result, to each scanned cell *)
  staged_reverse:bool;                     (* scan each row from its last column down *)
  staged_masked:bool;                      (* multiply each element by the converted byte of a mask word *)
  staged_mask_type:normalized_type;        (* the mask's word view *)
  staged_weight:normalized_primitive;      (* the source's byte conversion, with its own operand *)
  staged_weight_byte:nat;
  staged_product:normalized_primitive;     (* the source's element product, with its own operands *)
  staged_product_x:nat;
  staged_product_weight:nat;
}.

Section Generator.
Variable layout:staged_layout.
Local Notation R:=(staged_rows_per_block layout).
Local Notation K:=(staged_chunks layout).
Definition staged_width:=(32*Z.of_nat K)%Z.
Definition staged_pitch:=(staged_width+1)%Z.
Definition staged_members:=seq 0 R.
Definition staged_chunk_list:=seq 0 K.
Definition staged_pairs:=list_prod staged_members staged_chunk_list.
Definition pair_index (pair:nat*nat):=(fst pair*K+snd pair)%nat.
Definition tile_type:=NormalizedFloatingMemref Binary32 WorkgroupSpace [Some (Z.of_nat R*staged_pitch)] NormalizedIdentity.

Definition ix:=NormalizedIndex. Definition i1:=NormalizedInteger 1 Signless. Definition f32:=NormalizedFloating Binary32.
Definition i32:=NormalizedInteger 32 Signless.
Definition masked_items {A} (items:list A) := if staged_masked layout then items else [].
Definition staged_mpitch:=(8*Z.of_nat K+1)%Z.
Definition mtile_type:=NormalizedFloatingMemref Binary32 WorkgroupSpace [Some (Z.of_nat R*staged_mpitch)] NormalizedIdentity.
Definition staged_wchunks:=seq 0 (K/4).
Definition staged_wpairs:=list_prod staged_members staged_wchunks.
Definition wpair_index (pair:nat*nat):=(fst pair*(K/4)+snd pair)%nat.
Definition prim name operands results attributes regions site :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
    primitive_attributes:=attributes;primitive_region_count:=regions;primitive_static_site:=site|}.
Definition op id name operands results attributes := NormalizedPrimitiveInstruction (prim name operands results attributes 0 (N.of_nat id)).
Definition region arguments body := NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|} body.
Definition yield values := NormalizedEnd (prim "scf.yield" values [] [] 0 0).
Definition sequence items body := fold_right NormalizedDo body items.
Definition constant_index id value := op id "arith.constant" [] [(id,ix)] [("value",IntegerLiteral value ix)].
Definition constant_float id bits := op id "arith.constant" [] [(id,f32)] [("value",FloatingAttribute (FloatingLiteral bits f32))].
Definition add_index id left right := op id "arith.addi" [(left,ix);(right,ix)] [(id,ix)] [].
Definition multiply_index id left right := op id "arith.muli" [(left,ix);(right,ix)] [(id,ix)] [].
Definition below id left right := op id "arith.cmpi" [(left,ix);(right,ix)] [(id,i1)] [("predicate",ComparisonPredicate ULt)].
Definition both id left right := op id "arith.andi" [(left,i1);(right,i1)] [(id,i1)] [].
Definition choose id condition yes no := op id "arith.select" [(condition,i1);(yes,ix);(no,ix)] [(id,ix)] [].
Definition query id name := op id name [] [(id,ix)] [("dimension",DimensionAttribute AxisX)].
Definition load_float id view view_type index := op id "memref.load" [(view,view_type);(index,ix)] [(id,f32)] [].
Definition store_float value view view_type index := op 0 "memref.store" [(value,f32);(view,view_type);(index,ix)] [] [].
Definition barrier site := NormalizedPrimitiveInstruction (prim "gpu.barrier" [] [] [] 0 site).
Definition branch condition results yes no :=
  NormalizedIfInstruction (prim "scf.if" [(condition,i1)] results [] 2 0) yes no.
Definition counted results lower upper step initial body :=
  NormalizedForInstruction (prim "scf.for" ([(lower,ix);(upper,ix);(step,ix)]++initial) results [] 1 0) body.
Definition retarget id rename (source:normalized_primitive) :=
  NormalizedPrimitiveInstruction {|primitive_name:=primitive_name source;
    primitive_operands:=map (fun pair=>(rename (fst pair),snd pair)) (primitive_operands source);
    primitive_results:=[(id,f32)];primitive_attributes:=primitive_attributes source;
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition constant_word id value := op id "arith.constant" [] [(id,i32)] [("value",IntegerLiteral value i32)].
Definition divide_index id left right := op id "arith.divui" [(left,ix);(right,ix)] [(id,ix)] [].
Definition remainder_index id left right := op id "arith.remui" [(left,ix);(right,ix)] [(id,ix)] [].
Definition load_word id view view_type index := op id "memref.load" [(view,view_type);(index,ix)] [(id,i32)] [].
Definition word_to_float id word := op id "arith.bitcast" [(word,i32)] [(id,f32)] [].
Definition float_to_word id value := op id "arith.bitcast" [(value,f32)] [(id,i32)] [].
Definition index_word id value := op id "arith.index_castui" [(value,ix)] [(id,i32)] [].
Definition shift_word id left right := op id "arith.shrui" [(left,i32);(right,i32)] [(id,i32)] [].
Definition and_word id left right := op id "arith.andi" [(left,i32);(right,i32)] [(id,i32)] [].
Definition operation id acc value :=
  let rename operand:=if Nat.eqb operand (staged_operation_acc layout) then acc
    else if Nat.eqb operand (staged_operation_value layout) then value else operand in
  NormalizedPrimitiveInstruction {|primitive_name:=primitive_name (staged_operation layout);
    primitive_operands:=map (fun pair=>(rename (fst pair),snd pair)) (primitive_operands (staged_operation layout));
    primitive_results:=[(id,f32)];primitive_attributes:=primitive_attributes (staged_operation layout);
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.

Definition member_setup member := [
  constant_index (id_member member) (Z.of_nat member);
  add_index (id_row member) id_first (id_member member);
  below (id_active member) (id_row member) id_rows;
  multiply_index (id_row_base member) (id_row member) id_columns].
Definition step_index id left right :=
  op id (if staged_reverse layout then "arith.subi" else "arith.addi") [(left,ix);(right,ix)] [(id,ix)] [].
Definition offset_value chunk :=
  if staged_reverse layout then staged_columns layout-1-32*Z.of_nat chunk else 32*Z.of_nat chunk.
Definition chunk_setup chunk := [
  constant_index (id_offset chunk) (offset_value chunk);
  step_index (id_column chunk) (id_offset chunk) id_lane].
Definition pair_setup (pair:nat*nat) := let p:=pair_index pair in [
  add_index (id_global p) (id_row_base (fst pair)) (id_column (snd pair));
  constant_index (id_cell_offset p) (Z.of_nat (fst pair)*staged_pitch+32*Z.of_nat (snd pair));
  add_index (id_tile_cell p) (id_cell_offset p) id_lane].
Definition first_load (pair:nat*nat) := let p:=pair_index pair in
  branch (id_active (fst pair)) [(id_first_value p,f32)]
    (region [] (sequence [load_float id_branch id_input (staged_input_type layout) (id_global p)] (yield [(id_branch,f32)])))
    (region [] (yield [(id_filler,f32)])).
(** The masked prefix: word constants, word rows, word columns, word-pair indices and cells, and first words. *)
Definition word_branch index :=
  region [] (sequence [load_word id_wraw id_mask (staged_mask_type layout) index;word_to_float id_wbranch id_wraw]
    (yield [(id_wbranch,f32)])).
Definition mask_constants := [
  constant_index id_four 4;constant_index id_eight 8;constant_word id_byte_mask 255;
  constant_index id_mpitch staged_mpitch;constant_index id_wcolumns (staged_columns layout/4);
  multiply_index id_own_mbase id_lane id_mpitch].
Definition word_member_setup member := [multiply_index (id_row_wbase member) (id_row member) id_wcolumns].
Definition word_chunk_setup chunk := [constant_index (id_woffset chunk) (32*Z.of_nat chunk);add_index (id_wcolumn chunk) (id_woffset chunk) id_lane].
Definition word_pair_setup (pair:nat*nat) := let w:=wpair_index pair in [
  add_index (id_wglobal w) (id_row_wbase (fst pair)) (id_wcolumn (snd pair));
  constant_index (id_wcell_offset w) (Z.of_nat (fst pair)*staged_mpitch+32*Z.of_nat (snd pair));
  add_index (id_wcell w) (id_wcell_offset w) id_lane].
Definition word_first_load (pair:nat*nat) := let w:=wpair_index pair in
  branch (id_active (fst pair)) [(id_wfirst w,f32)] (word_branch (id_wglobal w)) (region [] (yield [(id_filler,f32)])).
Definition mask_prefix := mask_constants++flat_map word_member_setup staged_members++flat_map word_chunk_setup staged_wchunks++
  flat_map word_pair_setup staged_wpairs++map word_first_load staged_wpairs.

Definition prefix := [
  constant_index id_zero 0;constant_index id_one 1;constant_index id_group (Z.of_nat R);
  constant_index id_width staged_width;constant_index id_pitch staged_pitch;constant_index id_columns (staged_columns layout);
  constant_float id_initial (staged_initial_bits layout);constant_float id_filler 0;
  query id_lane "gpu.thread_id";query id_block "gpu.block_id";
  multiply_index id_first id_block id_group;add_index id_own_row id_first id_lane;
  below id_owner_lane id_lane id_group;below id_owner_active id_own_row id_rows;
  both id_owner id_owner_lane id_owner_active;multiply_index id_own_base id_lane id_pitch;
  choose id_scan_bound id_owner id_width id_zero]++
  flat_map member_setup staged_members++flat_map chunk_setup staged_chunk_list++flat_map pair_setup staged_pairs++
  map first_load staged_pairs++masked_items mask_prefix.

Definition copy_in member :=
  branch (id_active member) []
    (region [] (sequence (map (fun chunk=>store_float (id_carried (pair_index (member,chunk))) id_tile tile_type
      (id_tile_cell (pair_index (member,chunk)))) staged_chunk_list++
      masked_items (map (fun chunk=>store_float (id_wcarried (wpair_index (member,chunk))) id_mtile mtile_type
        (id_wcell (wpair_index (member,chunk)))) staged_wchunks)) (yield [])))
    (region [] (yield [])).
Definition fetch member := both (id_fetch member) (id_active member) id_more.
Definition next_load (pair:nat*nat) := let p:=pair_index pair in [
  step_index (id_next_index p) (id_global p) id_next_start;
  branch (id_fetch (fst pair)) [(id_next_value p,f32)]
    (region [] (sequence [load_float id_branch id_input (staged_input_type layout) (id_next_index p)] (yield [(id_branch,f32)])))
    (region [] (yield [(id_carried p,f32)]))].
Definition word_next_load (pair:nat*nat) := let w:=wpair_index pair in [
  add_index (id_wnext_index w) (id_wglobal w) id_next_wstart;
  branch (id_fetch (fst pair)) [(id_wnext_value w,f32)] (word_branch (id_wnext_index w)) (region [] (yield [(id_wcarried w,f32)]))].
(** The masked element: byte [j mod 4] of the row's word [j / 4], converted and multiplied with the source's operations. *)
Definition element := masked_items [
  divide_index id_jq id_j id_four;remainder_index id_jr id_j id_four;add_index id_mc id_own_mbase id_jq;
  load_float id_wf id_mtile mtile_type id_mc;float_to_word id_word id_wf;
  multiply_index id_shift_index id_jr id_eight;index_word id_shift id_shift_index;
  shift_word id_shifted id_word id_shift;and_word id_byte id_shifted id_byte_mask;
  retarget id_weight (fun operand=>if Nat.eqb operand (staged_weight_byte layout) then id_byte else operand) (staged_weight layout);
  retarget id_product (fun operand=>if Nat.eqb operand (staged_product_x layout) then id_x
    else if Nat.eqb operand (staged_product_weight layout) then id_weight else operand) (staged_product layout)].
Definition element_value := if staged_masked layout then id_product else id_x.
(** Only owner lanes scan: the loop's upper bound is the tile width for them and zero otherwise. *)
Definition scan :=
  counted [(id_next,f32)] id_zero id_scan_bound id_one [(id_carry,f32)]
    (region [(id_j,ix);(id_acc,f32)] (sequence ([
      add_index id_cell id_own_base id_j;load_float id_x id_tile tile_type id_cell]++element++[operation id_sum id_acc element_value;
      store_float (if staged_exclusive layout then id_acc else id_sum) id_tile tile_type id_cell]) (yield [(id_sum,f32)]))).
Definition copy_out member :=
  branch (id_active member) []
    (region [] (sequence (flat_map (fun chunk=>let p:=pair_index (member,chunk) in [
      step_index (id_out_index chunk) (id_global p) id_start;
      load_float (id_out_value chunk) id_tile tile_type (id_tile_cell p);
      store_float (id_out_value chunk) id_output (staged_output_type layout) (id_out_index chunk)]) staged_chunk_list) (yield [])))
    (region [] (yield [])).
Definition tile_body :=
  sequence (map copy_in staged_members++[barrier site_copy;
    add_index id_next_start id_start id_width;below id_more id_next_start id_columns]++
    masked_items [divide_index id_next_wstart id_next_start id_four]++
    map fetch staged_members++flat_map next_load staged_pairs++masked_items (flat_map word_next_load staged_wpairs)++
    [scan;barrier site_scan]++
    map copy_out staged_members++[barrier site_out])
  (yield ((id_next,f32)::map (fun pair=>(id_next_value (pair_index pair),f32)) staged_pairs++
    masked_items (map (fun pair=>(id_wnext_value (wpair_index pair),f32)) staged_wpairs))).
Definition tile_loop :=
  counted ((id_last,f32)::map (fun pair=>(id_result (pair_index pair),f32)) staged_pairs++
      masked_items (map (fun pair=>(id_wresult (wpair_index pair),f32)) staged_wpairs))
    id_zero id_columns id_width ((id_initial,f32)::map (fun pair=>(id_first_value (pair_index pair),f32)) staged_pairs++
      masked_items (map (fun pair=>(id_wfirst (wpair_index pair),f32)) staged_wpairs))
    (region ((id_start,ix)::(id_carry,f32)::map (fun pair=>(id_carried (pair_index pair),f32)) staged_pairs++
      masked_items (map (fun pair=>(id_wcarried (wpair_index pair),f32)) staged_wpairs)) tile_body).
Definition staged_body := sequence (prefix++[tile_loop]) (NormalizedEnd (prim "gpu.return" [] [] [] 0 0)).

Definition staged_function (source:normalized_function) (shape:launch_shape) : normalized_function :=
  {|function_operation:=function_operation source;function_symbol:=function_symbol source;
    function_parameters:=function_parameters source;function_returns:=function_returns source;
    function_workgroup:=(id_tile,tile_type)::masked_items [(id_mtile,mtile_type)];function_private:=[];
    function_attributes:=normalized_rewrite_launch_attributes shape (function_attributes source);
    function_region_count:=function_region_count source;function_extra_fields:=function_extra_fields source;
    function_operands:=function_operands source;function_results:=function_results source;
    function_body:=region (function_parameters source++(id_tile,tile_type)::masked_items [(id_mtile,mtile_type)]) staged_body|}.
End Generator.

Definition staged_module layout (source:normalized_module) shape : option normalized_module :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
        module_attributes:=module_attributes source;module_items:=[GpuModuleItem
          {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
            gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[staged_function layout function shape]|}]|}
    | _=>None end
  | _=>None end.
