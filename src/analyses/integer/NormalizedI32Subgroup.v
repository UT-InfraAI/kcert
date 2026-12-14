(** Finite, source-derived plans for full-warp modular i32 lowering.
    The accepted function retains its complete scalar reference expansion. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedFloating NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedMacro
 NormalizedTernaryDot NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref LaunchContext.
From Kcert.Analyses Require Import rewrite.NormalizedFunctionBody rewrite.NormalizedSourceRewrite integer.SubgroupSourceRecipe integer.SubgroupSourceExecution.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition subgroup_type_eq_dec:forall first second:normalized_type,{first=second}+{first<>second}.
Proof. exact normalized_type_eq_dec. Defined.
Definition normalized_type_eqb first second:=if subgroup_type_eq_dec first second then true else false.
Definition subgroup_annotations_eq_dec:forall first second:list(nat*normalized_type),{first=second}+{first<>second}.
Proof. kdec. Defined.
Fixpoint subgroup_dot_final carry lanes:=match lanes with[]=>carry|lane::following=>subgroup_dot_final(dot_lane_sum lane)following end.

Definition subgroup_empty_attributes operation:=
 if String.eqb(primitive_name operation)"arith.mulf"then
 match primitive_attributes operation with
 |[(key,FloatingAttribute(FloatingFastMath[]))]=>if String.eqb key "fastmath"then[]else primitive_attributes operation
 |_=>primitive_attributes operation end else dot_plain_attributes operation.
Definition subgroup_primitive_shape operation:=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
 primitive_results:=primitive_results operation;primitive_attributes:=subgroup_empty_attributes operation;
 primitive_region_count:=primitive_region_count operation;primitive_static_site:=0%N|}.
Definition subgroup_primitive_is operation expected:=dot_primitive_eqb(subgroup_primitive_shape operation)expected.
Definition subgroup_endb name operation:=subgroup_primitive_is operation(dot_primitive name[][][]).
Definition subgroup_headerb arguments header:=Nat.eqb(normalized_block_count header)1&&
 (if subgroup_annotations_eq_dec(normalized_block_arguments header)arguments then true else false)&&
 match normalized_region_attributes header with []=>true|_=>false end.
Definition subgroup_one_result operation:=match primitive_results operation with[(id,_) ]=>Some id|_=>None end.
Definition subgroup_binary_ids operation:=match primitive_operands operation,primitive_results operation with
 |[(lhs,_);(rhs,_)],[(result,_) ]=>Some(lhs,rhs,result)|_,_=>None end.
Definition subgroup_loop_header operands results:=
 {|primitive_name:="scf.for";primitive_operands:=operands;primitive_results:=results;
 primitive_attributes:=[];primitive_region_count:=1;primitive_static_site:=0%N|}.
Fixpoint subgroup_take_primitives body:=match body with
 |NormalizedDo(NormalizedPrimitiveInstruction operation)following=>
   let '(prefix,tail):=subgroup_take_primitives following in(operation::prefix,tail)
 |_ =>([],body)end.
Definition subgroup_constant_value root identity ty:=
 fold_right(fun operation found=>match primitive_results operation,primitive_attributes operation with
 |[(id,actual)],[(_,IntegerLiteral value declared)]=>
  if Nat.eqb identity id&&normalized_type_eqb actual ty&&normalized_type_eqb declared ty&&
   subgroup_primitive_is operation(dot_constant id ty value)then Some value else found
 |_,_=>found end)None root.
Definition subgroup_root_constantb operation:=match primitive_results operation,primitive_attributes operation with
 |[(id,ty)],[(_,IntegerLiteral value _) ]=>
  (normalized_type_eqb ty NormalizedIndex||normalized_type_eqb ty dot_i32)&&subgroup_primitive_is operation(dot_constant id ty value)
 |_,_=>false end.
Definition subgroup_has_constant root id ty value:=match subgroup_constant_value root id ty with
 |Some actual=>Z.eqb actual value|None=>false end.

Record subgroup_word_plan:={
 subgroup_word_induction:nat;subgroup_word_carry:nat;subgroup_word_result:nat;subgroup_word_initial:nat;
 subgroup_word_region:normalized_region;subgroup_word_prefix:list normalized_primitive;
 subgroup_word_dot:option normalized_ternary_dot}.
Definition subgroup_check_word_tail root zero one columns count activation activation_ty weights weights_ty wordbase
 header region:option subgroup_word_plan:=
 match primitive_operands header,primitive_results header,region with
 |[(lo,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex);(initial,ty)],[(result,outty)],
  NormalizedRegion arguments body=>
  match normalized_block_arguments arguments with
  |[(induction,NormalizedIndex);(carry,carryty)]=>
   if Nat.eqb lo zero&&Nat.eqb upper count&&Nat.eqb step one&&normalized_type_eqb ty dot_i32&&
    normalized_type_eqb outty dot_i32&&normalized_type_eqb carryty dot_i32&&
    subgroup_headerb[(induction,NormalizedIndex);(carry,dot_i32)]arguments&&
    subgroup_primitive_is header(subgroup_loop_header[(zero,NormalizedIndex);(count,NormalizedIndex);(one,NormalizedIndex);(initial,dot_i32)][(result,dot_i32)])then
   match body with
   |NormalizedDo(NormalizedPrimitiveInstruction indexop)
    (NormalizedDo(NormalizedPrimitiveInstruction load)
     (NormalizedDo(NormalizedPrimitiveInstruction baseop)
      (NormalizedMacroDo(NormalizedTernaryDotMacro dot)(NormalizedEnd yielded))))=>
    match subgroup_one_result indexop,subgroup_one_result load,subgroup_one_result baseop,decode_ternary_dot dot with
    |Some index,Some word,Some base,Some(inputs,lanes)=>
     if subgroup_primitive_is indexop(dot_binary "arith.addi" NormalizedIndex wordbase induction index)&&
      subgroup_primitive_is load(dot_primitive "memref.load"[(weights,weights_ty);(index,NormalizedIndex)][(word,dot_i32)][])&&
      subgroup_primitive_is baseop(dot_binary "arith.muli" NormalizedIndex induction columns base)&&
      Nat.eqb(dot_view inputs)activation&&normalized_type_eqb(dot_view_type inputs)activation_ty&&
      Nat.eqb(dot_word inputs)word&&Nat.eqb(dot_index inputs)base&&Nat.eqb(dot_accumulator inputs)carry&&
      subgroup_has_constant root columns NormalizedIndex 16&&
      subgroup_has_constant root(dot_mask inputs)dot_i32 3&&subgroup_has_constant root(dot_bias inputs)dot_i32 2&&
      subgroup_primitive_is yielded(dot_primitive "scf.yield"[(subgroup_dot_final carry lanes,dot_i32)][][])
     then Some{|subgroup_word_induction:=induction;subgroup_word_carry:=carry;subgroup_word_result:=result;
      subgroup_word_initial:=initial;subgroup_word_region:=region;subgroup_word_prefix:=[indexop;load;baseop];subgroup_word_dot:=Some dot|}
     else None
    |_,_,_,_=>None end
   |NormalizedDo(NormalizedPrimitiveInstruction indexop)
    (NormalizedDo(NormalizedPrimitiveInstruction load)
     (NormalizedDo(NormalizedPrimitiveInstruction add)(NormalizedEnd yielded)))=>
    match subgroup_one_result indexop,subgroup_one_result load,subgroup_one_result add with
    |Some index,Some word,Some next=>
     if subgroup_primitive_is indexop(dot_binary "arith.addi" NormalizedIndex wordbase induction index)&&
      subgroup_primitive_is load(dot_primitive "memref.load"[(weights,weights_ty);(index,NormalizedIndex)][(word,dot_i32)][])&&
      subgroup_primitive_is add(dot_binary "arith.addi" dot_i32 carry word next)&&
      subgroup_primitive_is yielded(dot_primitive "scf.yield"[(next,dot_i32)][][])
     then Some{|subgroup_word_induction:=induction;subgroup_word_carry:=carry;subgroup_word_result:=result;
      subgroup_word_initial:=initial;subgroup_word_region:=region;subgroup_word_prefix:=[indexop;load];subgroup_word_dot:=None|}
     else None
    |_,_,_=>None end
   |_=>None end else None
  |_=>None end
 |_,_,_=>None end.

Definition subgroup_check_epilogue zero one column outbase sum scales scales_ty output output_ty body:=
 match body with
 |NormalizedDo(NormalizedPrimitiveInstruction load0)
  (NormalizedDo(NormalizedPrimitiveInstruction load1)
   (NormalizedDo(NormalizedPrimitiveInstruction convert)
    (NormalizedDo(NormalizedPrimitiveInstruction mul0)
     (NormalizedDo(NormalizedPrimitiveInstruction mul1)
      (NormalizedDo(NormalizedPrimitiveInstruction indexop)
       (NormalizedDo(NormalizedPrimitiveInstruction store)(NormalizedEnd yielded)))))))=>
  match subgroup_one_result load0,subgroup_one_result load1,subgroup_one_result convert,
   subgroup_one_result mul0,subgroup_one_result mul1,subgroup_one_result indexop with
  |Some scale0,Some scale1,Some converted,Some product0,Some product1,Some index=>
   let fp32:=NormalizedFloating Binary32 in
   if subgroup_primitive_is load0(dot_primitive "memref.load"[(scales,scales_ty);(zero,NormalizedIndex)][(scale0,fp32)][])&&
    subgroup_primitive_is load1(dot_primitive "memref.load"[(scales,scales_ty);(one,NormalizedIndex)][(scale1,fp32)][])&&
    subgroup_primitive_is convert(dot_primitive "arith.sitofp"[(sum,dot_i32)][(converted,fp32)][])&&
    subgroup_primitive_is mul0(dot_binary "arith.mulf" fp32 converted scale0 product0)&&
    subgroup_primitive_is mul1(dot_binary "arith.mulf" fp32 product0 scale1 product1)&&
    subgroup_primitive_is indexop(dot_binary "arith.addi" NormalizedIndex outbase column index)&&
    subgroup_primitive_is store(dot_primitive "memref.store"[(product1,fp32);(output,output_ty);(index,NormalizedIndex)][][])&&
    subgroup_endb "scf.yield" yielded
   then Some[load0;load1;convert;mul0;mul1;indexop;store]else None
  |_,_,_,_,_,_=>None end
 |_=>None end.

Record i32_subgroup_plan:={
 subgroup_root:list normalized_primitive;subgroup_row_setup:list normalized_primitive;subgroup_column_setup:list normalized_primitive;
 subgroup_epilogue:list normalized_primitive;subgroup_fold:subgroup_word_plan;
 subgroup_group:nat;subgroup_column:nat;subgroup_groups:nat;subgroup_columns:nat;subgroup_count:nat;
 subgroup_zero:nat;subgroup_one:nat;subgroup_output_count:Z;subgroup_column_count:Z;subgroup_word_count:Z;
 subgroup_outer_site:nat}.
Definition subgroup_check_inner root zero one groups group groupbase outbase columns pitch rows cols
 activation activation_ty weights weights_ty scales scales_ty output output_ty inner region:option i32_subgroup_plan:=
 match primitive_operands inner,region with
 |[(lo,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)],NormalizedRegion arguments body=>
  match normalized_block_arguments arguments,body with
  |[(column,NormalizedIndex)],NormalizedDo(NormalizedPrimitiveInstruction columnop)
   (NormalizedDo(NormalizedPrimitiveInstruction baseop)
    (NormalizedDo(NormalizedForInstruction foldop foldbody)suffix))=>
   match subgroup_binary_ids columnop,subgroup_one_result baseop with
   |Some(first,count,columnbase),Some wordbase=>
    if Nat.eqb upper columns&&subgroup_headerb[(column,NormalizedIndex)]arguments&&
     subgroup_primitive_is inner(subgroup_loop_header[(lo,NormalizedIndex);(columns,NormalizedIndex);(step,NormalizedIndex)][])&&
     subgroup_primitive_is columnop(dot_binary "arith.muli" NormalizedIndex column count columnbase)&&
     subgroup_primitive_is baseop(dot_binary "arith.addi" NormalizedIndex groupbase columnbase wordbase)then
     match subgroup_constant_value root count NormalizedIndex,
      subgroup_check_word_tail root zero one columns count activation activation_ty weights weights_ty wordbase foldop foldbody with
     |Some words,Some word=>match subgroup_constant_value root(subgroup_word_initial word)dot_i32,
      subgroup_check_epilogue zero one column outbase(subgroup_word_result word)scales scales_ty output output_ty suffix with
      |Some initial,Some epilogue=>
       if (-2147483648<=?initial)&&(initial<?4294967296)&&(0<=?words)&&(words+32<?9223372036854775808)&&
        (rows*words<?9223372036854775808)&&(16*words<?9223372036854775808)&&
        subgroup_has_constant root pitch NormalizedIndex(cols*words)&&
        subgroup_primitive_is(dot_primitive "memref.load"[(weights,weights_ty)][][])(dot_primitive "memref.load"[(weights,NormalizedMemref 32 GlobalSpace[Some(rows*words)]NormalizedIdentity)][][])&&
        match activation_ty with NormalizedMemref 8 GlobalSpace[Some extent]NormalizedIdentity=>(16*words<=?extent)|_=>false end
       then Some{|subgroup_root:=root;subgroup_row_setup:=[dot_binary "arith.muli" NormalizedIndex group pitch groupbase;dot_binary "arith.muli" NormalizedIndex group columns outbase];
        subgroup_column_setup:=[columnop;baseop];subgroup_epilogue:=epilogue;subgroup_fold:=word;
        subgroup_group:=group;subgroup_column:=column;subgroup_groups:=groups;subgroup_columns:=columns;subgroup_count:=count;
        subgroup_zero:=zero;subgroup_one:=one;subgroup_output_count:=rows;subgroup_column_count:=cols;subgroup_word_count:=words;subgroup_outer_site:=List.length root|}
       else None
      |_,_=>None end
     |_,_=>None end else None
   |_,_=>None end
  |_,_=>None end
 |_,_=>None end.

Definition subgroup_check_outer root activation activation_ty weights weights_ty scales scales_ty output output_ty groups outer region tail:=
 match primitive_operands outer,region,tail,output_ty with
 |[(lo,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)],NormalizedRegion arguments body,
  NormalizedEnd returned,NormalizedFloatingMemref Binary32 GlobalSpace[Some rows]NormalizedIdentity=>
  match normalized_block_arguments arguments,body with
  |[(group,NormalizedIndex)],NormalizedDo(NormalizedPrimitiveInstruction rowop)
   (NormalizedDo(NormalizedPrimitiveInstruction outop)
    (NormalizedDo(NormalizedForInstruction inner innerbody)(NormalizedEnd yielded)))=>
   match subgroup_binary_ids rowop,subgroup_binary_ids outop with
   |Some(_,pitch,groupbase),Some(_,columns,outbase)=>
    match subgroup_constant_value root columns NormalizedIndex,
     (* In a mapped form the loop lower/step are GPU queries; recover the
        source zero/one from the unchanged K-loop header below. *)
     innerbody with
    |Some cols,NormalizedRegion _ (NormalizedDo _ (NormalizedDo _
      (NormalizedDo(NormalizedForInstruction foldop _) _)))=>
     match primitive_operands foldop with
     |(zero,NormalizedIndex)::(_,NormalizedIndex)::(one,NormalizedIndex)::_=>
      if (0<?rows)&&(0<?cols)&&(cols<=?rows)&&Z.eqb(rows mod cols)0&&Z.eqb(rows mod 4)0&&
       (rows<?2147483648)&&(rows*4<?9223372036854775808)&&Nat.eqb upper groups&&
       subgroup_has_constant root zero NormalizedIndex 0&&subgroup_has_constant root one NormalizedIndex 1&&
       subgroup_headerb[(group,NormalizedIndex)]arguments&&
       subgroup_primitive_is outer(subgroup_loop_header[(lo,NormalizedIndex);(groups,NormalizedIndex);(step,NormalizedIndex)][])&&
       subgroup_primitive_is rowop(dot_binary "arith.muli" NormalizedIndex group pitch groupbase)&&
       subgroup_primitive_is outop(dot_binary "arith.muli" NormalizedIndex group columns outbase)&&
       subgroup_endb "scf.yield" yielded&&subgroup_endb "gpu.return" returned
      then subgroup_check_inner root zero one groups group groupbase outbase columns pitch rows cols
       activation activation_ty weights weights_ty scales scales_ty output output_ty inner innerbody else None
     |_=>None end
    |_,_=>None end
   |_,_=>None end
  |_,_=>None end
 |_,_,_,_=>None end.

Definition subgroup_gpu_query name identity:=dot_primitive name[][(identity,NormalizedIndex)][("dimension",DimensionAttribute AxisX)].
Definition subgroup_schedule_headersb(mapped:bool)root outer region plan:=
 match primitive_operands outer,region with
 |[(outerlo,_);_;(outerstep,_)],NormalizedRegion _ (NormalizedDo _ (NormalizedDo _
   (NormalizedDo(NormalizedForInstruction inner _)_)))=>
  match primitive_operands inner with
  |[(innerlo,_);_;(innerstep,_) ]=>
   if mapped then match rev root with
   |blockdim::threadid::griddim::blockid::rest=>
    subgroup_primitive_is blockid(subgroup_gpu_query "gpu.block_id" outerlo)&&
    subgroup_primitive_is griddim(subgroup_gpu_query "gpu.grid_dim" outerstep)&&
    subgroup_primitive_is threadid(subgroup_gpu_query "gpu.thread_id" innerlo)&&
    subgroup_primitive_is blockdim(subgroup_gpu_query "gpu.block_dim" innerstep)&&
    forallb subgroup_root_constantb rest
   |_=>false end
   else forallb subgroup_root_constantb root&&Nat.eqb outerlo(subgroup_zero plan)&&
    Nat.eqb outerstep(subgroup_one plan)&&Nat.eqb innerlo(subgroup_zero plan)&&Nat.eqb innerstep(subgroup_one plan)
  |_=>false end
 |_,_=>false end.
Definition subgroup_check_function mapped function:option i32_subgroup_plan:=
 match function_parameters function,function_body function with
 |[(activation,activation_ty);(weights,weights_ty);(scales,scales_ty);(output,output_ty);(groups,NormalizedIndex)],
  NormalizedRegion header body=>
  if String.eqb(function_operation function)"gpu.func"&&
   Nat.eqb(List.length(function_workgroup function))0&&Nat.eqb(List.length(function_private function))0&&
   Nat.eqb(List.length(function_returns function))0&&subgroup_headerb(function_parameters function)header&&
   match scales_ty with NormalizedFloatingMemref Binary32 GlobalSpace[Some extent]NormalizedIdentity=>(2<=?extent)|_=>false end then
   let '(root,tail):=subgroup_take_primitives body in
   match tail with
   |NormalizedDo(NormalizedForInstruction outer region)following=>
    match subgroup_check_outer root activation activation_ty weights weights_ty scales scales_ty output output_ty groups outer region following with
    |Some plan=>if subgroup_schedule_headersb mapped root outer region plan&&
      (if mapped then
       match lookup_declaration(function_attributes function)"known_block_size",lookup_declaration(function_attributes function)"known_grid_size"with
       |Some(I32DimensionsDeclaration[block;block_y;block_z]),Some(I32DimensionsDeclaration[grid;grid_y;grid_z])=>
        Z.eqb block 128&&Z.eqb grid(subgroup_output_count plan/4)&&Z.eqb block_y 1&&Z.eqb block_z 1&&Z.eqb grid_y 1&&Z.eqb grid_z 1
       |_,_=>false end else true)
     then Some plan else None
    |None=>None end
   |_=>None end
  else None
 |_,_=>None end.
Definition subgroup_check_module mapped source:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with[function]=>subgroup_check_function mapped function|_=>None end
 |_=>None end.

Lemma subgroup_primitive_is_exact:forall source expected,
 subgroup_primitive_is source expected=true ->subgroup_primitive_shape source=expected.
Proof. intros;apply dot_primitive_eqb_exact;exact H. Qed.
Lemma subgroup_header_checked:forall arguments header,
 subgroup_headerb arguments header=true ->normalized_block_count header=1%nat /\
 normalized_block_arguments header=arguments /\normalized_region_attributes header=[].
Proof.
 intros arguments header Checked;unfold subgroup_headerb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[Count Args]Attrs];apply Nat.eqb_eq in Count.
 destruct(subgroup_annotations_eq_dec _ _)as[Same|Different];[|discriminate].
 destruct(normalized_region_attributes header);[auto|discriminate].
Qed.

(** Reconstruct the scalar reference used by the existing output mapping.
    Only the four GPU queries and the two mapped loop controls are removed. *)
Definition subgroup_reference_function function plan:=match function_body function with
 |NormalizedRegion header body=>let '(_,tail):=subgroup_take_primitives body in
  match tail with
  |NormalizedDo(NormalizedForInstruction outer(NormalizedRegion rowheader row))following=>
   match row with
   |NormalizedDo _(NormalizedDo _(NormalizedDo(NormalizedForInstruction inner(NormalizedRegion columnheader _))rowend))=>
    match normalized_rewrite_loop_header outer(subgroup_zero plan)(subgroup_one plan),
     normalized_rewrite_loop_header inner(subgroup_zero plan)(subgroup_one plan)with
    |Some sourceouter,Some sourceinner=>
     let word:=subgroup_fold plan in
     let iteration:=NormalizedForInstruction(subgroup_loop_header[
       (subgroup_zero plan,NormalizedIndex);(subgroup_count plan,NormalizedIndex);(subgroup_one plan,NormalizedIndex);
       (subgroup_word_initial word,dot_i32)][(subgroup_word_result word,dot_i32)])(subgroup_word_region word)in
     let epilogue:=fold_right(fun operation next=>NormalizedDo(NormalizedPrimitiveInstruction operation)next)
       (NormalizedEnd(dot_primitive "scf.yield"[][][]))(subgroup_epilogue plan)in
     let column:=fold_right(fun operation next=>NormalizedDo(NormalizedPrimitiveInstruction operation)next)
       (NormalizedDo iteration epilogue)(subgroup_column_setup plan)in
     let rowbody:=fold_right(fun operation next=>NormalizedDo(NormalizedPrimitiveInstruction operation)next)
       (NormalizedDo(NormalizedForInstruction sourceinner(NormalizedRegion columnheader column))rowend)(subgroup_row_setup plan)in
     Some(operand_function_body function(NormalizedRegion header
      (fold_right(fun operation next=>NormalizedDo(NormalizedPrimitiveInstruction operation)next)
       (NormalizedDo(NormalizedForInstruction sourceouter(NormalizedRegion rowheader rowbody))following)
       (filter subgroup_root_constantb(subgroup_root plan)))))
    |_,_=>None end
   |_=>None end
  |_=>None end end.
Definition subgroup_reference_checked function plan:=match subgroup_reference_function function plan with
 |Some reference=>match subgroup_decode_source_function reference with
  |Some(decoded,syntax)=>if subgroup_source_controls_checkb syntax(subgroup_column_count plan)&&
   Nat.eqb(source_zero syntax)(subgroup_zero plan)&&Nat.eqb(source_one syntax)(subgroup_one plan)&&
   Nat.eqb(source_groups syntax)(subgroup_groups plan)&&Nat.eqb(source_columns syntax)(subgroup_columns plan)&&
   Nat.eqb(source_count syntax)(subgroup_count plan)&&Nat.eqb(source_group syntax)(subgroup_group plan)&&
   Nat.eqb(source_column syntax)(subgroup_column plan)&&
   Nat.eqb(source_induction syntax)(subgroup_word_induction(subgroup_fold plan))&&
   Nat.eqb(source_carry syntax)(subgroup_word_carry(subgroup_fold plan))&&
   Nat.eqb(source_sum syntax)(subgroup_word_result(subgroup_fold plan))&&
   Nat.eqb(source_initial syntax)(subgroup_word_initial(subgroup_fold plan))
   then Some(reference,decoded,syntax)else None
  |None=>None end
 |None=>None end.
Theorem subgroup_reference_has_decoded_execution:forall function plan reference decoded syntax,
 subgroup_reference_checked function plan=Some(reference,decoded,syntax) ->
 subgroup_reference_function function plan=Some reference /\
 subgroup_decode_source_function reference=Some(decoded,syntax) /\
 subgroup_source_controls_checkb syntax(subgroup_column_count plan)=true.
Proof.
 intros function plan reference decoded syntax Checked;unfold subgroup_reference_checked in Checked.
 destruct(subgroup_reference_function _ _)as[original|]eqn:Reference;[|discriminate].
 destruct(subgroup_decode_source_function original)as[[actual description]|]eqn:Decode;[|discriminate].
 destruct(_&&_)eqn:Valid;[|discriminate];injection Checked as <- <- <-.
 repeat rewrite Bool.andb_true_iff in Valid.
 repeat match type of Valid with _ /\_=>destruct Valid as[Valid _]end;auto.
Qed.
