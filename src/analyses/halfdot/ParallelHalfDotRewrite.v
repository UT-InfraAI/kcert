(** Normalized proposal for one owned block per output and strided FP32 locals.
    The common stage constructor must derive admission and numerical refinement
    before this proposal can become a registered compiler transformation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingOps FloatingCompute FloatingConversions NormalizedTypes
 NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Definition pd_primitive id name operands results attributes regions :=
 {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
 primitive_attributes:=attributes;primitive_region_count:=regions;primitive_static_site:=N.of_nat id|}.
Definition pd_do operation := NormalizedPrimitiveInstruction operation.
Definition pd_region arguments body := NormalizedRegion
 {|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|} body.
Definition pd_yield id values := NormalizedEnd(pd_primitive id "scf.yield" values [] [] 0).
Definition pd_instructions items body := fold_right NormalizedDo body items.
Definition pd_query id name axis := pd_do(pd_primitive id name [] [(id,NormalizedIndex)]
 [("dimension",DimensionAttribute axis)] 0).
Definition pd_integer id ty value := pd_do(pd_primitive id "arith.constant" [] [(id,ty)]
 [("value",IntegerLiteral value ty)] 0).
Definition pd_float id format bits := pd_do(pd_primitive id "arith.constant" [] [(id,NormalizedFloating format)]
 [("value",FloatingAttribute(FloatingLiteral bits (NormalizedFloating format)))] 0).
Definition pd_compare id predicate ty first second := pd_do(pd_primitive id "arith.cmpi"
 [(first,ty);(second,ty)] [(id,NormalizedInteger 1 Signless)] [("predicate",ComparisonPredicate predicate)] 0).
Definition pd_and id width first second := pd_do(pd_primitive id "arith.andi"
 [(first,NormalizedInteger width Signless);(second,NormalizedInteger width Signless)]
 [(id,NormalizedInteger width Signless)] [] 0).
Definition pd_partial_type lanes := NormalizedFloatingMemref Binary32 WorkgroupSpace [Some lanes] NormalizedIdentity.
Definition pd_flag_type lanes := NormalizedMemref 32 WorkgroupSpace [Some lanes] NormalizedIdentity.
Fixpoint pd_split_at position body : option(list normalized_instruction*normalized_instruction*normalized_body) :=
 match position,body with
 |O,NormalizedDo operation following=>Some([],operation,following)
 |S rest,NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
   match pd_split_at rest following with Some(prefix,selected,tail)=>
     Some(pd_do operation::prefix,selected,tail) |None=>None end
 |_,_=>None end.
Definition pd_void_loop operation header :=
 match primitive_operands operation,normalized_block_arguments header with
 |[(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)],[(induction,NormalizedIndex)]=>
   if String.eqb(primitive_name operation)"scf.for" && Nat.eqb(primitive_region_count operation)1 &&
    Nat.eqb(List.length(primitive_results operation))0 && Nat.eqb(List.length(primitive_attributes operation))0 &&
    Nat.eqb(normalized_block_count header)1 && Nat.eqb(List.length(normalized_region_attributes header))0
   then Some(lower,upper,step,induction) else None
 |_,_=>None end.
Definition pd_local_suffix base carry body := match body with
 |NormalizedDo(NormalizedPrimitiveInstruction extend_left)
  (NormalizedDo(NormalizedPrimitiveInstruction extend_right)
   (NormalizedDo(NormalizedPrimitiveInstruction multiply)
    (NormalizedDo(NormalizedPrimitiveInstruction add)(NormalizedEnd final))))=>
   match primitive_results multiply,primitive_results add,primitive_operands add,primitive_operands final with
   |[(product,NormalizedFloating Binary32)],[(next,NormalizedFloating Binary32)],
    [(first,NormalizedFloating Binary32);(second,NormalizedFloating Binary32)],[(yielded,NormalizedFloating Binary32)]=>
     if String.eqb(primitive_name extend_left)"arith.extf" && String.eqb(primitive_name extend_right)"arith.extf" &&
      String.eqb(primitive_name multiply)"arith.mulf" && String.eqb(primitive_name add)"arith.addf" &&
      String.eqb(primitive_name final)"scf.yield" && Nat.eqb yielded next &&
      ((Nat.eqb first carry && Nat.eqb second product)||(Nat.eqb second carry && Nat.eqb first product))
     then Some(pd_instructions [pd_do extend_left;pd_do extend_right;pd_do multiply;
       pd_do(pd_primitive (base+9)%nat "arith.cmpf"
        [((base+7)%nat,NormalizedFloating Binary32);(product,NormalizedFloating Binary32)]
        [((base+9)%nat,NormalizedInteger 1 Signless)]
        [("predicate",FloatingAttribute(FloatingPredicate FloatOrderedLessEqual))] 0);
       pd_do(pd_primitive (base+10)%nat "arith.cmpf"
        [(product,NormalizedFloating Binary32);((base+8)%nat,NormalizedFloating Binary32)]
        [((base+10)%nat,NormalizedInteger 1 Signless)]
        [("predicate",FloatingAttribute(FloatingPredicate FloatOrderedLessEqual))] 0);
       pd_and (base+11)%nat 1 (base+9)%nat (base+10)%nat;
       pd_and (base+12)%nat 1 (base+6)%nat (base+11)%nat;pd_do add]
       (pd_yield base [(next,NormalizedFloating Binary32);((base+12)%nat,NormalizedInteger 1 Signless)]))
     else None
   |_,_,_,_=>None end
 | _=>None end.
Fixpoint pd_local_body base carry body := match pd_local_suffix base carry body with
 |Some changed=>Some changed
 |None=>match body with
   |NormalizedDo(NormalizedPrimitiveInstruction operation)following=>
     match pd_local_body base carry following with Some next=>Some(NormalizedDo(pd_do operation)next)|None=>None end
   |_=>None end end.
Definition pd_leader_body base lanes := pd_instructions [
 pd_do(pd_primitive (base+19)%nat "memref.load"
  [(base,pd_partial_type lanes);((base+16)%nat,NormalizedIndex)] [((base+19)%nat,NormalizedFloating Binary32)] [] 0);
 pd_do(pd_primitive (base+20)%nat "memref.load"
  [((base+1)%nat,pd_flag_type lanes);((base+16)%nat,NormalizedIndex)] [((base+20)%nat,NormalizedInteger 32 Signless)] [] 0);
 pd_and (base+22)%nat 32 (base+18)%nat (base+20)%nat;
 pd_do(pd_primitive (base+21)%nat "arith.addf"
  [((base+17)%nat,NormalizedFloating Binary32);((base+19)%nat,NormalizedFloating Binary32)]
  [((base+21)%nat,NormalizedFloating Binary32)] [] 0)]
 (pd_yield base [((base+21)%nat,NormalizedFloating Binary32);((base+22)%nat,NormalizedInteger 32 Signless)]).
Definition pd_output base lanes lower step batch batch_upper column column_upper body :=
 match body with
 |NormalizedDo(NormalizedForInstruction reduction (NormalizedRegion header original))
   (NormalizedDo(NormalizedPrimitiveInstruction truncate)postfix)=>
 match normalized_block_arguments header,primitive_operands reduction,primitive_results reduction,
   primitive_operands truncate,primitive_results truncate with
 |[(induction,NormalizedIndex);(carry,NormalizedFloating Binary32)],
  [(lo,NormalizedIndex);(hi,NormalizedIndex);(stride,NormalizedIndex);(seed,NormalizedFloating Binary32)],
  [(sum,NormalizedFloating Binary32)],[(input,NormalizedFloating Binary32)],[(output,NormalizedFloating Binary16)]=>
  if Nat.eqb sum input && Nat.eqb lo lower && Nat.eqb stride step &&
    String.eqb(primitive_name truncate)"arith.truncf" then
  match pd_local_body base carry original with
  |Some local=>
   let local_loop:=pd_primitive base "scf.for"
    [((base+2)%nat,NormalizedIndex);(hi,NormalizedIndex);((base+3)%nat,NormalizedIndex);
     (seed,NormalizedFloating Binary32);((base+4)%nat,NormalizedInteger 1 Signless)]
    [((base+13)%nat,NormalizedFloating Binary32);((base+14)%nat,NormalizedInteger 1 Signless)] [] 1 in
   let leader_loop:=pd_primitive base "scf.for"
    [(lower,NormalizedIndex);((base+33)%nat,NormalizedIndex);(step,NormalizedIndex);
     (seed,NormalizedFloating Binary32);((base+5)%nat,NormalizedInteger 32 Signless)]
    [((base+23)%nat,NormalizedFloating Binary32);((base+24)%nat,NormalizedInteger 32 Signless)] [] 1 in
   let fast:=pd_region [] (NormalizedDo(pd_do(pd_primitive base "arith.truncf"
     [((base+23)%nat,NormalizedFloating Binary32)] [((base+31)%nat,NormalizedFloating Binary16)] [] 0))
     (pd_yield base [((base+31)%nat,NormalizedFloating Binary16)])) in
   let fallback:=pd_region [] (NormalizedDo(NormalizedForInstruction reduction (NormalizedRegion header original))
     (NormalizedDo(pd_do(pd_primitive base "arith.truncf" [(sum,NormalizedFloating Binary32)]
      [((base+32)%nat,NormalizedFloating Binary16)] [] 0))
      (pd_yield base [((base+32)%nat,NormalizedFloating Binary16)]))) in
   let choose:=pd_primitive base "scf.if" [((base+25)%nat,NormalizedInteger 1 Signless)]
     [(output,NormalizedFloating Binary16)] [] 2 in
   let leader:=NormalizedDo(NormalizedForInstruction leader_loop
     (pd_region [((base+16)%nat,NormalizedIndex);((base+17)%nat,NormalizedFloating Binary32);
      ((base+18)%nat,NormalizedInteger 32 Signless)] (pd_leader_body base lanes)))
     (NormalizedDo(pd_compare (base+25)%nat Eq (NormalizedInteger 32 Signless) (base+24)%nat (base+5)%nat)
       (NormalizedDo(NormalizedIfInstruction choose fast fallback)postfix)) in
   Some(pd_instructions [pd_query (base+2)%nat "gpu.thread_id" AxisX;
    pd_query (base+3)%nat "gpu.block_dim" AxisX;
    pd_integer (base+4)%nat (NormalizedInteger 1 Signless) 1;
    pd_integer (base+5)%nat (NormalizedInteger 32 Signless) 1;
    pd_float (base+7)%nat Binary32 (bounded_product_negative_bits product_cap);
    pd_float (base+8)%nat Binary32 (bounded_product_positive_bits product_cap);
    pd_integer (base+33)%nat NormalizedIndex lanes]
    (NormalizedDo(NormalizedForInstruction local_loop
      (pd_region [(induction,NormalizedIndex);(carry,NormalizedFloating Binary32);
       ((base+6)%nat,NormalizedInteger 1 Signless)] local))
      (pd_instructions [pd_do(pd_primitive (base+15)%nat "arith.extui"
       [((base+14)%nat,NormalizedInteger 1 Signless)] [((base+15)%nat,NormalizedInteger 32 Signless)] [] 0);
       pd_do(pd_primitive base "memref.store" [((base+13)%nat,NormalizedFloating Binary32);
        (base,pd_partial_type lanes);((base+2)%nat,NormalizedIndex)] [] [] 0);
       pd_do(pd_primitive base "memref.store" [((base+15)%nat,NormalizedInteger 32 Signless);
        ((base+1)%nat,pd_flag_type lanes);((base+2)%nat,NormalizedIndex)] [] [] 0);
       pd_do(pd_primitive base "gpu.barrier" [] [] [] 0);
       pd_compare (base+26)%nat Eq NormalizedIndex (base+2)%nat lower;
       pd_compare (base+27)%nat ULt NormalizedIndex batch batch_upper;
       pd_compare (base+28)%nat ULt NormalizedIndex column column_upper;
       pd_and (base+29)%nat 1 (base+26)%nat (base+27)%nat;
       pd_and (base+30)%nat 1 (base+29)%nat (base+28)%nat]
      (NormalizedDo(NormalizedIfInstruction
        (pd_primitive base "scf.if" [((base+30)%nat,NormalizedInteger 1 Signless)] [] [] 2)
        (pd_region [] leader) (pd_region [] (pd_yield base [])))
        (NormalizedEnd(pd_primitive base "gpu.return" [] [] [] 0))))))
  |None=>None end else None
 |_,_,_,_,_=>None end
 |_=>None end.
Definition pd_row base lanes row_site dot_site batch batch_upper lower step row :=
 match pd_split_at row_site row with
 |Some(setup,NormalizedForInstruction columns (NormalizedRegion header output),NormalizedEnd final)=>
   match pd_void_loop columns header with
   |Some(lo,column_upper,delta,column)=>
    if Nat.eqb lo lower && Nat.eqb delta step && normalized_rewrite_empty_end "scf.yield" final then
     match pd_split_at dot_site output with
     |Some(prefix,operation,following)=>
       match pd_output base lanes lower step batch batch_upper column column_upper
          (NormalizedDo operation following) with
       |Some changed=>Some(pd_instructions setup
         (NormalizedDo(pd_query column "gpu.block_id" AxisX)(pd_instructions prefix changed)))
       |None=>None end
     |None=>None end else None
   |None=>None end
 |_=>None end.
Definition pd_root base lanes outer_site row_site dot_site body :=
 match pd_split_at outer_site body with
 |Some(prefix,NormalizedForInstruction batches (NormalizedRegion header row),NormalizedEnd final)=>
  match pd_void_loop batches header with
  |Some(lower,batch_upper,step,batch)=>
    if normalized_rewrite_empty_end "gpu.return" final then
     match pd_row base lanes row_site dot_site batch batch_upper lower step row with
     |Some changed=>Some(pd_instructions prefix(NormalizedDo(pd_query batch "gpu.block_id" AxisY)changed))
     |None=>None end else None
  |None=>None end
 |_=>None end.
Definition pd_function lanes columns rows outer_site row_site dot_site function :=
 match function_body function with NormalizedRegion header body=>
 let base:=normalized_rewrite_fresh_base function in
 match pd_root base lanes outer_site row_site dot_site body with
 |Some changed=>Some
  {|function_operation:=function_operation function;function_symbol:=function_symbol function;
   function_parameters:=function_parameters function;function_returns:=function_returns function;
   function_workgroup:=function_workgroup function++[(base,pd_partial_type lanes);((base+1)%nat,pd_flag_type lanes)];
   function_private:=function_private function;
   function_attributes:=normalized_rewrite_launch_attributes
    {|launch_grid:={|dim_x:=columns;dim_y:=rows;dim_z:=1|};launch_block:={|dim_x:=lanes;dim_y:=1;dim_z:=1|}|}
    (function_attributes function);
   function_region_count:=function_region_count function;function_extra_fields:=function_extra_fields function;
   function_operands:=function_operands function;function_results:=function_results function;
   function_body:=NormalizedRegion
    {|normalized_block_count:=normalized_block_count header;
      normalized_block_arguments:=normalized_block_arguments header++[(base,pd_partial_type lanes);((base+1)%nat,pd_flag_type lanes)];
      normalized_region_attributes:=normalized_region_attributes header|} changed|}
 |None=>None end end.
Definition pd_source lanes columns rows path source :=match path,module_items source with
 |[outer_site;row_site;dot_site],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match pd_function lanes columns rows outer_site row_site dot_site function with
 |Some changed=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
   module_attributes:=module_attributes source;module_items:=[GpuModuleItem
    {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[changed]|}]|}
 |None=>None end
 |_=>None end
 |_,_=>None end.
Theorem pd_ids_are_fresh : forall function id,
 In id(seq(normalized_rewrite_fresh_base function)34)->
 ~In id(normalized_rewrite_function_ids function).
Proof. intros;eapply normalized_rewrite_generated_ids_fresh;exact H. Qed.

End CapacityProductCap.
