(** Source-derived finite lookup proposals. Literal propagation is only a
    proposal heuristic: native emission checks the actual key and value bits. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro NormalizedConstantLookup NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.rewrite Require Import NormalizedBodyEdit NormalizedSourceRewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.
Definition lookup_facts := list (nat*option Z).
Fixpoint lookup_fact (facts:lookup_facts) id : option Z := match facts with
 |[]=>None|(name,value)::rest=>if Nat.eqb name id then value else lookup_fact rest id end.
Definition clear_lookup_results (facts:lookup_facts) (results:list(nat*normalized_type)) : lookup_facts := map (fun binding=>(fst binding,None)) results++facts.
Definition lookup_literal operation : option Z :=
 if String.eqb (primitive_name operation) "arith.constant" then
 match primitive_operands operation,primitive_results operation,primitive_attributes operation with
 |[],[(_,ty)],[(key,IntegerLiteral value actual)]=>if String.eqb key "value" then Some
   (match ty with NormalizedInteger 32 Signless=>normalize_bits Index64 (Integer W32) value|_=>value end) else None
 |[],[(_,NormalizedFloating Binary32)],[(key,FloatingAttribute (FloatingLiteral value (NormalizedFloating Binary32)))]=>
   if String.eqb key "value" then Some value else None
 |_,_,_=>None end else None.
Definition lookup_operation_facts facts operation : lookup_facts :=
 match primitive_results operation with
 |[(id,_)] =>(id,lookup_literal operation)::facts
 |results=>clear_lookup_results facts results end.
Fixpoint lookup_gather fuel body : option (list normalized_primitive*normalized_body) := match fuel,body with
 |O,_=>Some([],body)
 |S remaining,NormalizedDo (NormalizedPrimitiveInstruction operation) rest=>
   match lookup_gather remaining rest with Some(taken,following)=>Some(operation::taken,following)|None=>None end
 |_,_=>None end.
Fixpoint lookup_fact_values facts ids : option(list Z) := match ids with
 |[]=>Some[]|id::rest=>match lookup_fact facts id,lookup_fact_values facts rest with
  |Some value,Some tail=>Some(value::tail)|_,_=>None end end.
Definition propose_constant_lookup facts body := match lookup_gather 30 body with
 |Some(operations,_)=>match decode_lookup_pairs 15 operations with
 |Some pairs=>match lookup_fact_values facts (constant_lookup_keys pairs),lookup_fact_values facts (constant_lookup_values pairs) with
 |Some keys,Some words=>if lookup_words_eqb keys (map Z.of_nat (seq 0 15)) then
   let run:={|constant_lookup_body:=operations;constant_lookup_words:=words;constant_lookup_fresh_base:=0|}in
   if constant_lookup_shapeb run then Some words else None else None
 |_,_=>None end|None=>None end|None=>None end.
Definition lookup_join_value condition (yes no:option Z) : option Z := match condition with
 |Some value=>if Z.eqb value 0 then no else yes
 |None=>match yes,no with Some a,Some b=>if Z.eqb a b then Some a else None|_,_=>None end end.
Definition lookup_yields (facts:lookup_facts) (operation:normalized_primitive) := map (fun binding=>lookup_fact facts (fst binding)) (primitive_operands operation).
Definition lookup_join_results facts operation yes no : lookup_facts :=
 let condition:=match primitive_operands operation with [(id,_)]=>lookup_fact facts id|_=>None end in
 combine (map fst (primitive_results operation))
 (map (fun values=>lookup_join_value condition (fst values) (snd values)) (combine yes no))++
 clear_lookup_results facts (primitive_results operation).
Definition lookup_proposals := list (list nat*list Z).
Fixpoint lookup_region_scan facts prefix (region:normalized_region) {struct region} : lookup_proposals*list(option Z) :=
 match region with NormalizedRegion header body=>lookup_body_scan
 (clear_lookup_results facts (normalized_block_arguments header)) prefix 0 0 body end
with lookup_body_scan facts prefix (position skip:nat) (body:normalized_body) {struct body} : lookup_proposals*list(option Z) :=
 match body with
 |NormalizedEnd operation=>([],lookup_yields facts operation)
 |NormalizedDo instruction rest=>
   let proposal:=match skip with O=>propose_constant_lookup facts body|S _=>None end in
   let '(nested,next_facts):=lookup_instruction_scan facts (prefix++[position]) instruction in
   let next_skip:=match proposal with Some _=>29%nat|None=>Nat.pred skip end in
   let '(following,yields):=lookup_body_scan next_facts prefix (S position) next_skip rest in
   ((match proposal with Some words=>[(prefix++[position],words)]|None=>[] end)++nested++following,yields)
 |NormalizedMacroDo macro rest=>lookup_body_scan facts prefix (position+List.length(normalized_macro_expansion macro)) 0 rest
 |NormalizedVectorDo vector rest=>lookup_body_scan facts prefix (position+List.length(normalized_vector_expansion vector)) 0 rest
 |NormalizedPacketDo packet rest=>lookup_body_scan facts prefix (position+List.length(fp16_packet_expansion packet)) 0 rest end
with lookup_instruction_scan facts prefix (instruction:normalized_instruction) {struct instruction} : lookup_proposals*lookup_facts :=
 match instruction with
 |NormalizedPrimitiveInstruction operation=>([],lookup_operation_facts facts operation)
 |NormalizedForInstruction operation region=>
   let '(nested,_):=lookup_region_scan facts prefix region in
   (nested,clear_lookup_results facts (primitive_results operation))
 |NormalizedIfInstruction operation yes no=>
   let '(yes_proposals,yes_values):=lookup_region_scan facts (prefix++[0]) yes in
   let '(no_proposals,no_values):=lookup_region_scan facts (prefix++[1]) no in
   (yes_proposals++no_proposals,lookup_join_results facts operation yes_values no_values)
 |_=>([],facts) end.
Definition constant_lookup_edit base words body := match lookup_gather 30 body with
 |Some(operations,rest)=>let run:={|constant_lookup_body:=operations;constant_lookup_words:=words;constant_lookup_fresh_base:=base|}in
 if constant_lookup_shapeb run then Some(NormalizedMacroDo(NormalizedConstantLookupMacro run)rest)else None
 |None=>None end.
Fixpoint apply_lookup_proposals base proposals source := match proposals with
 |[]=>Some source
 |(path,words)::rest=>match normalized_edit_source(fun _=>constant_lookup_edit base words)path source with
 |Some next=>apply_lookup_proposals(S base)rest next|None=>None end end.
Definition constant_lookup_source parameters source := match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters,module_items source with
 |[],[],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match fst(lookup_region_scan [] [] (function_body function)) with
 |[]=>None|proposals=>apply_lookup_proposals(normalized_rewrite_fresh_base function)proposals source end
 |_=>None end|_,_,_,_=>None end.
