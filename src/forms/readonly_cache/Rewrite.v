(** Annotate exact loads of one statically sized I32/FP32 input argument. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingValue NormalizedTypes NormalizedPrimitive NormalizedMacro NormalizedReadonlyCache
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.cache Require Import ReadonlyCacheChecks.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody NormalizedSourceRewrite.
Import ListNotations.
Fixpoint cache_region_fresh_base(region:normalized_region){struct region}:nat:=
 match region with NormalizedRegion _ body=>cache_body_fresh_base body end
with cache_body_fresh_base(body:normalized_body){struct body}:nat:=match body with
 |NormalizedEnd _=>0
 |NormalizedDo instruction rest=>Nat.max(cache_instruction_fresh_base instruction)(cache_body_fresh_base rest)
 |NormalizedMacroDo macro rest=>Nat.max(S(normalized_macro_fresh_base macro))(cache_body_fresh_base rest)
 |NormalizedVectorDo _ rest|NormalizedPacketDo _ rest=>cache_body_fresh_base rest end
with cache_instruction_fresh_base(instruction:normalized_instruction){struct instruction}:nat:=match instruction with
 |NormalizedForInstruction _ region=>cache_region_fresh_base region
 |NormalizedIfInstruction _ yes no=>Nat.max(cache_region_fresh_base yes)(cache_region_fresh_base no)|_=>0 end.

Fixpoint cache_annotate_region argument pointer extent base(region:normalized_region){struct region}:normalized_region*nat:=
 match region with NormalizedRegion header body=>let '(next,base):=cache_annotate_body argument pointer extent base body in
 (NormalizedRegion header next,base)end
with cache_annotate_body argument pointer extent base(body:normalized_body){struct body}:normalized_body*nat:=match body with
 |NormalizedEnd operation=>(NormalizedEnd operation,base)
 |NormalizedDo(NormalizedPrimitiveInstruction operation)rest=>
 let cache:={|readonly_cache_load:=operation;readonly_cache_pointer:=pointer;readonly_cache_argument:=argument;
 readonly_cache_extent:=extent;readonly_cache_fresh_base:=base|}in
 if readonly_cache_shapeb cache then
 let '(rest,next):=cache_annotate_body argument pointer extent(S base)rest in
 (NormalizedMacroDo(NormalizedReadonlyCacheMacro cache)rest,next)
 else let '(rest,next):=cache_annotate_body argument pointer extent base rest in
 (NormalizedDo(NormalizedPrimitiveInstruction operation)rest,next)
 |NormalizedDo instruction rest=>let '(instruction,middle):=cache_annotate_instruction argument pointer extent base instruction in
 let '(rest,next):=cache_annotate_body argument pointer extent middle rest in(NormalizedDo instruction rest,next)
 |NormalizedMacroDo macro rest=>let '(rest,next):=cache_annotate_body argument pointer extent base rest in(NormalizedMacroDo macro rest,next)
 |NormalizedVectorDo vector rest=>let '(rest,next):=cache_annotate_body argument pointer extent base rest in(NormalizedVectorDo vector rest,next)
 |NormalizedPacketDo packet rest=>let '(rest,next):=cache_annotate_body argument pointer extent base rest in(NormalizedPacketDo packet rest,next)end
with cache_annotate_instruction argument pointer extent base(instruction:normalized_instruction){struct instruction}:normalized_instruction*nat:=match instruction with
 |NormalizedForInstruction operation region=>let '(region,next):=cache_annotate_region argument pointer extent base region in
 (NormalizedForInstruction operation region,next)
 |NormalizedIfInstruction operation yes no=>let '(yes,middle):=cache_annotate_region argument pointer extent base yes in
 let '(no,next):=cache_annotate_region argument pointer extent middle no in(NormalizedIfInstruction operation yes no,next)
 |_ =>(instruction,base)end.

Definition readonly_cache_source schema parameters source:=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters,module_items source with
 |[],[position],[],[GpuModuleItem gpu]=>if (0<=?position)%Z then
 match gpu_module_functions gpu with
 |[function]=>match nth_error(function_parameters function)(Z.to_nat position)with
 |Some(pointer,NormalizedMemref 32 GlobalSpace [Some extent] NormalizedIdentity)
 |Some(pointer,NormalizedFloatingMemref Binary32 GlobalSpace [Some extent] NormalizedIdentity)=>
 if existsb(fun cache=>Nat.eqb(readonly_cache_argument cache)(Z.to_nat position))
 (cache_region_annotations(function_body function))then None else
 let base:=Nat.max(normalized_rewrite_fresh_base function)(cache_region_fresh_base(function_body function))in
 let '(region,next):=cache_annotate_region(Z.to_nat position)pointer extent base(function_body function)in
 let annotated:=operand_function_body function region in
 if Nat.ltb base next && cache_function_contract_checkedb schema annotated then
 Some {|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[annotated]|}]|}else None
 |_=>None end|_=>None end else None
 |_,_,_,_=>None end.
