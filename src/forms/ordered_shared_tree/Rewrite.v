(** Annotate a source-checked leader join without changing its decoded IR. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations NormalizedOrderedJoin.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.reduction Require Import OrderedSourcePattern.
Import ListNotations.
Definition ordered_shared_tree_source parameters source:=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters,module_items source with
 |[],[],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match ordered_function_plan function with
 |Some plan=>let annotated:=ordered_annotation_function function plan in
 if ordered_function_checkedb annotated then
 Some(plan,{|module_header:=module_header source;module_symbol:=module_symbol source;
 module_attributes:=module_attributes source;module_items:=[GpuModuleItem
 {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[annotated]|}]|})else None
 |None=>None end|_=>None end|_,_,_,_=>None end.
