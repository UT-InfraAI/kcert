(** * Kernels with warp exchanges between normalized segments (#1701)

    A warp program is a kernel body cut into segments of ordinary normalized
    items. Between two segments every thread exchanges one i32 word with lane
    [lane xor delta] of its warp. Exchanges exist only between segments, so
    none can be inside an [scf.if] or [scf.for].

    The existing decoder types the whole body: [wp_typing_module] joins the
    segments with [arith.ori word, word] in place of each exchange. That
    operation only gives the result its type. spec/machine/WarpExchange.v
    never runs it, and emit/WarpProgramPrinter.v never prints it. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  NormalizedVector NormalizedPacket NormalizedMacro.
From Kcert.Spec.ir Require PipelineProgram.
From Kcert.Spec.target Require Import PtxReduxSync.
Import ListNotations.
Open Scope string_scope.

Inductive wp_item :=
  | WpInstruction (instruction:normalized_instruction)
  | WpVector (transport:normalized_vector_transport)
  | WpPacket (packet:normalized_fp16_packet)
  | WpMacro (macro:normalized_macro).
Record wp_exchange := { wpx_result:nat; wpx_word:nat; wpx_delta:nat }.
(** [wp_shell] is a module with one GPU function, whose body is ignored. *)
Record warp_program := {
  wp_shell:normalized_module;
  wp_segments:list (list wp_item*wp_exchange);
  wp_tail:list wp_item
}.
Definition wp_exchanges program := map snd (wp_segments program).

Definition wp_item_do item rest := match item with
  | WpInstruction instruction=>NormalizedDo instruction rest
  | WpVector transport=>NormalizedVectorDo transport rest
  | WpPacket packet=>NormalizedPacketDo packet rest
  | WpMacro macro=>NormalizedMacroDo macro rest end.
Definition wp_primitive name operands results attributes regions : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attributes;
    primitive_region_count:=regions;primitive_static_site:=0%N|}.
Definition wp_i32 := NormalizedInteger 32 Signless.
Definition wp_placeholder exchange := WpInstruction (NormalizedPrimitiveInstruction
  (wp_primitive "arith.ori" [(wpx_word exchange,wp_i32);(wpx_word exchange,wp_i32)] [(wpx_result exchange,wp_i32)] [] 0)).
Definition wp_typing_body program : normalized_body :=
  fold_right wp_item_do (NormalizedEnd (wp_primitive "gpu.return" [] [] [] 0))
    (flat_map (fun '(segment,exchange)=>segment++[wp_placeholder exchange])%list (wp_segments program)++wp_tail program).
Definition wp_with_body function body : normalized_function :=
  match function_body function with NormalizedRegion header _=>
  {|function_operation:=function_operation function;function_symbol:=function_symbol function;
    function_parameters:=function_parameters function;function_returns:=function_returns function;
    function_workgroup:=function_workgroup function;function_private:=function_private function;
    function_attributes:=function_attributes function;function_region_count:=function_region_count function;
    function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
    function_results:=function_results function;function_body:=NormalizedRegion header body|} end.
Definition wp_typing_module program : option normalized_module :=
  let shell:=wp_shell program in match module_items shell with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>Some {|module_header:=module_header shell;module_symbol:=module_symbol shell;
        module_attributes:=module_attributes shell;module_items:=[GpuModuleItem
          {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
            gpu_module_attributes:=gpu_module_attributes gpu;
            gpu_module_functions:=[wp_with_body function (wp_typing_body program)]|}]|}
    | _=>None end
  | _=>None end.

(** Whole warps: a one-dimensional block of a positive multiple of 32 threads. *)
Definition wp_whole_warpsb function := match lookup_declaration (function_attributes function) "known_block_size" with
  | Some (I32DimensionsDeclaration [x;y;z])=>((0 <? x) && (x mod 32 =? 0) && (y =? 1) && (z =? 1))%Z
  | _=>false end.
Definition wp_exchangeb exchange := existsb (Nat.eqb (wpx_delta exchange)) [16;8;4;2;1]%nat.
(** The results are distinct: the machine finds an exchange by its result, and the printer names its constants from it. *)
Definition wp_checkb program := forallb wp_exchangeb (wp_exchanges program) &&
  PipelineProgram.nodup_natb (map wpx_result (wp_exchanges program)) &&
  match module_items (wp_shell program) with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>wp_whole_warpsb function | _=>false end
  | _=>false end.

(** ** Kernels with warp-wide [redux.sync] reductions between normalized segments *)
Record wp_redux := { wpr_result:nat; wpr_word:nat; wpr_op:redux_op }.
Record warp_redux_program := {
  wrp_shell:normalized_module;
  wrp_segments:list (list wp_item*wp_redux);
  wrp_tail:list wp_item
}.
Definition wrp_reduxes program := map snd (wrp_segments program).
Definition wrp_placeholder r := WpInstruction (NormalizedPrimitiveInstruction
  (wp_primitive "arith.ori" [(wpr_word r,wp_i32);(wpr_word r,wp_i32)] [(wpr_result r,wp_i32)] [] 0)).
Definition wrp_typing_body program : normalized_body :=
  fold_right wp_item_do (NormalizedEnd (wp_primitive "gpu.return" [] [] [] 0))
    (flat_map (fun '(segment,r)=>segment++[wrp_placeholder r])%list (wrp_segments program)++wrp_tail program).
Definition wrp_typing_module program : option normalized_module :=
  let shell:=wrp_shell program in match module_items shell with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>Some {|module_header:=module_header shell;module_symbol:=module_symbol shell;
        module_attributes:=module_attributes shell;module_items:=[GpuModuleItem
          {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
            gpu_module_attributes:=gpu_module_attributes gpu;
            gpu_module_functions:=[wp_with_body function (wrp_typing_body program)]|}]|}
    | _=>None end
  | _=>None end.
Definition wrp_checkb program :=
  PipelineProgram.nodup_natb (map wpr_result (wrp_reduxes program)) &&
  match module_items (wrp_shell program) with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>wp_whole_warpsb function | _=>false end
  | _=>false end.
