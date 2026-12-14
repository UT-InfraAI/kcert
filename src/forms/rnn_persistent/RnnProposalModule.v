(** Build the proposed cooperative module from the serial function's gate
    and cell primitives. Preserve operation names, types and attributes, and
    transport their SSA operands/results to the persistent kernel's names. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR FloatingOps NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.grid Require Import RnnStep.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnLinkCell RnnPass RnnPassSerial RnnNormalized RnnExtractSerial.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

Fixpoint rnn_primitives_region (r:normalized_region):list normalized_primitive:=
 match r with NormalizedRegion _ body=>rnn_primitives_body body end
with rnn_primitives_body (body:normalized_body):list normalized_primitive:=
 match body with
 | NormalizedEnd _=>[]
 | NormalizedDo instruction next=>rnn_primitives_instruction instruction++rnn_primitives_body next
 | NormalizedVectorDo _ next | NormalizedPacketDo _ next | NormalizedMacroDo _ next=>rnn_primitives_body next end
with rnn_primitives_instruction (instruction:normalized_instruction):list normalized_primitive:=
 match instruction with
 | NormalizedPrimitiveInstruction op=>[op]
 | NormalizedIfInstruction _ yes no=>rnn_primitives_region yes++rnn_primitives_region no
 | NormalizedForInstruction _ inner=>rnn_primitives_region inner
 | UnsupportedStructuredInstruction _=>[] end.

Definition rnn_rename_primitive f op :=
 let bindings:=fun xs=>map (fun p=>(f (fst p),snd p)) xs in
 {|primitive_name:=primitive_name op;primitive_operands:=bindings (primitive_operands op);
   primitive_results:=bindings (primitive_results op);primitive_attributes:=primitive_attributes op;
   primitive_region_count:=primitive_region_count op;primitive_static_site:=primitive_static_site op|}.

Definition rnn_op_map primitives (f:nat->nat) (body:list structured_instruction) :=
 flat_map (fun i=>match i with FloatingInstruction id _ _=>
   match find (fun op=>match primitive_results op with [(r,_)]=>Nat.eqb id r | _=>false end) primitives with
   | Some op=>[(rename_instruction f i,rnn_rename_primitive f op)] | None=>[] end
   | _=>[] end) body.

Definition rnn_primitive_lookup_with (names:rnn_cell->nat->nat) (function:normalized_function) (raw mapped:rnn_cell) :=
 let ops:=rnn_primitives_region (function_body function) in
 let f:=names raw in
 let gate_pairs:=combine (rc_gates raw) (rc_gates mapped) in
 let table:=rnn_op_map ops f (rc_body raw)++
   flat_map (fun pair=>rnn_op_map ops (fun id=>canon (snd pair) (f id)) (rg_body (fst pair))) gate_pairs in
 fun result op inputs=>
 match find (fun pair=>if structured_instruction_eq_dec (fst pair) (FloatingInstruction result op inputs) then true else false) table with
 | Some (_,prim)=>Some prim | None=>None end.

Definition rnn_primitive_lookup := rnn_primitive_lookup_with rnn_source_names.

Definition rnn_proposal_shape (p:rnn_serial_proposal) : launch_shape :=
 let kd:=rnn_serial_dims p in let dirs:=rn_dirs (rsp_sd p) in
 {|launch_grid:={|dim_x:=(z dirs*z (rd_hidden kd/rd_units kd))%Z;dim_y:=1;dim_z:=1|};
 launch_block:={|dim_x:=z (rd_threads kd);dim_y:=1;dim_z:=1|}|}.

Definition rnn_proposal_module_with (dims_of:rnn_serial_proposal->RnnKernel.rnn_dims) names (source:normalized_module) (selector:kernel_selector) raw (p:rnn_serial_proposal) :=
 match module_items source with
 | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
  | [function]=>if (String.eqb (gpu_module_symbol gpu) (selector_module selector) &&
        String.eqb (function_symbol function) (selector_function selector))%bool then
    let kd:=dims_of p in let dirs:=rn_dirs (rsp_sd p) in
    let attrs:=normalized_rewrite_launch_attributes (rnn_proposal_shape p) (function_attributes function) in
    match rnn_normalized_function_with kd dirs (rnn_primitive_lookup_with names function raw (rsp_cell p)) (function_symbol function) attrs with
    | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
     module_items:=[GpuModuleItem {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
    | None=>None end else None
  | _=>None end
 | _=>None end.

Definition rnn_proposal_module := rnn_proposal_module_with rnn_serial_dims rnn_source_names.
