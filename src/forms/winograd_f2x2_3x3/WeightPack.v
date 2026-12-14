(** Producer for a forward [OC,IC,3,3] filter. The shape of its decoded
    gather is checked by [pg_stage_check] before the packed view is used. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Analyses.winograd Require Import WeightPacking.
From Kcert.Analyses.transpose Require Import PhaseGatherContract.
From Kcert.Forms.rnn_persistent Require Import RnnNormalized.
From Kcert.Forms.reassociate_fma_carries Require Import Rewrite.
From Kcert.Forms.winograd_f2x2_3x3 Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

Definition winograd_pack_function (ic oc:Z) :=
  let count := (ic*oc*9)%Z in
  let view := NormalizedFloatingMemref Binary32 GlobalSpace [Some count] NormalizedIdentity in
  let params := [(0,view);(1,view)] in
  let constants := map (fun p=>fma_constant (fst p) nix (snd p))
    [(2,0%Z);(3,1%Z);(4,count);(5,ic);(6,oc);(7,8%Z);(8,9%Z)] in
  let bin op := fma_binary op [] nix in
  let loop_body := fma_chain_body [
    bin "arith.divui" 10 9 8;   (* pair = i / 9 *)
    bin "arith.remui" 11 10 6;  (* output channel *)
    bin "arith.divui" 12 10 6;  (* input channel *)
    bin "arith.muli" 13 11 5;
    bin "arith.addi" 14 13 12;
    bin "arith.muli" 15 14 8;   (* start of original nine taps *)
    bin "arith.remui" 16 9 8;
    bin "arith.addi" 17 16 3;
    bin "arith.muli" 18 17 7;
    bin "arith.remui" 19 18 8;  (* 8 - i mod 9 *)
    bin "arith.addi" 20 15 19;
    NormalizedPrimitiveInstruction (nprim "memref.load" [(0,view);(20,nix)] [(21,nf32)] [] 0 0);
    NormalizedPrimitiveInstruction (nprim "memref.store" [(21,nf32);(1,view);(9,nix)] [] [] 0 0)]
    (fma_yield []) in
  let body := fma_chain_body (constants ++ [winograd_for 2 4 3 9 [] [] [] loop_body])
    (NormalizedEnd (nprim "gpu.return" [] [] [] 0 0)) in
  {| function_operation:="gpu.func"; function_symbol:="winograd_pack_weights"; function_parameters:=params;
     function_returns:=[]; function_workgroup:=[]; function_private:=[];
     function_attributes:=[("gpu.kernel",UnitDeclaration)]; function_region_count:=1;
     function_extra_fields:=[]; function_operands:=[]; function_results:=[]; function_body:=region_of params body |}.

Definition winograd_pack_check ic oc schema fn :=
  match decode_normalized_function Index64 fn with
  | Some d=>pg_stage_check (decoded_function_parameters d) schema
      (winograd_pack_geometry ic oc) 0 [(1,winograd_pack_phase ic oc)] (decoded_body (decoded_function_region d))
  | None=>false end.

Definition winograd_pack_module ic oc original :=
  match module_items original with
  | [GpuModuleItem gpu]=>Some {|module_header:=module_header original; module_symbol:=module_symbol original;
      module_attributes:=module_attributes original; module_items:=[GpuModuleItem {|
        gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
        gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[winograd_pack_function ic oc]|}]|}
  | _=>None end.
