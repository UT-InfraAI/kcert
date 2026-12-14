(** * Regression for the [loop.map_group_pipeline] candidate (#1639): a small keep-form stage
    (rows 4, groups D = 2, KA = KB = 4; z slice (16, 8, 8), kept T slice (8, 4, 4)) passes
    [group_pipeline_check], its normalized candidate decodes, and the decoded body equals [gp_expected]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits RuntimeBinding RuntimeTypes StructuredIR NormalizedTypes
  NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref LaunchContext.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition fm n := NormalizedFloatingMemref Binary32 GlobalSpace [Some n] NormalizedIdentity.
Definition ld id v vt idx := gn_op id "memref.load" [(v,vt);(idx,gn_ix)] [(id,gn_f32)] [].
Definition st x v vt idx := NormalizedPrimitiveInstruction (gn_prim "memref.store" [(x,gn_f32);(v,vt);(idx,gn_ix)] [] [] 0 0).
Definition yld := NormalizedEnd (gn_prim "scf.yield" [] [] [] 0 0).
Definition forl lo hi stp ind body := NormalizedForInstruction (gn_prim "scf.for" [(lo,gn_ix);(hi,gn_ix);(stp,gn_ix)] [] [] 1 0)
  (gn_region [(ind,gn_ix)] body).
(* params z=0 (128) t=1 (32) o=2 (32) p=3 (32); constants 10..15 *)
Definition bodyA := gn_sequence [gn_bin 41 "arith.muli" 40 14; gn_bin 42 "arith.addi" 21 41; ld 43 0 (fm 128) 42;
  gn_bin 44 "arith.addi" 42 11; ld 45 0 (fm 128) 44; gn_bin 46 "arith.addi" 22 40; st 43 1 (fm 32) 46] yld.
Definition bodyB := gn_sequence [gn_bin 51 "arith.muli" 50 14; gn_bin 52 "arith.addi" 21 51; ld 53 0 (fm 128) 52;
  gn_bin 54 "arith.addi" 22 50; ld 55 1 (fm 32) 54; st 53 2 (fm 32) 54; st 55 3 (fm 32) 54] yld.
Definition dbody := gn_sequence [gn_const 31 4; gn_bin 32 "arith.muli" 30 31; gn_bin 33 "arith.addi" 32 31; gn_const 34 1;
  gn_bin 35 "arith.muli" 30 31; gn_bin 36 "arith.addi" 35 31; forl 32 33 34 40 bodyA; forl 35 36 34 50 bodyB] yld.
Definition rowbody := gn_sequence [gn_bin 21 "arith.muli" 20 15; gn_bin 22 "arith.muli" 20 13; forl 23 24 25 30 dbody] yld.
Definition body := gn_sequence [gn_const 10 0; gn_const 11 1; gn_const 12 4; gn_const 13 8; gn_const 14 2; gn_const 15 16; gn_const 23 0; gn_const 24 2; gn_const 25 1;
  forl 10 12 11 20 rowbody] (NormalizedEnd (gn_prim "gpu.return" [] [] [] 0 0)).
Definition params := [(0%nat,fm 128);(1%nat,fm 32);(2%nat,fm 32);(3%nat,fm 32)].
Definition fn := {|function_operation:="gpu.func";function_symbol:="mini";function_parameters:=params;
 function_returns:=[];function_workgroup:=[];function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];
 function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
 function_body:=gn_region params body|}.
Definition dec f := decode_normalized_function Index64 f.
Definition sbody := match dec fn with Some d => decoded_body (decoded_function_region d) | None => RegionEnd ReturnExit [] end.
Definition sparams := match dec fn with Some d => decoded_function_parameters d | None => [] end.
Definition plan := group_pipeline_check Index64 sparams sbody 0 4 0.
Example mini_plan : option_map (fun p => (gpp_D p, gpp_KA p, gpp_KB p, gpp_ts p, gpp_outs p,
  map (fun e => (ge_view e, ge_cr e, ge_cd e, ge_sz e)) (gpp_entriesB p))) plan =
  Some (2, 4, 4, [1%nat], [2%nat; 3%nat], [(0%nat, 16, 8, 8); (1%nat, 8, 4, 4)]).
Proof. vm_compute; reflexivity. Qed.
Definition cand := match plan, gn_split body with
  | Some p, Some src => Some (p, gn_kernel_function p 32 (fm 128) src fn (gp_shape 8 32)) | _, _ => None end.
Example mini_candidate_roundtrip : match cand with Some (p, k) => match dec k with
  | Some d => structured_region_equalb (decoded_body (decoded_function_region d)) (gp_expected p 32 Index64)
  | None => false end | None => false end = true.
Proof. vm_compute; reflexivity. Qed.
