From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.
Definition emitted_awq_parallel := Eval vm_compute in match awq_parallel_proposal with
 |Some candidate=>print_normalized_module_checked candidate|None=>None end.
Example actual_generated_awq_owned_candidate_emits :
 match emitted_awq_parallel with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Example void_if_with_pure_branches_emits :
 match normalized_print_instruction (NormalizedIfInstruction
 (pd_primitive 100 "scf.if" [(101%nat,NormalizedInteger 1 Signless)] [] [] 2)
 (pd_region [] (pd_yield 100 [])) (pd_region [] (pd_yield 100 []))) with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
