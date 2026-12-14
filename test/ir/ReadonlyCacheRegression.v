(** Refusal checks exercise the cache annotations independently of intake. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedMacro
 NormalizedReadonlyCache NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.cache Require Import ReadonlyCacheChecks.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition cache_test_load pointer extent := {|
 primitive_name:="memref.load";
 primitive_operands:=[(pointer,readonly_cache_type extent);(2%nat,NormalizedIndex)];
 primitive_results:=[(3%nat,NormalizedInteger 32 Signless)];primitive_attributes:=[];
 primitive_region_count:=0;primitive_static_site:=0|}.
Definition cache_test_annotation pointer extent := {|
 readonly_cache_load:=cache_test_load 0 9;readonly_cache_pointer:=pointer;
 readonly_cache_argument:=0;readonly_cache_extent:=extent;readonly_cache_fresh_base:=10|}.
Definition cache_test_requirement alignment bytes := {|
 buffer_argument:=0;buffer_alignment:=alignment;buffer_readable:=true;buffer_writable:=false;
 buffer_initialized:=[{|initialized_start:=ContractViewOffset 0;initialized_length:=ContractConstant bytes|}]|}.
Example cache_exact_load_shape : readonly_cache_shapeb(cache_test_annotation 0 9)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_stale_pointer_refused : readonly_cache_shapeb(cache_test_annotation 1 9)=false.
Proof. vm_compute;reflexivity. Qed.
Example cache_stale_extent_refused : readonly_cache_shapeb(cache_test_annotation 0 8)=false.
Proof. vm_compute;reflexivity. Qed.
Example cache_whole_input_region : cache_buffer_coversb 0 9(cache_test_requirement 4 36)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_short_initialized_region_refused : cache_buffer_coversb 0 9(cache_test_requirement 4 35)=false.
Proof. vm_compute;reflexivity. Qed.
Example cache_insufficient_alignment_refused : cache_buffer_coversb 0 9(cache_test_requirement 2 36)=false.
Proof. vm_compute;reflexivity. Qed.
Example cache_wrong_argument_refused : cache_buffer_coversb 1 9(cache_test_requirement 4 36)=false.
Proof. vm_compute;reflexivity. Qed.
