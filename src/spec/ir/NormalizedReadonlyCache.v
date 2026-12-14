(** An exact I32 or FP32 source load, annotated for a dense readonly input cache.
    Its scalar expansion remains the original load, including the SSA result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import Memref.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Record normalized_readonly_cache := {
 readonly_cache_load:normalized_primitive;
 readonly_cache_pointer:nat;
 readonly_cache_argument:nat;
 readonly_cache_extent:Z;
 readonly_cache_fresh_base:nat
}.
Definition readonly_cache_type extent :=
 NormalizedMemref 32 GlobalSpace [Some extent] NormalizedIdentity.
Definition readonly_cache_floatingb cache := match primitive_results(readonly_cache_load cache)with
 |[(_,NormalizedFloating Binary32)]=>true|_=>false end.
Definition readonly_cache_load_ids cache :=
 let extent:=readonly_cache_extent cache in
 let pointer:=readonly_cache_pointer cache in
 let operation:=readonly_cache_load cache in
 if (0<?extent) && (4*extent<?2^63) &&
 String.eqb(primitive_name operation)"memref.load" &&
 Nat.eqb(primitive_region_count operation)0 then
 match primitive_operands operation,primitive_results operation,primitive_attributes operation with
 |[(actual,NormalizedMemref 32 GlobalSpace [Some size] NormalizedIdentity);(index,NormalizedIndex)],
  [(result,NormalizedInteger 32 Signless)],[]
 |[(actual,NormalizedFloatingMemref Binary32 GlobalSpace [Some size] NormalizedIdentity);(index,NormalizedIndex)],
  [(result,NormalizedFloating Binary32)],[]=>
 if Nat.eqb actual pointer && Z.eqb size extent then Some(index,result)else None
 |_,_,_=>None end else None.
Definition readonly_cache_shapeb cache :=
 match readonly_cache_load_ids cache with Some _=>true|None=>false end.
Definition readonly_cache_expansion cache := [readonly_cache_load cache].
Definition fresh_readonly_cache base cache := {|
 readonly_cache_load:=readonly_cache_load cache;
 readonly_cache_pointer:=readonly_cache_pointer cache;
 readonly_cache_argument:=readonly_cache_argument cache;
 readonly_cache_extent:=readonly_cache_extent cache;
 readonly_cache_fresh_base:=base|}.
Theorem fresh_readonly_cache_keeps_expansion : forall base cache,
 readonly_cache_expansion(fresh_readonly_cache base cache)=readonly_cache_expansion cache.
Proof. reflexivity. Qed.
Theorem fresh_readonly_cache_keeps_shape : forall base cache,
 readonly_cache_shapeb(fresh_readonly_cache base cache)=readonly_cache_shapeb cache.
Proof. reflexivity. Qed.
