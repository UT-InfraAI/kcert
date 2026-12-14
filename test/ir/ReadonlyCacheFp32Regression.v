(** FP32 cache annotations retain their actual storage and result type. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive NormalizedReadonlyCache.
From Kcert.Spec.machine Require Import Memref.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition fp32_cache_load format extent:=
 {|primitive_name:="memref.load";
 primitive_operands:=[(0%nat,NormalizedFloatingMemref format GlobalSpace[Some extent]NormalizedIdentity);(2%nat,NormalizedIndex)];
 primitive_results:=[(3%nat,NormalizedFloating format)];primitive_attributes:=[];
 primitive_region_count:=0;primitive_static_site:=0|}.
Definition fp32_cache format extent:=
 {|readonly_cache_load:=fp32_cache_load format extent;readonly_cache_pointer:=0;
 readonly_cache_argument:=0;readonly_cache_extent:=extent;readonly_cache_fresh_base:=10|}.
Example fp32_cache_has_exact_source_ids:readonly_cache_load_ids(fp32_cache Binary32 9)=Some(2%nat,3%nat).
Proof. vm_compute;reflexivity. Qed.
Example fp32_cache_has_float_storage:readonly_cache_floatingb(fp32_cache Binary32 9)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp16_cache_refuses:readonly_cache_shapeb(fp32_cache Binary16 9)=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_extent_refuses:readonly_cache_shapeb(fp32_cache Binary32 0)=false.
Proof. vm_compute;reflexivity. Qed.
Definition mismatched_fp32_cache:=
 {|readonly_cache_load:={|primitive_name:="memref.load";
 primitive_operands:=[(0%nat,NormalizedMemref 32 GlobalSpace[Some 9]NormalizedIdentity);(2%nat,NormalizedIndex)];
 primitive_results:=[(3%nat,NormalizedFloating Binary32)];primitive_attributes:=[];
 primitive_region_count:=0;primitive_static_site:=0|};readonly_cache_pointer:=0;
 readonly_cache_argument:=0;readonly_cache_extent:=9;readonly_cache_fresh_base:=10|}.
Example integer_view_float_result_refuses:readonly_cache_shapeb mismatched_fp32_cache=false.
Proof. vm_compute;reflexivity. Qed.
