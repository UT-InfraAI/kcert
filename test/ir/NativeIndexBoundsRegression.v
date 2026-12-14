(** Native facts remain weaker than the original caller requirements. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Emit Require Import ContractBoundsPrinter.
Import ListNotations.
Open Scope Z_scope.
Definition bounds_schema lower upper : input_contract_schema :=
  {|contract_scalars:=[{|scalar_argument:=0;scalar_lower:=lower;scalar_upper:=upper|}];
    contract_buffers:=[];contract_separations:=[]|}.
Example native_bound_is_exclusive :
  native_index_upper Index64 [ScalarType Index] (bounds_schema 0 2) 0=Some 3.
Proof. vm_compute;reflexivity. Qed.
Example zero_active_contract_has_true_native_bound :
  native_index_upper Index64 [ScalarType Index] (bounds_schema 0 0) 0=Some 1.
Proof. vm_compute;reflexivity. Qed.
Example negative_domain_omits_native_fact :
  native_index_upper Index64 [ScalarType Index] (bounds_schema (-1) 2) 0=None.
Proof. vm_compute;reflexivity. Qed.
Example native_full_signed_range_omits_fact :
  native_index_upper Index64 [ScalarType Index] (bounds_schema 0 (2^63-1)) 0=None.
Proof. vm_compute;reflexivity. Qed.
Example native_index32_bound_respects_width :
  native_index_upper Index32 [ScalarType Index] (bounds_schema 0 (2^31-1)) 0=None.
Proof. vm_compute;reflexivity. Qed.
Example native_malformed_limits_omit_fact :
  native_index_upper Index64 [ScalarType Index] (bounds_schema 3 2) 0=None.
Proof. vm_compute;reflexivity. Qed.
Example native_integer_type_is_not_index :
  native_index_upper Index64 [ScalarType (Integer W64)] (bounds_schema 0 2) 0=None.
Proof. vm_compute;reflexivity. Qed.
Example native_plan_uses_actual_ssa_identity :
  checked_native_bound_plan Index64 [(9%nat,NormalizedIndex)] [Some 3]=Some [(0%nat,9%nat,3)].
Proof. vm_compute;reflexivity. Qed.
Example native_plan_rejects_type_mismatch :
  checked_native_bound_plan Index64 [(9%nat,NormalizedInteger 64 Signless)] [Some 3]=None.
Proof. vm_compute;reflexivity. Qed.
Example native_plan_rejects_wrong_arity :
  checked_native_bound_plan Index64 [(9%nat,NormalizedIndex)] []=None.
Proof. vm_compute;reflexivity. Qed.
