(** * Shared equality deciders.

    [repeat decide equality] copies the decider of every nested type into each
    use, so extracted deciders grew to tens of megabytes. Here each common type
    is decided once, and the [kdec] tactic resolves nested positions through the
    [kdec] hint database before falling back to [decide equality]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding FloatingBits NormalizedTypes NormalizedFloating NormalizedPrimitive.
From Kcert.Spec.machine Require Import Memref StaticAttributions.
From Kcert.Spec.target Require Import Barrier.

Create HintDb kdec discriminated.

Definition kdec_option_eq_dec {A} (dec:forall x y:A,{x=y}+{x<>y}) :
  forall x y:option A,{x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition kdec_prod_eq_dec {A B} (deca:forall x y:A,{x=y}+{x<>y}) (decb:forall x y:B,{x=y}+{x<>y}) :
  forall x y:A*B,{x=y}+{x<>y}.
Proof. decide equality. Defined.

#[export] Hint Resolve string_dec Nat.eq_dec Z.eq_dec N.eq_dec Pos.eq_dec bool_dec : kdec.
#[export] Hint Resolve list_eq_dec kdec_option_eq_dec kdec_prod_eq_dec : kdec.

(** Decide [{x=y}+{x<>y}]: a known decider if one applies, otherwise one
    [decide equality] step and recursion on the fields. *)
Ltac kdec := first [solve [auto with kdec nocore] | decide equality; kdec].

Definition floating_format_eq_dec : forall a b:floating_format,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve floating_format_eq_dec : kdec.
Definition address_space_eq_dec : forall a b:address_space,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve address_space_eq_dec : kdec.
Definition memref_constraints_eq_dec : forall a b:memref_constraints,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve memref_constraints_eq_dec : kdec.

Definition scalar_type_eq_dec : forall a b:scalar_type,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve scalar_type_eq_dec : kdec.
Definition scalar_value_eq_dec : forall a b:scalar_value,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve scalar_value_eq_dec : kdec.
Definition scalar_opcode_eq_dec : forall a b:scalar_opcode,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve scalar_opcode_eq_dec : kdec.
Definition scalar_property_eq_dec : forall a b:scalar_property,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve scalar_property_eq_dec : kdec.
Definition scalar_operation_kdec : forall a b:scalar_operation,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve scalar_operation_kdec : kdec.
Definition runtime_type_eq_dec : forall a b:runtime_type,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve runtime_type_eq_dec : kdec.

Definition normalized_memref_layout_eq_dec : forall a b:normalized_memref_layout,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve normalized_memref_layout_eq_dec : kdec.
Definition normalized_type_eq_dec : forall a b:normalized_type,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve normalized_type_eq_dec : kdec.
Definition normalized_floating_attribute_eq_dec : forall a b:normalized_floating_attribute,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve normalized_floating_attribute_eq_dec : kdec.
Definition normalized_attribute_eq_dec : forall a b:normalized_attribute,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve normalized_attribute_eq_dec : kdec.
Definition normalized_primitive_eq_dec : forall a b:normalized_primitive,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve normalized_primitive_eq_dec : kdec.
Definition static_attribution_eq_dec : forall a b:static_attribution,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve static_attribution_eq_dec : kdec.
Definition barrier_operation_eq_dec : forall a b:barrier_operation,{a=b}+{a<>b}.
Proof. kdec. Defined.
#[export] Hint Resolve barrier_operation_eq_dec : kdec.
