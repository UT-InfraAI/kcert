(** A guarded BF16 FMA retains the checked split computation as its expansion. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import FloatingValue NormalizedTypes NormalizedPrimitive.
Import ListNotations.
Open Scope string_scope.

Record normalized_bfloat_fma := {
  bfloat_fma_extend_left : normalized_primitive;
  bfloat_fma_extend_right : normalized_primitive;
  bfloat_fma_product : normalized_primitive;
  bfloat_fma_add : normalized_primitive;
  bfloat_fma_base : nat
}.

Definition bfloat_fma_expansion macro :=
  [bfloat_fma_extend_left macro;bfloat_fma_extend_right macro;
   bfloat_fma_product macro;bfloat_fma_add macro].

Definition bfloat_fma_plainb name operation :=
  String.eqb (primitive_name operation) name && Nat.eqb (primitive_region_count operation) 0 &&
  match primitive_attributes operation with []=>true | _=>false end.

Definition bfloat_fma_extension_ids operation :=
  if bfloat_fma_plainb "arith.extf" operation then
    match primitive_operands operation,primitive_results operation with
    | [(input,NormalizedFloating BFloat16)],[(output,NormalizedFloating Binary32)]=>Some (input,output)
    | _,_=>None end
  else None.

Record bfloat_fma_operands := {
  bfloat_left : nat;
  bfloat_right : nat;
  bfloat_wide_left : nat;
  bfloat_wide_right : nat;
  bfloat_product : nat;
  bfloat_carry : nat;
  bfloat_result : nat
}.

Definition describe_bfloat_fma macro :=
  let product:=bfloat_fma_product macro in
  let add:=bfloat_fma_add macro in
  if bfloat_fma_plainb "arith.mulf" product && bfloat_fma_plainb "arith.addf" add then
    match bfloat_fma_extension_ids (bfloat_fma_extend_left macro),
          bfloat_fma_extension_ids (bfloat_fma_extend_right macro),
          primitive_operands product, primitive_results product,
          primitive_operands add, primitive_results add with
    | Some (lhs,l),Some (rhs,r),[(x,NormalizedFloating Binary32);(y,NormalizedFloating Binary32)],
      [(p,NormalizedFloating Binary32)],
      [(a,NormalizedFloating Binary32);(b,NormalizedFloating Binary32)],[(out,NormalizedFloating Binary32)]=>
        if (Nat.eqb l x && Nat.eqb r y) || (Nat.eqb r x && Nat.eqb l y) then
          let carry:=if Nat.eqb a p then Some b else if Nat.eqb b p then Some a else None in
          option_map (fun c=>{|bfloat_left:=lhs;bfloat_right:=rhs;bfloat_wide_left:=x;
            bfloat_wide_right:=y;bfloat_product:=p;bfloat_carry:=c;bfloat_result:=out|}) carry
        else None
    | _,_,_,_,_,_=>None end
  else None.

Definition bfloat_fma_shapeb macro := match describe_bfloat_fma macro with
  | Some _=>true | None=>false end.

Definition fresh_bfloat_fma base macro :=
  {|bfloat_fma_extend_left:=bfloat_fma_extend_left macro;
    bfloat_fma_extend_right:=bfloat_fma_extend_right macro;
    bfloat_fma_product:=bfloat_fma_product macro;bfloat_fma_add:=bfloat_fma_add macro;
    bfloat_fma_base:=base|}.

