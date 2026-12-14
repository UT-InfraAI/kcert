(** * Check all SSA identities read or defined by a structured continuation.
    Region arguments, dynamic view operands, and result identities contribute
    to the bound. A bound check supplies a frame premise, not admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR MixedOperands StaticTypes.
From Kcert.Analyses Require Import base.BoundedEnvironment.
Import ListNotations.

Fixpoint dynamic_index_identities operands := match operands with
  | []=>[]
  | StaticIndex _::rest=>dynamic_index_identities rest
  | DynamicIndex id::rest=>id::dynamic_index_identities rest end.
Fixpoint structured_region_identities region : list nat := match region with
  | RegionEnd _ values=>values
  | RegionDo instruction following=>structured_instruction_identities instruction++structured_region_identities following end
with structured_instruction_identities instruction : list nat := match instruction with
  | ScalarInstruction result _ operands | FloatingInstruction result _ operands
  | GpuIdentityInstruction result _ operands=>result::operands
  | LoadInstruction result view indices=>result::view::indices
  | StoreInstruction view value indices=>view::value::indices
  | DimInstruction result view dimension=>[result;view;dimension]
  | CastInstruction result view _=>[result;view]
  | SubViewInstruction result source offsets sizes steps _=>[result;source]++
      dynamic_index_identities offsets++dynamic_index_identities sizes++dynamic_index_identities steps
  | BarrierInstruction _ operands=>operands
  | IfInstruction condition results _ yes no=>condition::results++structured_region_identities yes++structured_region_identities no
  | ForInstruction lower upper step induction arguments initial results _ body=>
      [lower;upper;step;induction]++arguments++initial++results++structured_region_identities body
  | UnsupportedInstruction _=>[] end.
Definition bounded_structured_region bound region := identities_below bound (structured_region_identities region).
Definition bounded_structured_instruction bound instruction := identities_below bound (structured_instruction_identities instruction).
Definition structured_identity_bound_check bound region := forallb (fun id=>Nat.ltb id bound) (structured_region_identities region).
Theorem structured_identity_bound_check_spec : forall bound region,
  structured_identity_bound_check bound region=true <-> bounded_structured_region bound region.
Proof.
  intros;unfold structured_identity_bound_check,bounded_structured_region,identities_below.
  apply forallb_Forall_spec;intros;apply Nat.ltb_lt.
Qed.
Lemma bounded_structured_do : forall bound instruction following,
  bounded_structured_region bound (RegionDo instruction following) <->
    bounded_structured_instruction bound instruction /\ bounded_structured_region bound following.
Proof. intros;unfold bounded_structured_region,bounded_structured_instruction,identities_below;cbn [structured_region_identities];apply Forall_app. Qed.
