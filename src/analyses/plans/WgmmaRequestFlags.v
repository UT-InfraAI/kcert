(** Pure outer-loop request attribute predicates for WGMMA staging/split modes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedDeclarations.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
Import ListNotations.
Open Scope string_scope.

Definition wg_tma_mode (function:normalized_function) : Z := match wf_parse_mapped function with
 | Some mapped=>match primitive_attributes (wfm_outer mapped) with
   | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
     if String.eqb key "kcert.wgmma_tma" && (1 <=? value)%Z && (value <=? 6)%Z && Nat.eqb width 32
     then value else 0%Z
   | _=>0%Z end
 | None=>0%Z end.
Definition wg_tma_requestedb function := (0 <? wg_tma_mode function)%Z && negb (Z.eqb (wg_tma_mode function) 2).
Definition wg_tma_pair_requestedb function := Z.eqb (wg_tma_mode function) 2.
Definition wg_split_requestedb (function:normalized_function) := match wf_parse_mapped function with
 | Some mapped=>match primitive_attributes (wfm_outer mapped) with
   | [(key,IntegerLiteral value (NormalizedInteger width Signless))]=>
     String.eqb key "kcert.wgmma_split" && Z.eqb value 1 && Nat.eqb width 32
   | _=>false end
 | None=>false end.
