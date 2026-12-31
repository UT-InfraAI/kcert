(** Candidate construction for [loop.interchange].
    Swaps adjacent plain void [scf.for] loops at [parameter_sites parameters]
    with empty integer and string parameter lists. The construction is untrusted:
    the extension decodes the result and certifies it through
    [loop_interchange_local_checker] and [certify_nested_equiv_replacement_path]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.loop_reindex Require Import CoalesceRewrite InterchangeRewrite.
Import ListNotations.
Open Scope list_scope.

Definition loop_interchange_source parameters source :=
  match parameter_integers parameters, parameter_strings parameters with
  | [], [] => reindex_at_source reindex_interchange_selected parameters source
  | _, _ => None
  end.
