(** * Pass proposals for source-stage catalogs.
    A proposal names a registered pass and the generation it applies to. *)
From Kcert.Spec.problem Require Import PassInterface.

Record source_pass_proposal := {source_proposal_generation:nat;source_proposal_request:pass_request}.
