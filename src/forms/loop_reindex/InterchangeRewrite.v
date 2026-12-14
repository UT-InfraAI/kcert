(** Candidate construction for [loop.reindex] mode [interchange] (issue #1640).
    A carry-free perfect nest [for i { for j { body } }] becomes
    [for j { for i { body } }]: the two loop operations and block headers swap,
    the body and both terminators stay. The construction is untrusted: the
    extension decodes the result and checks it against
    [interchange_runtime_instruction]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.loop_reindex Require Import CoalesceRewrite.
Import ListNotations.
Open Scope list_scope.

Definition reindex_interchange_selected(_:nat)operation region following:option normalized_body:=
 match region with
 |NormalizedRegion header(NormalizedDo(NormalizedForInstruction inner_operation(NormalizedRegion inner_header inner_body))(NormalizedEnd terminator))=>
  if reindex_plain_loop operation header&&reindex_plain_loop inner_operation inner_header then
   Some(NormalizedDo(NormalizedForInstruction inner_operation
    (NormalizedRegion inner_header(NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header inner_body))(NormalizedEnd terminator))))
    following)
  else None
 |_=>None end.
Definition reindex_interchange_source parameters source:=
 match parameter_integers parameters,parameter_strings parameters with
 |[1%Z],[]=>reindex_at_source reindex_interchange_selected parameters source
 |_,_=>None end.
