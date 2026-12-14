(** * Execution outcomes
    Poison is a typed scalar value. Unsupported input, exhaustion, undefined
    behavior, and blocking have different control outcomes. *)

From Stdlib Require Import Strings.String.

Inductive execution_outcome (A : Type) :=
  | Returned (value : A)
  | Unsupported (reason : string)
  | Exhausted
  | Undefined (reason : string)
  | Blocked (reason : string).

Arguments Returned {A} value.
Arguments Unsupported {A} reason.
Arguments Exhausted {A}.
Arguments Undefined {A} reason.
Arguments Blocked {A} reason.

Definition bind_execution {A B} (o : execution_outcome A)
    (f : A -> execution_outcome B) : execution_outcome B :=
  match o with
  | Returned v => f v
  | Unsupported r => Unsupported r
  | Exhausted => Exhausted
  | Undefined r => Undefined r
  | Blocked r => Blocked r
  end.

Lemma bind_execution_associative : forall A B C (o : execution_outcome A)
    (f : A -> execution_outcome B) (g : B -> execution_outcome C),
  bind_execution (bind_execution o f) g =
    bind_execution o (fun v => bind_execution (f v) g).
Proof. intros A B C o f g. destruct o; reflexivity. Qed.
