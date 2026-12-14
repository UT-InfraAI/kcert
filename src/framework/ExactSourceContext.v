(** Reuse owned-stage handles for an arbitrary exact source session.
    Numerical slots are unused. ExactTrackedCatalog independently requires the
    retained complete memory theorem, not a zero error budget over these slots. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Framework Require Import SourceApi SourceInputContract SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe.
Import ListNotations.
Open Scope string_scope.
Definition exact_source_policyb policy := match policy with SourceExactPolicy=>true | _=>false end.
Lemma exact_source_policyb_sound : forall policy,
 exact_source_policyb policy=true -> policy=SourceExactPolicy.
Proof. intros [];cbn;congruence. Qed.
Definition exact_source_relations : source_numerical_context_relations := {|
 context_output_fact:=fun _ _ _=>False;
 context_dot_fact:=fun _ _ _ _ _ _=>False;
 context_guard_fact:=fun _ _ _ _ _=>False |}.
Definition certify_exact_source_context target (session:source_session target)
 (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
  (session_schema _ session) (session_admission _ session)) :
 option (source_numerical_context target session policy exact_source_relations).
Proof.
 destruct (Bool.bool_dec (exact_source_policyb (bound_numerical_policy _ _ _ _ _ policy)) true) as [Exact|Different];[|exact None].
 refine (Some {|source_context_descriptor:={|context_descriptor_name:="original-exact-memory";
  context_descriptor_version:=1;context_descriptor_dot_path:=[];context_descriptor_finite_path:=[]|};
  source_context_order:=config_byte_order (source_contract_memory target);
  source_context_slots:=fun _=>[];
  source_context_of:=fun _ _=>{|recipe_context_source:=session_original _ session;recipe_context_dots:=[];recipe_context_guards:=[]|};
  source_context_premise:=fun _=>True
 |}).
 - intros input slot Caller Member;contradiction.
 - rewrite (exact_source_policyb_sound _ Exact);reflexivity.
 - intros input slot Caller Member;contradiction.
Defined.
Theorem exact_source_context_rejects_numerical_policy : forall target session policy,
 bound_numerical_policy _ _ _ _ _ policy<>SourceExactPolicy ->
 certify_exact_source_context target session policy=None.
Proof.
 intros target session policy Different;unfold certify_exact_source_context.
 destruct (Bool.bool_dec _ _) as [Exact|Rejected];[|reflexivity].
 exfalso;apply Different;apply exact_source_policyb_sound;exact Exact.
Qed.
