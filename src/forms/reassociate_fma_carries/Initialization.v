(** * Statically certified numerical session for a serial FP32 FMA fold.
    The session binds the [fp32-reassociated-fma/v1] policy and the decoded
    shape of the immutable original. No observer, norm or budget is supplied
    by a caller. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import NumericalProfiles ValuePremise.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy SourceNumericalContext.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax Context.

Definition fma_session_body target (session:source_session target) :=
  decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)))).
Record compiled_fma_initialization target (session:source_session target) (bound:nat)
  (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)) := {
  fma_initialized_shape:fma_source_shape;
  fma_initialized_premises:list value_premise;
  fma_initialized_described:describe_fma_source (fma_session_body target session)=Some fma_initialized_shape;
  fma_initialized_profile:bound_numerical_policy _ _ _ _ _ policy=SourceDotPolicy DotFP32Reassociated
}.
Arguments fma_initialized_shape {target session bound policy} _.
Arguments fma_initialized_premises {target session bound policy} _.
Arguments fma_initialized_described {target session bound policy} _.
Arguments fma_initialized_profile {target session bound policy} _.
Definition initialized_fma_relations {target session bound policy} (initialized:compiled_fma_initialization target session bound policy) :=
  fma_context_relations target session (fma_initialized_shape initialized).
Definition initialized_fma_context {target session bound policy} (initialized:compiled_fma_initialization target session bound policy)
  : source_numerical_context target session policy (initialized_fma_relations initialized) :=
  fma_numerical_context target session (fma_initialized_shape initialized) (fma_initialized_premises initialized) policy (fma_initialized_profile initialized).
Definition fma_policy_profileb (policy:source_numerical_policy) :=
  match policy with SourceDotPolicy DotFP32Reassociated=>true | _=>false end.
Theorem fma_policy_profileb_sound : forall policy,fma_policy_profileb policy=true -> policy=SourceDotPolicy DotFP32Reassociated.
Proof. intros [|[| | |]| |];cbn;intros H;try discriminate;reflexivity. Qed.
Definition certify_fma_context_initialization target (session:source_session target) bound (premises:list value_premise) (name:string)
  : option {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
      (session_schema _ session) (session_admission _ session) & compiled_fma_initialization target session bound policy}.
Proof.
  destruct (bind_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session) name) as [policy|];[|exact None].
  destruct (fma_policy_profileb (bound_numerical_policy _ _ _ _ _ policy)) eqn:Profile;[|exact None].
  destruct (describe_fma_source (fma_session_body target session)) as [shape|] eqn:Described;[|exact None].
  exact (Some (existT _ policy {|fma_initialized_shape:=shape;fma_initialized_premises:=premises;
    fma_initialized_described:=Described;fma_initialized_profile:=fma_policy_profileb_sound _ Profile|})).
Defined.
