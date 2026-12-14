(** Structured entry resets generated local bindings to a saved fresh scope. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain.
Import ListNotations.
Definition coalesced_current_scope bound control:=match control with
 |ThreadFinished=>True|ThreadRunning _ _ _ environment _=>environment_absent_above bound environment end.
Theorem coalesced_resume_parent_scope:forall bound parent rest values active,
 identities_below bound(resume_results parent)->environment_absent_above bound(resume_environment parent)->
 resume_parent parent rest values=Returned active->coalesced_current_scope bound active.
Proof.
 intros bound parent rest values active Results Scope Resume;unfold resume_parent in Resume.
 destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)as[local|reason| |reason|reason]eqn:Bound;cbn[bind_execution]in Resume;try discriminate.
 inversion Resume;subst active;cbn[coalesced_current_scope];eapply bounded_runtime_values_absent_above;eassumption.
Qed.
Theorem coalesced_enter_loop_scope:forall bound iw parent induction arguments types body index upper stride values rest active,
 identities_below bound(induction::arguments)->identities_below bound(resume_results parent)->
 environment_absent_above bound(resume_environment parent)->
 enter_loop iw parent induction arguments types body index upper stride values rest=Returned active->coalesced_current_scope bound active.
Proof.
 intros bound iw parent induction arguments types body index upper stride values rest active Arguments Results Scope Enter.
 unfold enter_loop in Enter;destruct(runtime_arguments_check iw types values);[|discriminate].
 destruct(index<?upper)%Z.
 - destruct(signed_index_rangeb iw(index+stride));[|discriminate].
   destruct(bind_runtime_values(resume_environment parent)(induction::arguments)(ScalarBinding(make_bits iw Index index)::values))as[local|reason| |reason|reason]eqn:Bound;cbn[bind_execution]in Enter;try discriminate.
   inversion Enter;subst active;unfold coalesced_current_scope.
   exact(bounded_runtime_values_absent_above (induction::arguments) bound(resume_environment parent) (ScalarBinding(make_bits iw Index index)::values)local Arguments Scope Bound).
 - eapply coalesced_resume_parent_scope;eassumption.
Qed.
Theorem coalesced_begin_loop_scope:forall bound iw parent induction arguments types body lower upper stride values rest active,
 identities_below bound(induction::arguments)->identities_below bound(resume_results parent)->
 environment_absent_above bound(resume_environment parent)->
 begin_loop iw parent induction arguments types body lower upper stride values rest=Returned active->coalesced_current_scope bound active.
Proof.
 intros bound iw parent induction arguments types body lower upper stride values rest active Arguments Results Scope Begin.
 unfold begin_loop in Begin;destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply coalesced_enter_loop_scope;eassumption.
Qed.
Theorem coalesced_begin_branch_scope:forall bound iw parent types yes no condition environment rest active,
 environment_absent_above bound environment->
 begin_branch iw parent types yes no condition environment rest=Returned active->coalesced_current_scope bound active.
Proof.
 intros bound iw parent types yes no condition environment rest active Scope Begin.
 unfold begin_branch in Begin;destruct(scalar_arguments_check iw[Integer W1][condition]);[|discriminate].
 destruct condition;[|discriminate];inversion Begin;subst active;exact Scope.
Qed.
