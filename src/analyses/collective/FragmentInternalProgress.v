(** An internal fragment step cannot finish its enclosing local member.
    Ordinary root termination remains a distinct controller boundary. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext.
Import ListNotations.

Lemma resume_parent_unfinished:forall parent rest values active,
 resume_parent parent rest values=Returned active ->active<>ThreadFinished.
Proof.
 intros parent rest values active Run;unfold resume_parent in Run.
 destruct(bind_runtime_values _ _ _)as[env|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 injection Run as <-;discriminate.
Qed.
Lemma enter_loop_unfinished:forall iw parent induction arguments types body index upper stride values rest active,
 enter_loop iw parent induction arguments types body index upper stride values rest=Returned active ->active<>ThreadFinished.
Proof.
 intros iw parent induction arguments types body index upper stride values rest active Run;unfold enter_loop in Run.
 destruct(runtime_arguments_check _ _ _);[|discriminate].
 destruct(ZArith.BinInt.Z.ltb _ _).
 - destruct(signed_index_rangeb _ _);[|discriminate].
   destruct(bind_runtime_values _ _ _)as[env|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   injection Run as <-;discriminate.
 - eapply resume_parent_unfinished;exact Run.
Qed.
Lemma begin_loop_unfinished:forall iw parent induction arguments types body lower upper stride values rest active,
 begin_loop iw parent induction arguments types body lower upper stride values rest=Returned active ->active<>ThreadFinished.
Proof.
 intros iw parent induction arguments types body lower upper stride values rest active Run;unfold begin_loop in Run.
 destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(ZArith.BinInt.Z.ltb _ _);[|discriminate].
 eapply enter_loop_unfinished;exact Run.
Qed.
Lemma begin_branch_unfinished:forall iw parent types yes no condition env rest active,
 begin_branch iw parent types yes no condition env rest=Returned active ->active<>ThreadFinished.
Proof.
 intros iw parent types yes no condition env rest active Run;unfold begin_branch in Run.
 destruct(scalar_arguments_check _ _ _);[|discriminate];destruct condition;[injection Run as <-;discriminate|discriminate].
Qed.
Theorem fragment_internal_step_unfinished:forall iw cfg context control memory next final,
 fragment_internalb control=true ->step_thread iw cfg context control memory=Returned(next,final) ->next<>ThreadFinished.
Proof.
 intros iw cfg context control memory next final Internal Step.
 destruct control as[expected types body env rest|];[|discriminate].
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context.
 2-5:unfold step_thread in Step;rewrite Context in Step;discriminate.
 destruct body as[kind ids|instruction following].
 - destruct rest as[|parent rest|frame rest];cbn[fragment_internalb]in Internal;try discriminate.
   all:unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
   all:destruct(exit_eqb _ _);[|discriminate].
   all:destruct(lookup_bindings _ _)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
   all:destruct(runtime_arguments_check _ _ _);[|discriminate].
   all:destruct(resume_continuation _ _ _)as[active|reason| |reason|reason]eqn:Resume;cbn[bind_execution]in Step;try discriminate.
   all:injection Step as <- <-.
   + eapply resume_parent_unfinished;exact Resume.
   + eapply enter_loop_unfinished;exact Resume.
 - destruct(primitive_instruction instruction)eqn:Primitive.
   + rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context)in Step.
     destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[local written]|reason| |reason|reason];
     cbn[bind_execution]in Step;try discriminate;injection Step as <- <-;discriminate.
   + destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
     unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
     * destruct(lookup_scalar _ _)as[value|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_branch _ _ _ _ _ _ _ _)as[active|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Step;try discriminate.
       injection Step as <- <-;eapply begin_branch_unfinished;exact Branch.
     * destruct(lookup_scalar _ _)as[lo|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar _ _)as[hi|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar _ _)as[stride|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_bindings _ _)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[active|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Step;try discriminate.
       injection Step as <- <-;eapply begin_loop_unfinished;exact Loop.
Qed.


Theorem fragment_control_finished_iff:forall frame control,
 fragment_control frame control=ThreadFinished <->control=ThreadFinished.
Proof.
 intros frame[expected types body env rest|];[destruct rest|];cbn[fragment_control];split;discriminate||reflexivity.
Qed.
Theorem fragment_internal_embedding:forall frame control,
 fragment_internalb control=true ->fragment_internalb(fragment_control frame control)=true.
Proof.
 intros frame[expected types body env rest|]Internal;[|discriminate].
 destruct rest;destruct body;cbn[fragment_internalb]in Internal;try discriminate;reflexivity.
Qed.
Theorem fragment_noninternal_root:forall frame control,
 control<>ThreadFinished ->fragment_internalb control=false ->
 exists env,fragment_control frame control=ThreadRunning(fragment_outer_exit frame)(fragment_outer_types frame)
 (fragment_outer_suffix frame)env(fragment_outer_continuation frame).
Proof.
 intros frame[expected types body env rest|]Unfinished Boundary;[|contradiction].
 destruct rest;destruct body;cbn[fragment_internalb]in Boundary;try discriminate;exists env;reflexivity.
Qed.

