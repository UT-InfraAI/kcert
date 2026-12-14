(** Exact one-step transport through resumable loops and conditional branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured Structured StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep ByteMemory LaunchContext.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax.
Import ListNotations.
Definition pure_outcome {A B}(f:A->B)(outcome:execution_outcome A):execution_outcome B:=
 bind_execution outcome(fun value=>Returned(f value)).
Lemma pure_outcome_bind:forall A B C(f:B->C)(outcome:execution_outcome A)(next:A->execution_outcome B),
 pure_outcome f(bind_execution outcome next)=bind_execution outcome(fun value=>pure_outcome f(next value)).
Proof. intros;destruct outcome;reflexivity. Qed.
Definition pure_head_law(rule:pure_rewrite_map)iw cfg context control memory:Prop:=match control with
 |ThreadRunning _ _ (RegionDo instruction following)env _=>primitive_instruction instruction=true->
  eval_instruction_in_context iw cfg context 0 no_nested_runner(pure_instruction rule following instruction)env memory=
  eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory
 |_=>True end.
Lemma closed_pure_head_law:forall(rule:pure_rewrite)iw cfg context control memory,
 pure_head_law rule iw cfg context control memory.
Proof. intros rule iw cfg context [expected types [kind values|instruction next]env continuation|]memory;
 cbn[pure_head_law];try exact I;intros Primitive;apply pure_primitive_execution;exact Primitive. Qed.
Section Transport.
Variable rule:pure_rewrite_map.
Lemma pure_resume_parent:forall parent continuation values,
 resume_parent(pure_resume rule parent)(pure_continuation rule continuation)values=
 pure_outcome(pure_control rule)(resume_parent parent continuation values).
Proof. intros;unfold resume_parent,pure_outcome;cbn[pure_resume];
 destruct(bind_runtime_values _ _ _);reflexivity. Qed.
Lemma pure_enter_loop:forall iw parent induction arguments types body index upper stride values continuation,
 enter_loop iw(pure_resume rule parent)induction arguments types(pure_region rule body)index upper stride values(pure_continuation rule continuation)=
 pure_outcome(pure_control rule)(enter_loop iw parent induction arguments types body index upper stride values continuation).
Proof.
 intros;unfold enter_loop;cbn[pure_resume].
 destruct(runtime_arguments_check _ _ _);[|reflexivity];destruct(index<?upper)%Z.
 - destruct(signed_index_rangeb _ _);[|reflexivity];destruct(bind_runtime_values _ _ _);reflexivity.
 - apply pure_resume_parent.
Qed.
Lemma pure_resume_continuation:forall iw continuation values,
 resume_continuation iw(pure_continuation rule continuation)values=
 pure_outcome(pure_control rule)(resume_continuation iw continuation values).
Proof. intros iw [] values;cbn[pure_continuation resume_continuation];
 [destruct values;reflexivity|apply pure_resume_parent|apply pure_enter_loop]. Qed.
Lemma pure_begin_loop:forall iw parent induction arguments types body lower upper stride values continuation,
 begin_loop iw(pure_resume rule parent)induction arguments types(pure_region rule body)lower upper stride values(pure_continuation rule continuation)=
 pure_outcome(pure_control rule)(begin_loop iw parent induction arguments types body lower upper stride values continuation).
Proof.
 intros;unfold begin_loop;cbn[pure_resume].
 destruct(_&&_);[|reflexivity];destruct(_&&_);[|reflexivity];destruct lower,upper,stride;try reflexivity.
 destruct(0<?signed_bits iw Index bits1)%Z;[apply pure_enter_loop|reflexivity].
Qed.
Lemma pure_begin_branch:forall iw parent types yes no condition env continuation,
 begin_branch iw(pure_resume rule parent)types(pure_region rule yes)(pure_region rule no)condition env(pure_continuation rule continuation)=
 pure_outcome(pure_control rule)(begin_branch iw parent types yes no condition env continuation).
Proof. intros;unfold begin_branch;destruct(scalar_arguments_check _ _ _);[|reflexivity];
 destruct condition;[destruct(bits=?0)%Z;reflexivity|reflexivity]. Qed.
Theorem contextual_step_thread:forall iw cfg context control memory,
 pure_head_law rule iw cfg context control memory->
 step_thread iw cfg context(pure_control rule control)memory=
 pure_outcome(fun '(next,memory)=>(pure_control rule next,memory))(step_thread iw cfg context control memory).
Proof.
 intros iw cfg context [expected types [kind values|instruction next] env continuation|] memory Law.
 - unfold step_thread;cbn[pure_control pure_region];destruct(check_execution_context _ _);try reflexivity.
   cbn[bind_execution];destruct(exit_eqb _ _);[|reflexivity];destruct(lookup_bindings _ _);try reflexivity.
   cbn[bind_execution];destruct(runtime_arguments_check _ _ _);[|reflexivity];rewrite pure_resume_continuation.
   destruct(resume_continuation _ _ _);reflexivity.
 - destruct(primitive_instruction instruction)eqn:Primitive.
   + destruct(check_execution_context iw context)as[[]|r| |r|r]eqn:Context.
     2-5:unfold step_thread;rewrite Context;reflexivity.
     cbn[pure_control pure_region].
     rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner
      (eq_trans(pure_primitive rule next instruction)Primitive)Context).
     rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context).
     rewrite(Law Primitive).
     destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[local after]|r| |r|r];reflexivity.
   + destruct instruction;try discriminate.
     * unfold step_thread;cbn[pure_control pure_region pure_instruction];destruct(check_execution_context _ _);try reflexivity;
       cbn[bind_execution];destruct(lookup_scalar _ _);try reflexivity;cbn[bind_execution].
       pose proof(pure_begin_branch iw {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|} types0 yes no value0 env continuation)as Branch;unfold pure_resume in Branch;cbn[ resume_exit resume_types resume_results resume_region resume_environment]in Branch;rewrite Branch;destruct(begin_branch iw {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|} types0 yes no value0 env continuation);reflexivity.
     * unfold step_thread;cbn[pure_control pure_region pure_instruction];destruct(check_execution_context _ _);try reflexivity;
       cbn[bind_execution];destruct(lookup_scalar _ _);try reflexivity;cbn[bind_execution];
       destruct(lookup_scalar _ _);try reflexivity;cbn[bind_execution];destruct(lookup_scalar _ _);try reflexivity;
       cbn[bind_execution];destruct(lookup_bindings _ _);try reflexivity;cbn[bind_execution].
       pose proof(pure_begin_loop iw {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|} induction arguments types0 body value0 value1 value2 value3 continuation)as Loop;unfold pure_resume in Loop;cbn[ resume_exit resume_types resume_results resume_region resume_environment]in Loop;rewrite Loop;destruct(begin_loop iw {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|} induction arguments types0 body value0 value1 value2 value3 continuation);reflexivity.
 - unfold step_thread;cbn[pure_control];destruct(check_execution_context _ _);reflexivity.
Qed.
End Transport.

Theorem pure_step_thread:forall(rule:pure_rewrite)iw cfg context control memory,
 step_thread iw cfg context(pure_control rule control)memory=
 pure_outcome(fun '(next,memory)=>(pure_control rule next,memory))(step_thread iw cfg context control memory).
Proof. intros;apply contextual_step_thread;apply closed_pure_head_law. Qed.
