(** Embed an ordinary local fragment in a caller's saved control context.
    Nested scopes retain their original regions. The root suffix and final
    continuation are supplied by the enclosing source phase or member call. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace.
Import ListNotations.

Record thread_fragment_context:={
 fragment_outer_exit:region_exit;
 fragment_outer_types:list runtime_type;
 fragment_outer_suffix:structured_region;
 fragment_outer_continuation:thread_continuation
}.
Fixpoint fragment_replace_end suffix body:=match body with
 |RegionEnd _ _=>suffix|RegionDo instruction following=>RegionDo instruction(fragment_replace_end suffix following)end.
Definition fragment_root_parent context parent:region_resume:={|
 resume_exit:=fragment_outer_exit context;resume_types:=fragment_outer_types context;
 resume_results:=resume_results parent;resume_region:=fragment_replace_end(fragment_outer_suffix context)(resume_region parent);
 resume_environment:=resume_environment parent|}.
Definition fragment_parent context rest parent:=match rest with
 |FinishThread=>fragment_root_parent context parent|_=>parent end.
Definition fragment_loop context rest frame:loop_resume:={|
 loop_parent:=fragment_parent context rest(loop_parent frame);loop_induction:=loop_induction frame;
 loop_arguments:=loop_arguments frame;loop_types:=loop_types frame;loop_region:=loop_region frame;
 loop_next_index:=loop_next_index frame;loop_upper:=loop_upper frame;loop_step:=loop_step frame|}.
Fixpoint fragment_continuation context rest:=match rest with
 |FinishThread=>fragment_outer_continuation context
 |ResumeBranch parent next=>ResumeBranch(fragment_parent context next parent)(fragment_continuation context next)
 |ResumeLoop frame next=>ResumeLoop(fragment_loop context next frame)(fragment_continuation context next)end.
Definition fragment_control context control:=match control with
 |ThreadFinished=>ThreadFinished
 |ThreadRunning expected types body env FinishThread=>ThreadRunning(fragment_outer_exit context)(fragment_outer_types context)
 (fragment_replace_end(fragment_outer_suffix context)body)env(fragment_outer_continuation context)
 |ThreadRunning expected types body env rest=>ThreadRunning expected types body env(fragment_continuation context rest)end.
Definition fragment_internalb control:=match control with
 |ThreadFinished=>false|ThreadRunning _ _ (RegionEnd _ _) _ FinishThread=>false|_=>true end.

Fixpoint fragment_void_rootb kind body:=match body with
 |RegionEnd actual []=>exit_eqb actual kind|RegionEnd _ (_::_)=>false
 |RegionDo _ following=>fragment_void_rootb kind following end.
Theorem fragment_void_root_suffix : forall body kind,
 fragment_void_rootb kind body=true ->fragment_replace_end(RegionEnd kind[])body=body.
Proof.
 induction body as[actual values|instruction following IH];intros kind Checked;cbn[fragment_void_rootb fragment_replace_end]in Checked|-*.
 - destruct values;[|discriminate];destruct actual,kind;cbn[exit_eqb]in Checked;discriminate||reflexivity.
 - rewrite IH by exact Checked;reflexivity.
Qed.
Theorem fragment_void_root_prefix : forall instructions kind,
 fragment_void_rootb kind(fold_right RegionDo(RegionEnd kind[])instructions)=true.
Proof. induction instructions;intros[];cbn[fold_right fragment_void_rootb exit_eqb];auto. Qed.

Theorem fragment_parent_environment : forall context rest parent,
 resume_environment(fragment_parent context rest parent)=resume_environment parent.
Proof. intros context rest parent;destruct rest;reflexivity. Qed.
Theorem fragment_parent_results : forall context rest parent,
 resume_results(fragment_parent context rest parent)=resume_results parent.
Proof. intros context rest parent;destruct rest;reflexivity. Qed.

Theorem fragment_resume_parent : forall context parent rest values,
 resume_parent(fragment_parent context rest parent)(fragment_continuation context rest)values=
 bind_execution(resume_parent parent rest values)(fun active=>Returned(fragment_control context active)).
Proof.
 intros context parent rest values;unfold resume_parent;rewrite fragment_parent_environment,fragment_parent_results.
 destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)as[local|reason| |reason|reason];
 cbn[bind_execution];try reflexivity;destruct rest;reflexivity.
Qed.

Theorem fragment_enter_loop : forall context iw parent induction arguments types body index upper stride values rest,
 enter_loop iw(fragment_parent context rest parent)induction arguments types body index upper stride values
 (fragment_continuation context rest)=
 bind_execution(enter_loop iw parent induction arguments types body index upper stride values rest)
 (fun active=>Returned(fragment_control context active)).
Proof.
 intros context iw parent induction arguments types body index upper stride values rest.
 unfold enter_loop;rewrite fragment_parent_environment.
 destruct(runtime_arguments_check iw types values);[|reflexivity].
 destruct(index<?upper)%Z;[|apply fragment_resume_parent].
 destruct(signed_index_rangeb iw(index+stride));[|reflexivity].
 destruct(bind_runtime_values(resume_environment parent)(induction::arguments)
 (ScalarBinding(make_bits iw Index index)::values))as[local|reason| |reason|reason];
 cbn[bind_execution];try reflexivity;destruct rest;reflexivity.
Qed.

Theorem fragment_resume_continuation : forall context iw rest values,
 rest<>FinishThread ->
 resume_continuation iw(fragment_continuation context rest)values=
 bind_execution(resume_continuation iw rest values)(fun active=>Returned(fragment_control context active)).
Proof.
 intros context iw rest values Nonroot;destruct rest as[|parent rest|frame rest];[contradiction| |].
 - cbn[fragment_continuation resume_continuation];apply fragment_resume_parent.
 - cbn[fragment_continuation resume_continuation fragment_loop];apply fragment_enter_loop.
Qed.

Theorem fragment_begin_loop : forall context iw parent induction arguments types body lower upper stride values rest,
 begin_loop iw(fragment_parent context rest parent)induction arguments types body lower upper stride values
 (fragment_continuation context rest)=
 bind_execution(begin_loop iw parent induction arguments types body lower upper stride values rest)
 (fun active=>Returned(fragment_control context active)).
Proof.
 intros context iw parent induction arguments types body lower upper stride values rest.
 unfold begin_loop;rewrite fragment_parent_results.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length(resume_results parent))(length types));[|reflexivity].
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;stride]&&runtime_arguments_check iw types values);[|reflexivity].
 destruct lower,upper,stride;try reflexivity;destruct(0<?signed_bits iw Index bits1)%Z;[apply fragment_enter_loop|reflexivity].
Qed.

Theorem fragment_begin_branch : forall context iw parent types yes no condition env rest,
 begin_branch iw(fragment_parent context rest parent)types yes no condition env(fragment_continuation context rest)=
 bind_execution(begin_branch iw parent types yes no condition env rest)(fun active=>Returned(fragment_control context active)).
Proof.
 intros context iw parent types yes no condition env rest;unfold begin_branch.
 destruct(scalar_arguments_check iw[Integer W1][condition]);[|reflexivity].
 destruct condition;try reflexivity;destruct rest;reflexivity.
Qed.

Theorem fragment_replace_end_prefix : forall instructions suffix kind values,
 fragment_replace_end suffix(fold_right RegionDo(RegionEnd kind values)instructions)=fold_right RegionDo suffix instructions.
Proof. induction instructions;intros;cbn[fold_right fragment_replace_end];[reflexivity|rewrite IHinstructions;reflexivity]. Qed.

Theorem fragment_end_control : forall context expected types kind values env,
 fragment_control context(ThreadRunning expected types(RegionEnd kind values)env FinishThread)=
 ThreadRunning(fragment_outer_exit context)(fragment_outer_types context)(fragment_outer_suffix context)env
 (fragment_outer_continuation context).
Proof. reflexivity. Qed.

Theorem fragment_step : forall frame iw cfg context control memory,
 fragment_internalb control=true ->
 step_thread iw cfg context(fragment_control frame control)memory=
 bind_execution(step_thread iw cfg context control memory)
 (fun '(active,final)=>Returned(fragment_control frame active,final)).
Proof.
 intros frame iw cfg context control memory Internal.
 destruct control as[expected types body env rest|];[|discriminate].
 destruct body as[kind ids|instruction following].
 - assert(Nonroot:rest<>FinishThread)by(intro Equal;subst rest;discriminate).
   assert(Control:fragment_control frame(ThreadRunning expected types(RegionEnd kind ids)env rest)=
    ThreadRunning expected types(RegionEnd kind ids)env(fragment_continuation frame rest))by(destruct rest;[contradiction|reflexivity|reflexivity]).
   rewrite Control;unfold step_thread.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   destruct(exit_eqb kind expected);[|reflexivity].
   destruct(lookup_bindings env ids)as[values|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   destruct(runtime_arguments_check iw types values);[|reflexivity].
   rewrite(fragment_resume_continuation frame iw rest values Nonroot),bind_execution_associative.
   destruct(resume_continuation iw rest values);reflexivity.
 - destruct(primitive_instruction instruction)eqn:Primitive.
   + destruct rest;cbn[fragment_control fragment_replace_end].
     all:unfold step_thread;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
     all:destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate.
     all:destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner _ env memory)
     as[[local written]|reason| |reason|reason];reflexivity.
   + destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|
     result source ty|result source offsets sizes steps ty|result operation operands|operation operands|
     condition results branch_types yes no|lower upper stride induction arguments initial results carried_types body|
     result operation operands|name];cbn[primitive_instruction]in Primitive;try discriminate.
     * pose proof(fun value=>fragment_begin_branch frame iw
       {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}
       branch_types yes no value env rest)as Commute.
       destruct rest;cbn[fragment_control fragment_replace_end];unfold step_thread;
       cbn[fragment_parent fragment_continuation]in Commute;
       unfold fragment_root_parent in Commute;cbn[resume_exit resume_types resume_results resume_region resume_environment]in Commute;
       destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
       all:destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution];try reflexivity.
       all:cbn[fragment_continuation];rewrite(Commute value);repeat rewrite bind_execution_associative.
       all:match goal with|-context[bind_execution(begin_branch ?w ?p ?t ?y ?n ?c ?e ?k)_]=>
       destruct(begin_branch w p t y n c e k)as[active|reason| |reason|reason];reflexivity end.
     * pose proof(fun lo hi delta values=>fragment_begin_loop frame iw
       {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}
       induction arguments carried_types body lo hi delta values rest)as Commute.
       destruct rest;cbn[fragment_control fragment_replace_end];unfold step_thread;
       cbn[fragment_parent fragment_continuation]in Commute;
       unfold fragment_root_parent in Commute;cbn[resume_exit resume_types resume_results resume_region resume_environment]in Commute;
       destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
       all:destruct(lookup_scalar env lower)as[lo|reason| |reason|reason];cbn[bind_execution];try reflexivity.
       all:destruct(lookup_scalar env upper)as[hi|reason| |reason|reason];cbn[bind_execution];try reflexivity.
       all:destruct(lookup_scalar env stride)as[delta|reason| |reason|reason];cbn[bind_execution];try reflexivity.
       all:destruct(lookup_bindings env initial)as[values|reason| |reason|reason];cbn[bind_execution];try reflexivity.
       all:cbn[fragment_continuation];rewrite(Commute lo hi delta values);repeat rewrite bind_execution_associative.
       all:match goal with|-context[bind_execution(begin_loop ?w ?p ?i ?a ?t ?b ?l ?h ?s ?v ?k)_]=>
       destruct(begin_loop w p i a t b l h s v k)as[active|reason| |reason|reason];reflexivity end.

Qed.

Theorem fragment_access : forall frame iw cfg context control memory,
 fragment_internalb control=true ->
 thread_access iw cfg context(fragment_control frame control)memory=thread_access iw cfg context control memory.
Proof.
 intros frame iw cfg context control memory Internal.
 destruct control as[expected types body env rest|];[|discriminate].
 destruct body as[kind ids|instruction following];destruct rest;cbn[fragment_internalb]in Internal;try discriminate.
 all:cbn[fragment_control fragment_replace_end thread_access];try reflexivity;destruct instruction;reflexivity.
Qed.
