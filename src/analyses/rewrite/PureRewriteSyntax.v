(** Shape-preserving pure instruction rewrites retain runtime bindings and memory.
    The pass supplies a closed operation law. Callers supply no proof callback. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep ThreadRank Interleaving Barrier Trace.
Import ListNotations.
Record pure_rewrite_map := {
 pure_scalar_rule:structured_region->nat->scalar_operation->list nat->scalar_operation*list nat;
 pure_float_rule:structured_region->nat->floating_operation->list nat->floating_operation*list nat
}.
Record pure_rewrite := {
 pure_map:pure_rewrite_map;
 pure_scalar_law:forall following operation operands iw cfg context fuel run id env memory,
  let '(next,args):=pure_scalar_rule pure_map following id operation operands in
  eval_instruction_in_context iw cfg context fuel run(ScalarInstruction id next args)env memory=
  eval_instruction_in_context iw cfg context fuel run(ScalarInstruction id operation operands)env memory;
 pure_float_law:forall following operation operands iw cfg context fuel run id env memory,
  let '(next,args):=pure_float_rule pure_map following id operation operands in
  eval_instruction_in_context iw cfg context fuel run(FloatingInstruction id next args)env memory=
  eval_instruction_in_context iw cfg context fuel run(FloatingInstruction id operation operands)env memory
}.
Coercion pure_map:pure_rewrite >-> pure_rewrite_map.
Section Map.
Variable rule:pure_rewrite_map.
Fixpoint pure_region region:=match region with
 |RegionEnd kind values=>RegionEnd kind values
 |RegionDo instruction next=>RegionDo(pure_instruction next instruction)(pure_region next)
 end
with pure_instruction following instruction{struct instruction}:=match instruction with
 |ScalarInstruction id operation operands=>let '(next,args):=pure_scalar_rule rule following id operation operands in ScalarInstruction id next args
 |FloatingInstruction id operation operands=>let '(next,args):=pure_float_rule rule following id operation operands in FloatingInstruction id next args
 |IfInstruction condition results types yes no=>IfInstruction condition results types(pure_region yes)(pure_region no)
 |ForInstruction lower upper step induction arguments initial results types body=>
  ForInstruction lower upper step induction arguments initial results types(pure_region body)
 |other=>other end.
Definition pure_resume parent:region_resume:={|
 resume_exit:=resume_exit parent;resume_types:=resume_types parent;resume_results:=resume_results parent;
 resume_region:=pure_region(resume_region parent);resume_environment:=resume_environment parent|}.
Definition pure_loop loop:loop_resume:={|
 loop_parent:=pure_resume(loop_parent loop);loop_induction:=loop_induction loop;loop_arguments:=loop_arguments loop;
 loop_types:=loop_types loop;loop_region:=pure_region(loop_region loop);loop_next_index:=loop_next_index loop;
 loop_upper:=loop_upper loop;loop_step:=loop_step loop|}.
Fixpoint pure_continuation continuation:=match continuation with
 |FinishThread=>FinishThread|ResumeBranch parent rest=>ResumeBranch(pure_resume parent)(pure_continuation rest)
 |ResumeLoop loop rest=>ResumeLoop(pure_loop loop)(pure_continuation rest)end.
Definition pure_control control:=match control with
 |ThreadFinished=>ThreadFinished|ThreadRunning expected types region env continuation=>
 ThreadRunning expected types(pure_region region)env(pure_continuation continuation)end.
Definition pure_physical thread:physical_thread:={|thread_context:=thread_context thread;thread_state:=pure_control(thread_state thread)|}.
Definition pure_wait wait:barrier_wait:={|wait_occurrence:=wait_occurrence wait;wait_resume:=pure_control(wait_resume wait)|}.
Definition pure_thread thread:barrier_thread:={|collective_thread:=pure_physical(collective_thread thread);
 collective_generation:=collective_generation thread;collective_wait:=option_map pure_wait(collective_wait thread)|}.
Definition pure_state state:barrier_state:={|collective_settings:=collective_settings state;
 collective_capabilities:=collective_capabilities state;collective_threads:=map pure_thread(collective_threads state);
 collective_memory:=collective_memory state;collective_publications:=collective_publications state|}.
Lemma pure_primitive:forall following instruction,primitive_instruction(pure_instruction following instruction)=primitive_instruction instruction.
Proof. intros following [];cbn[pure_instruction primitive_instruction];try reflexivity.
 all: first [destruct(pure_scalar_rule rule following result operation operands);reflexivity | destruct(pure_float_rule rule following result operation operands);reflexivity]. Qed.
Lemma pure_active_indices:forall continuation,active_loop_indices(pure_continuation continuation)=active_loop_indices continuation.
Proof. induction continuation;cbn;congruence. Qed.
Lemma pure_continuation_positive:forall continuation,continuation_positive(pure_continuation continuation)<->continuation_positive continuation.
Proof. induction continuation;cbn;intuition. Qed.
Lemma pure_control_positive:forall control,control_positive(pure_control control)<->control_positive control.
Proof. intros [];cbn[pure_control control_positive];[apply pure_continuation_positive|tauto]. Qed.
Lemma pure_finished:forall control,pure_control control=ThreadFinished<->control=ThreadFinished.
Proof. intros [];cbn[pure_control];split;congruence. Qed.
Lemma pure_thread_access:forall iw cfg context control memory,
 thread_access iw cfg context(pure_control control)memory=thread_access iw cfg context control memory.
Proof. intros iw cfg context [expected types [kind values|instruction next] env continuation|] memory;
 try reflexivity;destruct instruction;cbn[pure_control pure_region pure_instruction];try reflexivity.
 all: first [destruct(pure_scalar_rule rule next result operation operands);reflexivity | destruct(pure_float_rule rule next result operation operands);reflexivity]. Qed.
End Map.

Lemma pure_primitive_execution:forall(rule:pure_rewrite)following instruction,
 primitive_instruction instruction=true->forall iw cfg context fuel run env memory,
 eval_instruction_in_context iw cfg context fuel run(pure_instruction rule following instruction)env memory=
 eval_instruction_in_context iw cfg context fuel run instruction env memory.
Proof.
 intros rule following instruction Primitive;destruct instruction;try discriminate;intros;try reflexivity.
 - cbn[pure_instruction];pose proof(pure_scalar_law rule following operation operands iw cfg context fuel run result env memory)as Law.
   destruct(pure_scalar_rule rule following result operation operands);exact Law.
 - cbn[pure_instruction];pose proof(pure_float_law rule following operation operands iw cfg context fuel run result env memory)as Law.
   destruct(pure_float_rule rule following result operation operands);exact Law.
Qed.
