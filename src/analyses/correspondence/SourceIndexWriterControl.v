(** A checked SSA index writer retains actual value provenance through resumable
    branches and loops. The tracked binding can start absent. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR StaticOperations StaticStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.StructuredEquality execution.RuntimeResultReadFrames execution.StructuredBindingFrame execution.StructuredControlFrame memory.IndexProvenance mapping.OutputFoldAccess readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Open Scope Z_scope.
Definition checked_index_add_writer result left right:=ScalarInstruction result
 {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[OverflowFlags false false]|}[left;right].
Definition index_writer_ids_absentb index ids:=negb(existsb(Nat.eqb index)ids).
Fixpoint index_writer_regionb index writer region:=match region with
 |RegionEnd _ _=>true
 |RegionDo instruction following=>index_writer_instructionb index writer instruction && index_writer_regionb index writer following end
with index_writer_instructionb index writer instruction:=match instruction with
 |IfInstruction _ results _ yes no=>index_writer_ids_absentb index results &&index_writer_regionb index writer yes &&index_writer_regionb index writer no
 |ForInstruction _ _ _ induction arguments _ results _ body=>
  index_writer_ids_absentb index(induction::arguments++results)&&index_writer_regionb index writer body
 |_=>if existsb(Nat.eqb index)(instruction_result_ids instruction)then
  if structured_instruction_eq_dec instruction writer then true else false else true end.
Lemma index_writer_ids_absentb_sound:forall index ids,
 index_writer_ids_absentb index ids=true->~In index ids.
Proof.
 intros index ids Checked Member;unfold index_writer_ids_absentb in Checked;apply Bool.negb_true_iff in Checked.
 assert(existsb(Nat.eqb index)ids=true).
 { apply existsb_exists;exists index;split;[exact Member|apply Nat.eqb_refl]. }
 congruence.
Qed.
Lemma index_writer_region_part:forall child root,
 structured_region_part child root->forall index writer,index_writer_regionb index writer root=true->index_writer_regionb index writer child=true.
Proof.
 intros child root Part;induction Part;intros index writer Checked;[exact Checked|..];
 cbn[index_writer_regionb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 - eapply IHPart;exact Tail.
 - cbn[index_writer_instructionb]in Head;apply Bool.andb_true_iff in Head as[Absent Body];eapply IHPart;exact Body.
 - cbn[index_writer_instructionb]in Head;apply Bool.andb_true_iff in Head as[Yes No];apply Bool.andb_true_iff in Yes as[Absent Yes];eapply IHPart;exact Yes.
 - cbn[index_writer_instructionb]in Head;apply Bool.andb_true_iff in Head as[Yes No];eapply IHPart;exact No.
Qed.
Definition index_writer_environment iw index left right a b(env:runtime_environment):=
 env left=Some(ScalarBinding(make_bits iw Index a))/\env right=Some(ScalarBinding(make_bits iw Index b))/\
 (env index=None\/(env index=Some(ScalarBinding(make_bits iw Index(a+b))))).
Lemma index_writer_bind_excluded:forall iw index left right a b first ids values local,
 index_writer_environment iw index left right a b first->~In index ids->
 bind_runtime_values first ids values=Returned local->index_writer_environment iw index left right a b local.
Proof.
 intros iw index left right a b first ids values local[Left[Right Index]]Absent Bind.
 split;[eapply bind_runtime_values_preserves_existing;eassumption|].
 split;[eapply bind_runtime_values_preserves_existing;eassumption|].
 rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind index Absent);exact Index.
Qed.
Theorem actual_index_add_writer:forall iw cfg context fuel run result left right a b first memory local final,
 left<>right->first left=Some(ScalarBinding(make_bits iw Index a))->first right=Some(ScalarBinding(make_bits iw Index b))->
 eval_instruction_in_context iw cfg context fuel run(checked_index_add_writer result left right)first memory=Returned(local,final)->
 local result=Some(ScalarBinding(make_bits iw Index(a+b))).
Proof.
 intros iw cfg context fuel run result left right a b first memory local final Different Left Right Run.
 set(facts:=[(left,affine_literal a);(right,affine_literal b)]).
 assert(Models:affine_environment_models iw 0 0 facts first).
 { intros id expression[Head|[Head|False]];[inversion Head;subst;exact Left|inversion Head;subst;exact Right|contradiction]. }
 pose proof(structured_affine_instruction_facts_sound(checked_index_add_writer result left right)iw cfg context fuel run 0 0 facts first memory local final Models Run)as After.
 assert(Lookup:affine_lookup(affine_instruction_facts facts(checked_index_add_writer result left right))result=
 Some(affine_add(affine_literal a)(affine_literal b))).
 { unfold facts,checked_index_add_writer;cbn[affine_instruction_facts derive_affine_scalar derive_affine_binary affine_lookup scalar_result scalar_instruction].
   unfold derive_affine_binary;cbn[affine_lookup];rewrite Nat.eqb_refl;destruct(Nat.eqb right left)eqn:Same.
   - apply Nat.eqb_eq in Same;congruence.
   - rewrite Nat.eqb_refl;cbn[affine_lookup];rewrite Nat.eqb_refl;reflexivity. }
 pose proof(After result(affine_add(affine_literal a)(affine_literal b))(affine_lookup_member _ _ _ Lookup))as Result.
 rewrite affine_value_add in Result;change(local result=Some(ScalarBinding(make_bits iw Index(a+b))))in Result;exact Result.
Qed.
Lemma checked_index_writer_primitive_cases:forall index writer instruction,
 primitive_instruction instruction=true->index_writer_instructionb index writer instruction=true->
 (~In index(instruction_result_ids instruction))\/instruction=writer.
Proof.
 intros index writer instruction Primitive Checked.
 destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
 cbn[index_writer_instructionb]in Checked.
 all:match type of Checked with context[existsb _ ?ids]=>
 destruct(existsb(Nat.eqb index)ids)eqn:Results end.
 all:try match type of Checked with context[if ?decision then _ else _]=>
 destruct decision as[Same|Different];[right;exact Same|discriminate]end.
 all:left;intro Member;assert(existsb(Nat.eqb index)(instruction_result_ids _)=true)by
 (apply existsb_exists;exists index;split;[exact Member|apply Nat.eqb_refl]);congruence.
Qed.
Theorem checked_index_writer_primitive_step:forall iw cfg context fuel run index left right a b instruction first memory local final,
 left<>right->index_writer_instructionb index(checked_index_add_writer index left right)instruction=true->primitive_instruction instruction=true->
 index_writer_environment iw index left right a b first->
 eval_instruction_in_context iw cfg context fuel run instruction first memory=Returned(local,final)->
 index_writer_environment iw index left right a b local.
Proof.
 intros iw cfg context fuel run index left right a b instruction first memory local final Different Checked Primitive [Left[Right Tracked]]Run.
 split;[eapply structured_instruction_preserves_existing;eassumption|].
 split;[eapply structured_instruction_preserves_existing;eassumption|].
 destruct(checked_index_writer_primitive_cases _ _ _ Primitive Checked)as[Excluded|Same].
 - rewrite(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Run index Excluded);exact Tracked.
 - rewrite Same in Run;right;eapply actual_index_add_writer;eassumption.
Qed.

Fixpoint index_writer_continuation_frame iw index left right a b root continuation:Prop:=match continuation with
 |FinishThread=>True
 |ResumeBranch parent rest=>structured_region_part(resume_region parent)root/\~In index(resume_results parent)/\
 index_writer_environment iw index left right a b(resume_environment parent)/\index_writer_continuation_frame iw index left right a b root rest
 |ResumeLoop loop rest=>structured_region_part(loop_region loop)root/\structured_region_part(resume_region(loop_parent loop))root/\
 ~In index(loop_induction loop::loop_arguments loop++resume_results(loop_parent loop))/\
 index_writer_environment iw index left right a b(resume_environment(loop_parent loop))/\index_writer_continuation_frame iw index left right a b root rest end.
Definition index_writer_control_frame iw index left right a b root control:=match control with
 |ThreadFinished=>True
 |ThreadRunning _ _ region env continuation=>structured_region_part region root/\index_writer_environment iw index left right a b env/\
 index_writer_continuation_frame iw index left right a b root continuation end.
Lemma index_writer_resume_parent:forall iw index left right a b root parent rest values active,
 structured_region_part(resume_region parent)root->~In index(resume_results parent)->
 index_writer_environment iw index left right a b(resume_environment parent)->index_writer_continuation_frame iw index left right a b root rest->
 resume_parent parent rest values=Returned active->index_writer_control_frame iw index left right a b root active.
Proof.
 intros iw index left right a b root parent rest values active Part Absent Env Rest Run;unfold resume_parent in Run.
 destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Run;try discriminate;inversion Run;subst;split;[exact Part|];split;[|exact Rest].
 eapply index_writer_bind_excluded;eassumption.
Qed.
Lemma index_writer_enter_loop:forall iw index left right a b root parent induction arguments types body iv upper step values rest active,
 structured_region_part body root->structured_region_part(resume_region parent)root->
 ~In index(induction::arguments++resume_results parent)->
 index_writer_environment iw index left right a b(resume_environment parent)->index_writer_continuation_frame iw index left right a b root rest->
 enter_loop iw parent induction arguments types body iv upper step values rest=Returned active->index_writer_control_frame iw index left right a b root active.
Proof.
 intros iw index left right a b root parent induction arguments types body iv upper step values rest active Body Part Absent Env Rest Run.
 assert(Binders:~In index(induction::arguments)).
 { intros[Same|Member];apply Absent;[left;exact Same|right;apply in_or_app;left;exact Member]. }
 assert(Results:~In index(resume_results parent)).
 { intro Member;apply Absent;right;apply in_or_app;right;exact Member. }
 unfold enter_loop in Run;destruct(runtime_arguments_check iw types values);[|discriminate].
 destruct(iv<?upper)eqn:Active.
 - destruct(signed_index_rangeb iw(iv+step));[|discriminate].
   destruct(bind_runtime_values(resume_environment parent)(induction::arguments)(ScalarBinding(make_bits iw Index iv)::values))
   as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run;try discriminate;inversion Run;subst.
   cbn[index_writer_control_frame];split;[exact Body|];split.
   + exact(index_writer_bind_excluded iw index left right a b _ _ _ _ Env Binders Bind).
   +
   cbn[index_writer_continuation_frame loop_region loop_parent loop_induction loop_arguments];split;[exact Body|];split;[exact Part|];split;[exact Absent|];split;[exact Env|exact Rest].
 - eapply index_writer_resume_parent;eassumption.
Qed.
Lemma index_writer_resume_continuation:forall iw index left right a b root continuation values active,
 index_writer_continuation_frame iw index left right a b root continuation->
 resume_continuation iw continuation values=Returned active->index_writer_control_frame iw index left right a b root active.
Proof.
 intros iw index left right a b root continuation values active Cap Run;destruct continuation as[|parent rest|loop rest].
 - destruct values;cbn in Run;try discriminate;inversion Run;exact I.
 - destruct Cap as[Part[Absent[Env Rest]]];eapply index_writer_resume_parent;eassumption.
 - destruct Cap as[Body[Part[Absent[Env Rest]]]];eapply index_writer_enter_loop with(parent:=loop_parent loop)(body:=loop_region loop);eassumption.
Qed.
Lemma index_writer_begin_loop:forall iw index left right a b root parent induction arguments types body lower upper step values rest active,
 structured_region_part body root->structured_region_part(resume_region parent)root->
 ~In index(induction::arguments++resume_results parent)->
 index_writer_environment iw index left right a b(resume_environment parent)->index_writer_continuation_frame iw index left right a b root rest->
 begin_loop iw parent induction arguments types body lower upper step values rest=Returned active->index_writer_control_frame iw index left right a b root active.
Proof.
 intros iw index left right a b root parent induction arguments types body lower upper step values rest active Body Part Absent Env Rest Run.
 unfold begin_loop in Run;destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length(resume_results parent))(length types));[|discriminate].
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&runtime_arguments_check iw types values);[|discriminate].
 destruct lower,upper,step;try discriminate;destruct(0<?signed_bits iw Index bits1);[|discriminate].
 eapply index_writer_enter_loop with(parent:=parent)(induction:=induction)(arguments:=arguments)(types:=types)(body:=body);eassumption.
Qed.
Lemma index_writer_begin_branch:forall iw index left right a b root parent types yes no condition env rest active,
 structured_region_part yes root->structured_region_part no root->structured_region_part(resume_region parent)root->~In index(resume_results parent)->
 index_writer_environment iw index left right a b env->index_writer_environment iw index left right a b(resume_environment parent)->
 index_writer_continuation_frame iw index left right a b root rest->
 begin_branch iw parent types yes no condition env rest=Returned active->index_writer_control_frame iw index left right a b root active.
Proof.
 intros iw index left right a b root parent types yes no condition env rest active Yes No Part Absent Env Parent Rest Run.
 unfold begin_branch in Run;destruct(scalar_arguments_check iw[Integer W1][condition]);[|discriminate].
 destruct condition as[ty bits|ty];[|discriminate];destruct(bits=?0);inversion Run;subst;cbn[index_writer_control_frame].
 all:split;[assumption|];split;[exact Env|];cbn[index_writer_continuation_frame];split;[exact Part|];split;[exact Absent|];split;[exact Parent|exact Rest].
Qed.

Theorem checked_index_writer_control_step:forall iw cfg context index left right a b root control memory active final,
 left<>right->index_writer_regionb index(checked_index_add_writer index left right)root=true->
 check_execution_context iw context=Returned tt->index_writer_control_frame iw index left right a b root control->
 step_thread iw cfg context control memory=Returned(active,final)->index_writer_control_frame iw index left right a b root active.
Proof.
 intros iw cfg context index left right a b root control memory active final Different Checked Context Frame Run.
 destruct control as[expected types region env rest|];[|unfold step_thread in Run;rewrite Context in Run;discriminate].
 destruct Frame as[Part[Env Rest]];destruct region as[kind ids|instruction following].
 - unfold step_thread in Run;rewrite Context in Run;cbn[bind_execution]in Run.
   destruct(exit_eqb kind expected);[|discriminate].
   destruct(lookup_bindings env ids)as[values|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct(runtime_arguments_check iw types values);[|discriminate].
   destruct(resume_continuation iw rest values)as[next|reason| |reason|reason]eqn:Resume;cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst;eapply index_writer_resume_continuation;eassumption.
 - pose proof(structured_region_part_next _ _ _ Part)as Following.
   pose proof(index_writer_region_part _ _ Part index(checked_index_add_writer index left right)Checked)as Local.
   cbn[index_writer_regionb]in Local;apply Bool.andb_true_iff in Local as[Head Tail].
   destruct(primitive_instruction instruction)eqn:Primitive.
   + rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context)in Run.
     destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
     as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
     inversion Run;subst;split;[exact Following|];split;[|exact Rest].
     eapply checked_index_writer_primitive_step;eassumption.
   + destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
     unfold step_thread in Run;rewrite Context in Run;cbn[bind_execution]in Run.
     * cbn[index_writer_instructionb]in Head;apply Bool.andb_true_iff in Head as[Yes No];apply Bool.andb_true_iff in Yes as[Absent Yes].
       apply index_writer_ids_absentb_sound in Absent.
       destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
       destruct(begin_branch _ _ _ _ _ _ _ _)as[next|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Run;try discriminate.
       inversion Run;subst;destruct(structured_region_part_branches _ _ _ _ _ _ _ Part)as[YesPart NoPart].
       eapply index_writer_begin_branch with(parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|});
       [exact YesPart|exact NoPart|exact Following|exact Absent|exact Env|exact Env|exact Rest|exact Branch].
     * cbn[index_writer_instructionb]in Head;apply Bool.andb_true_iff in Head as[Absent Body];apply index_writer_ids_absentb_sound in Absent.
       destruct(lookup_scalar env lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
       destruct(lookup_scalar env upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
       destruct(lookup_scalar env step)as[delta|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
       destruct(lookup_bindings env initial)as[values|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
       destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[next|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Run;try discriminate.
       inversion Run;subst;eapply index_writer_begin_loop with(parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|});
       [|exact Following|exact Absent|exact Env|exact Rest|exact Loop].
       eapply structured_region_part_loop;exact Part.
Qed.
Theorem checked_index_writer_execution:forall iw cfg context index left right a b root control memory active final,
 left<>right->index_writer_regionb index(checked_index_add_writer index left right)root=true->check_execution_context iw context=Returned tt->
 index_writer_control_frame iw index left right a b root control->thread_execution iw cfg context control memory active final->
 index_writer_control_frame iw index left right a b root active.
Proof.
 intros iw cfg context index left right a b root control memory active final Different Checked Context Frame Execution.
 revert Frame;induction Execution;intros Frame;[exact Frame|apply IHExecution;eapply checked_index_writer_control_step;eassumption].
Qed.
Theorem initial_index_writer_control:forall iw index left right a b root env,
 env left=Some(ScalarBinding(make_bits iw Index a))->env right=Some(ScalarBinding(make_bits iw Index b))->env index=None->
 index_writer_control_frame iw index left right a b root(initial_thread_control root env).
Proof. intros;split;[constructor|];split;[repeat split;auto|exact I]. Qed.
