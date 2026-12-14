(** * Successful scalar loops expose actual body execution witnesses.
    The existing controller retains exact intermediate memories.
    Empty-result bodies bind each induction value through bind_fresh. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.IterationControl.
Import ListNotations.
Open Scope Z_scope.

Theorem runtime_empty_iteration_origin : forall iterations iw body index upper stride memory final,
  index<upper ->
  run_runtime_for (S iterations) iw [] body index upper stride [] memory=Returned ([],final) ->
  exists middle,body index [] memory=Returned ([],middle) /\
    run_runtime_for iterations iw [] body (index+stride) upper stride [] middle=Returned ([],final).
Proof.
  intros iterations iw body index upper stride memory final Hactive E.
  cbn [run_runtime_for run_typed_for] in E;rewrite (proj2 (Z.ltb_lt _ _) Hactive) in E.
  destruct (signed_index_rangeb iw (index+stride));[|discriminate].
  unfold check_typed_region_result in E.
  destruct (body index [] memory) as [[values middle]|r| |r|r] eqn:Ebody;
    cbn [bind_execution] in E;try discriminate.
  destruct values as [|value values];[|discriminate].
  cbn [runtime_arguments_check bind_execution] in E;exists middle;split;[reflexivity|exact E].
Qed.

Theorem runtime_empty_four_iteration_memories : forall iw body base memory final,
  run_runtime_for 4 iw [] body base (base+4) 1 [] memory=Returned ([],final) ->
  exists first second third,
    body base [] memory=Returned ([],first) /\
    body (base+1) [] first=Returned ([],second) /\
    body (base+2) [] second=Returned ([],third) /\
    body (base+3) [] third=Returned ([],final).
Proof.
  intros iw body base memory final E.
  destruct (runtime_empty_iteration_origin 3 iw body base (base+4) 1 memory final ltac:(lia) E)
    as [first [Efirst Erest]].
  destruct (runtime_empty_iteration_origin 2 iw body (base+1) (base+4) 1 first final ltac:(lia) Erest)
    as [second [Esecond Erest2]].
  replace (base+1+1) with (base+2) in Erest2 by ring.
  destruct (runtime_empty_iteration_origin 1 iw body (base+2) (base+4) 1 second final ltac:(lia) Erest2)
    as [third [Ethird Erest3]].
  replace (base+2+1) with (base+3) in Erest3 by ring.
  destruct (runtime_empty_iteration_origin 0 iw body (base+3) (base+4) 1 third final ltac:(lia) Erest3)
    as [last [Elast Erest4]].
  replace (base+3+1) with (base+4) in Erest4 by ring.
  cbn [run_runtime_for run_typed_for] in Erest4.
  rewrite Z.ltb_irrefl in Erest4.
  inversion Erest4;subst last;exists first,second,third;repeat split;assumption.
Qed.

Theorem scalar_empty_body_origin : forall iw parent induction body run index memory final,
  loop_region_body iw parent induction [] [] body run index [] memory=Returned ([],final) ->
  exists local,
    bind_fresh (resume_environment parent) induction (ScalarBinding (make_bits iw Index index))=Returned local /\
    run YieldExit [] body local memory=Returned ([],final).
Proof.
  intros iw parent induction body run index memory final E.
  unfold loop_region_body in E;cbn [bind_runtime_values] in E.
  destruct (bind_fresh (resume_environment parent) induction (ScalarBinding (make_bits iw Index index)))
    as [local|r| |r|r] eqn:Ebind;cbn [bind_runtime_values bind_execution] in E;try discriminate.
  exists local;split;[reflexivity|exact E].
Qed.

Theorem scalar_four_iterations_decompose : forall iw cfg context fuel parent induction body base memory final,
  run_runtime_for 4 iw []
    (loop_region_body iw (iteration_parent parent) induction [] [] body (eval_region_in_context fuel iw cfg context))
    base (base+4) 1 [] memory=Returned ([],final) ->
  exists zero one two three first second third,
    bind_fresh parent induction (ScalarBinding (make_bits iw Index base))=Returned zero /\
    bind_fresh parent induction (ScalarBinding (make_bits iw Index (base+1)))=Returned one /\
    bind_fresh parent induction (ScalarBinding (make_bits iw Index (base+2)))=Returned two /\
    bind_fresh parent induction (ScalarBinding (make_bits iw Index (base+3)))=Returned three /\
    eval_region_in_context fuel iw cfg context YieldExit [] body zero memory=Returned ([],first) /\
    eval_region_in_context fuel iw cfg context YieldExit [] body one first=Returned ([],second) /\
    eval_region_in_context fuel iw cfg context YieldExit [] body two second=Returned ([],third) /\
    eval_region_in_context fuel iw cfg context YieldExit [] body three third=Returned ([],final).
Proof.
  intros iw cfg context fuel parent induction body base memory final E.
  destruct (runtime_empty_four_iteration_memories _ _ _ _ _ E) as [first [second [third [Ezero [Eone [Etwo Ethree]]]]]].
  destruct (scalar_empty_body_origin _ _ _ _ _ _ _ _ Ezero) as [zero [Bzero Rzero]].
  destruct (scalar_empty_body_origin _ _ _ _ _ _ _ _ Eone) as [one [Bone Rone]].
  destruct (scalar_empty_body_origin _ _ _ _ _ _ _ _ Etwo) as [two [Btwo Rtwo]].
  destruct (scalar_empty_body_origin _ _ _ _ _ _ _ _ Ethree) as [three [Bthree Rthree]].
  cbn [iteration_parent resume_environment] in Bzero,Bone,Btwo,Bthree.
  exists zero,one,two,three,first,second,third;repeat split;assumption.
Qed.
