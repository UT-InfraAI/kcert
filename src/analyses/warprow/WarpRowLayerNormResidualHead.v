(** Source output head in shifted coordinates. The anchor and residual mean
    are ordinary captured FP32 bindings; the input word comes from the actual
    readonly allocation snapshot. This result does not select a numeric mode. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun WarpRowSingleFold WarpRowSingleTail WarpRowLayerNormWords.
Import ListNotations.
Open Scope Z_scope.

Definition rlnq_head_code(anchor mean:nat)(h:wrs_head):=
 [ScalarInstruction(wh_index h)(wh_add h)[wh_base h;wh_column h];LoadInstruction(wh_value h)(wh_view h)[wh_index h];
  FloatingInstruction(wh_difference h)wr_subtract_operation[wh_value h;anchor];
  FloatingInstruction(wh_numerator h)wr_subtract_operation[wh_difference h;mean]].
Definition rlnq_difference anchor mean word:=rln_subtract_word(rln_subtract_word word anchor)mean.

Theorem rlnq_head_execution:forall cfg context h anchor mean parent fuel memory remaining local final snapshot base column view aword mword,
 check_execution_context Index64 context=Returned tt->
 scalar_instruction(wh_add h)=Binary Add->scalar_result(wh_add h)=Index->
 parent(wh_base h)=Some(ScalarBinding(Bits Index base))->parent(wh_column h)=Some(ScalarBinding(Bits Index column))->
 parent(wh_view h)=Some(FloatingMemrefBinding Binary32 view)->
 parent anchor=Some(warp_fold_decode aword)->parent mean=Some(warp_fold_decode mword)->
 0<=base+column<4611686018427387904->one_allocation_agreement memory snapshot(view_allocation view)->
 eval_instruction_prefix fuel Index64 cfg context(rlnq_head_code anchor mean h)parent memory=Returned(remaining,(local,final))->
 final=memory /\(forall id value,parent id=Some value->local id=Some value) /\
 (forall id,In id(runtime_prefix_result_ids(rlnq_head_code anchor mean h))->parent id=None) /\
 local(wh_index h)=Some(ScalarBinding(Bits Index(base+column))) /\
 local(wh_value h)=Some(warp_fold_decode(wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+column))) /\
 local(wh_difference h)=Some(warp_fold_decode(rln_subtract_word(wrs_load_word cfg context snapshot
   (FloatingMemrefBinding Binary32 view)(base+column))aword)) /\
 local(wh_numerator h)=Some(warp_fold_decode(rlnq_difference aword mword(wrs_load_word cfg context snapshot
   (FloatingMemrefBinding Binary32 view)(base+column)))).
Proof.
 intros cfg context h anchor mean parent fuel memory remaining local final snapshot base column view aword mword
  Context Add Result Base Column View Anchor Mean Address Agree Run.
 assert(Straight:forallb warp_fold_straightb(rlnq_head_code anchor mean h)=true)by reflexivity.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ Straight Run)as[Final[Fresh[Kept _]]];subst final.
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ parent memory local memory
  (wr_straight_readonly _ Straight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Run))as[_[_ Facts]].
 rewrite Forall_forall in Facts.
 assert(At:forall instruction,In instruction(rlnq_head_code anchor mean h)->complete_readonly_fact Index64 cfg context memory local instruction)
  by(intros;apply Facts;assumption).
 destruct(proj1(At _(or_introl eq_refl)))as[iargs[ivalue[IArgs[IEval Index]]]].
 cbn[lookup_scalars]in IArgs;rewrite(Kept _ _ Base),(Kept _ _ Column)in IArgs;cbn[bind_execution]in IArgs;injection IArgs as <-.
 rewrite(wf_index_add_value _ _ _ _ Add Result IEval),wrs_small in Index by exact Address.
 destruct(proj1(At _(or_intror(or_introl eq_refl))))as[binding[largs[lvalue[ViewArgs[LoadArgs[Load Bound]]]]]].
 unfold lookup_runtime_view in ViewArgs;rewrite(Kept _ _ View)in ViewArgs;injection ViewArgs as <-.
 cbn[lookup_scalars]in LoadArgs;rewrite Index in LoadArgs;cbn[bind_execution]in LoadArgs;injection LoadArgs as <-.
 rewrite(runtime_load_one_allocation _ _ _ memory snapshot)in Load
  by(intros layout Layout;cbn in Layout;injection Layout as <-;exact Agree).
 assert(Loaded:local(wh_value h)=Some(warp_fold_decode(wrs_load_word cfg context snapshot
  (FloatingMemrefBinding Binary32 view)(base+column)))).
 { unfold wrs_load_word;rewrite Load,(wrs_load_typed _ _ _ _ _ _ _ Load eq_refl);exact Bound. }
 pose proof(proj2(At _(or_intror(or_intror(or_introl eq_refl)))))as First.
 unfold floating_instruction_fact in First;cbn[floating_operation_hardware wr_subtract_operation]in First.
 destruct First as[fargs[fvalue[FArgs[FEval BoundFirst]]]];cbn[lookup_bindings]in FArgs;
  rewrite Loaded,(Kept _ _ Anchor)in FArgs;cbn[bind_execution]in FArgs;injection FArgs as <-.
 assert(Difference:local(wh_difference h)=Some(warp_fold_decode(rln_subtract_word(wrs_load_word cfg context snapshot
  (FloatingMemrefBinding Binary32 view)(base+column))aword))).
 { rewrite BoundFirst;unfold rln_subtract_word,rln_binary_word;rewrite(wr_eval_returned _ _ _ FEval).
   f_equal;symmetry;exact(wr_f32_round wr_subtract_operation _ _ eq_refl FEval). }
 pose proof(proj2(At _(or_intror(or_intror(or_intror(or_introl eq_refl))))))as Second.
 unfold floating_instruction_fact in Second;cbn[floating_operation_hardware wr_subtract_operation]in Second.
 destruct Second as[sargs[svalue[SArgs[SEval BoundSecond]]]];cbn[lookup_bindings]in SArgs;
  rewrite Difference,(Kept _ _ Mean)in SArgs;cbn[bind_execution]in SArgs;injection SArgs as <-.
 repeat split;try assumption.
 rewrite BoundSecond;unfold rlnq_difference;unfold rln_subtract_word at 1;unfold rln_binary_word;rewrite(wr_eval_returned _ _ _ SEval).
 f_equal;symmetry;exact(wr_f32_round wr_subtract_operation _ _ eq_refl SEval).
Qed.
