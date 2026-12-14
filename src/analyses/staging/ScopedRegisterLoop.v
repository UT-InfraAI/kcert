(** * Actual common-K SSA callbacks implement the independent carry product.
    All new carry/result identities are checked for scope and freshness.
    The theorem preserves complete arbitrary memory and the source callbacks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.ScopedPairedRegion execution.ScopedReadonlyLoopFusion
 execution.TerminalValueLoopExecution execution.RuntimeResultReadFrames execution.StructuredBindingFrame execution.StructuredFuelMonotonicity
 readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPairedCarriedLoops
 staging.ReadonlyRegisterProduct staging.ScopedMemberProduct staging.ScopedRegisterProduct tiling.TiledRuntimeCallbacks.
Import ListNotations.
Lemma source_register_operand_readback : forall members env values,
 lookup_bindings env(map source_register_operand members)=Returned values->
 Forall2(fun member value=>env(source_register_operand member)=Some value)members values.
Proof.
 induction members as[|member rest IH];intros env values Lookup;cbn[map lookup_bindings]in Lookup.
 - injection Lookup as <-;constructor.
 - destruct(env(source_register_operand member))as[value|]eqn:Head;[|discriminate].
   destruct(lookup_bindings env(map source_register_operand rest))as[remaining|reason| |reason|reason]eqn:Tail;
   cbn[bind_execution]in Lookup;try discriminate.
   injection Lookup as <-;constructor;[exact Head|apply IH;exact Tail].
Qed.

Theorem actual_common_register_step : forall members inputs outputs source_final source_fuel target_fuel bound iw cfg context
 source_parent candidate_parent ty induction condition index memory,
 check_execution_context iw context=Returned tt->environments_agree_below bound source_parent candidate_parent->
 Forall(source_register_member_bounded bound)members->
 Forall(fun member=>readonly_carried_body(register_member_body member))
  (map(source_register_runtime_member source_fuel iw cfg context source_parent ty)members)->
 NoDup(induction::map source_register_operand members)->
 Forall(fun id=>(bound<=id)%nat)(induction::map source_register_operand members)->
 (forall id,In id(induction::map source_register_operand members)->candidate_parent id=None)->
 NoDup(map source_register_result members)->
 (forall id,In id(map source_register_result members)->candidate_parent id=None)->
 (forall id,In id(map source_register_result members)->~In id(induction::map source_register_operand members))->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1%Z)->
 (length members+S source_fuel<=target_fuel)%nat->
 runtime_arguments_check iw(repeat ty(length members))inputs=true->
 check_typed_region_result(runtime_arguments_check iw(repeat ty(length members)))
  (register_product_body iw ty(map(source_register_runtime_member source_fuel iw cfg context source_parent ty)members)index inputs memory)
   =Returned(outputs,source_final)->
 source_final=memory/\
 ordinary_terminal_loop_body target_fuel iw cfg context candidate_parent induction(map source_register_operand members)
  (repeat ty(length members))(scoped_product_region condition(map(scoped_register_instance ty induction)members))
  index inputs memory=Returned(outputs,memory).
Proof.
 intros members inputs outputs source_final source_fuel target_fuel bound iw cfg context source_parent candidate_parent ty induction condition index memory
 Context Agree Bounded Readonly Unique Above Fresh ResultsUnique ResultsFresh ResultsSeparate Condition Fuel Typed Product.
 assert(InputLength:length inputs=length members)by(pose proof(runtime_arguments_length _ _ _ Typed);rewrite repeat_length in H;lia).
 destruct(runtime_fresh_results_complete(induction::map source_register_operand members)candidate_parent
  (ScalarBinding(make_bits iw Index index)::inputs)Unique Fresh ltac:(cbn[length];rewrite length_map;lia))as[joint Joint].
 assert(JointAgree:environments_agree_below bound source_parent joint).
 { eapply environments_agree_below_trans;[exact Agree|].
   eapply fresh_runtime_values_preserve_below;[exact Above|exact Joint]. }
 assert(WholeReadback:lookup_bindings joint(induction::map source_register_operand members)=
  Returned(ScalarBinding(make_bits iw Index index)::inputs))by(eapply successful_runtime_results_readback;exact Joint).
 assert(Inputs:Forall2(fun member value=>joint(source_register_operand member)=Some value)members inputs).
 { apply source_register_operand_readback.
   destruct(lookup_bindings_partition[induction](map source_register_operand members)joint
    [ScalarBinding(make_bits iw Index index)]inputs eq_refl WholeReadback)as[Head Tail];exact Tail. }
 assert(JointCondition:lookup_scalar joint condition=Returned(Bits(Integer W1)1%Z)).
 { unfold lookup_scalar in Condition|-*.
   destruct(candidate_parent condition)as[value|]eqn:Known;[|discriminate].
   rewrite(bind_runtime_values_preserves_existing _ _ _ _ Joint _ _ Known);exact Condition. }
 assert(OutputTypes:runtime_arguments_check iw(repeat ty(length members))outputs=true)
  by(eapply check_runtime_region_result_typed;exact Product).
 assert(OutputLength:length(map source_register_result members)=length outputs)
  by(rewrite length_map;pose proof(runtime_arguments_length _ _ _ OutputTypes);rewrite repeat_length in H;lia).
 destruct(runtime_fresh_results_complete(map source_register_result members)joint outputs ResultsUnique
  ltac:(intros id Member;rewrite(bind_runtime_values_outside_ids _ _ _ _ Joint id(ResultsSeparate id Member));apply ResultsFresh;exact Member)
  OutputLength)as[after After].
 destruct(checked_register_product_constructs_actual_ssa members inputs outputs source_final source_fuel bound iw cfg context
  source_parent joint ty induction index condition memory after Context JointAgree Bounded Readonly
  (bind_runtime_head_lookup _ _ _ _ _ _ Joint)JointCondition Inputs Typed Product After)as[Memory Execute].
 split;[exact Memory|].
 unfold ordinary_terminal_loop_body;rewrite Joint;cbn[bind_execution].
 eapply region_complete_more_fuel;[exact Fuel|exact Execute].
Qed.

(** The outer K controller uses the same lower/upper/step scalar values as the
    source product. The actual nested SSA body may use a larger finite budget;
    no K point is inserted, deleted or permuted. *)
Theorem actual_common_register_loop : forall members inputs outputs source_final source_fuel source_loop_fuel target_fuel bound iw cfg context
 source_parent candidate_parent ty induction condition lower upper stride memory,
 check_execution_context iw context=Returned tt->environments_agree_below bound source_parent candidate_parent->
 Forall(source_register_member_bounded bound)members->
 Forall(fun member=>readonly_carried_body(register_member_body member))
  (map(source_register_runtime_member source_fuel iw cfg context source_parent ty)members)->
 NoDup(induction::map source_register_operand members)->
 Forall(fun id=>(bound<=id)%nat)(induction::map source_register_operand members)->
 (forall id,In id(induction::map source_register_operand members)->candidate_parent id=None)->
 NoDup(map source_register_result members)->
 (forall id,In id(map source_register_result members)->candidate_parent id=None)->
 (forall id,In id(map source_register_result members)->~In id(induction::map source_register_operand members))->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1%Z)->
 (length members+S source_fuel<=target_fuel)%nat->(source_loop_fuel<=target_fuel)%nat->
 eval_runtime_for source_loop_fuel iw(repeat ty(length members))
  (register_product_body iw ty(map(source_register_runtime_member source_fuel iw cfg context source_parent ty)members))
  lower upper stride inputs memory=Returned(outputs,source_final)->
 source_final=memory/\eval_runtime_for target_fuel iw(repeat ty(length members))
  (ordinary_terminal_loop_body target_fuel iw cfg context candidate_parent induction(map source_register_operand members)
   (repeat ty(length members))(scoped_product_region condition(map(scoped_register_instance ty induction)members)))
  lower upper stride inputs memory=Returned(outputs,memory).
Proof.
 intros members inputs outputs source_final source_fuel source_loop_fuel target_fuel bound iw cfg context source_parent candidate_parent ty induction condition
 lower upper stride memory Context Agree Bounded Readonly Unique Above Fresh ResultsUnique ResultsFresh ResultsSeparate Condition BodyFuel LoopFuel Source.
 assert(Memory:source_final=memory).
 { eapply readonly_runtime_for_frames_memory;[apply register_product_readonly;exact Readonly|exact Source]. }
 subst source_final;split;[reflexivity|].
 eapply typed_for_evaluation_checked_transport;[exact LoopFuel| |exact Source].
 intros index values current next written Typed Execute.
 assert(OutTyped:runtime_arguments_check iw(repeat ty(length members))next=true)
  by(eapply source_register_product_result_typed;[exact Typed|exact Execute]).
 assert(Checked:check_typed_region_result(runtime_arguments_check iw(repeat ty(length members)))
  (register_product_body iw ty(map(source_register_runtime_member source_fuel iw cfg context source_parent ty)members)index values current)
   =Returned(next,written)).
 { rewrite Execute;cbn[check_typed_region_result bind_execution];rewrite OutTyped;reflexivity. }
 destruct(actual_common_register_step members values next written source_fuel target_fuel bound iw cfg context source_parent candidate_parent ty induction condition
  index current Context Agree Bounded Readonly Unique Above Fresh ResultsUnique ResultsFresh ResultsSeparate Condition BodyFuel Typed Checked)as[Written Step].
 subst written;exact Step.
Qed.
