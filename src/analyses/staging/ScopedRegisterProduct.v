(** * Ordinary SSA realizes the product of exact source carry callbacks.
    Each member has one scalar carry. Its original callback region, induction
    and carry argument are copied into an isolated scoped application. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedSameContext
 execution.BoundedExecution execution.StructuredBodyCorrespondence execution.TerminalValueLoopExecution
 execution.ScopedReadonlyLoopFusion execution.ScopedPairedRegion readonly.ReadonlyPairedCarriedLoops readonly.ReadonlyRegion staging.ReadonlyRegisterProduct staging.ScopedMemberProduct.
Import ListNotations.
Record source_register_member := {
 source_register_induction:nat;source_register_argument:nat;source_register_region:structured_region;
 source_register_seed:runtime_binding;source_register_operand:nat;source_register_result:nat
}.
Definition source_register_runtime_member fuel iw cfg context parent ty member:register_member:=
 {|register_member_seed:=source_register_seed member;
 register_member_body:=ordinary_terminal_loop_body fuel iw cfg context parent(source_register_induction member)
  [source_register_argument member][ty](source_register_region member)|}.
Lemma source_register_callback_readonly : forall fuel iw cfg context parent ty member,
 readonly_regionb(source_register_region member)=true->
 readonly_carried_body(register_member_body(source_register_runtime_member fuel iw cfg context parent ty member)).
Proof.
 intros fuel iw cfg context parent ty member Readonly iv values memory out final Run.
 unfold source_register_runtime_member in Run;cbn[register_member_body]in Run.
 unfold ordinary_terminal_loop_body in Run.
 destruct(bind_runtime_values parent[source_register_induction member;source_register_argument member]
  (ScalarBinding(make_bits iw Index iv)::values))as[local|reason| |reason|reason];
  cbn[bind_execution]in Run;try discriminate.
 eapply readonly_region_memory;[exact Readonly|exact Run].
Qed.
Definition scoped_register_instance ty induction member:scoped_product_member:=
 {|product_arguments:=[source_register_induction member;source_register_argument member];
 product_input_types:=[ScalarType Index;ty];product_operands:=[induction;source_register_operand member];
 product_results:=[source_register_result member];product_result_types:=[ty];
 product_region:=source_register_region member;product_fallback:=[source_register_operand member]|}.
Definition source_register_member_bounded bound member:=
 identities_below bound[source_register_induction member;source_register_argument member]/\
 bounded_structured_regionb bound(source_register_region member)=true/\(bound<=source_register_result member)%nat.
Lemma source_register_callback_result_typed : forall fuel iw cfg context parent ty member iv values memory out final,
 register_member_body(source_register_runtime_member fuel iw cfg context parent ty member)iv values memory=Returned(out,final)->
 runtime_arguments_check iw[ty]out=true.
Proof.
 intros fuel iw cfg context parent ty member iv values memory out final Run.
 unfold source_register_runtime_member in Run;cbn[register_member_body]in Run;unfold ordinary_terminal_loop_body in Run.
 destruct(bind_runtime_values parent[source_register_induction member;source_register_argument member]
  (ScalarBinding(make_bits iw Index iv)::values))as[local|reason| |reason|reason];
  cbn[bind_execution]in Run;try discriminate.
 eapply eval_region_in_context_result_typed;exact Run.
Qed.
Theorem source_register_product_result_typed : forall members fuel iw cfg context parent ty iv values memory out final,
 runtime_arguments_check iw(repeat ty(length members))values=true->
 register_product_body iw ty(map(source_register_runtime_member fuel iw cfg context parent ty)members)iv values memory=Returned(out,final)->
 runtime_arguments_check iw(repeat ty(length members))out=true.
Proof.
 intros[|member[|next rest]]fuel iw cfg context parent ty iv values memory out final Typed Run.
 - cbn[map register_product_body]in Run;injection Run as <- _;exact Typed.
 - eapply source_register_callback_result_typed;exact Run.
 - set(tail_members:=map(source_register_runtime_member fuel iw cfg context parent ty)(next::rest)).
   change(bind_execution(check_typed_region_result(runtime_arguments_check iw[ty])
    (register_member_body(source_register_runtime_member fuel iw cfg context parent ty member)iv(firstn 1 values)memory))
   (fun '(first_values,middle)=>bind_execution(check_typed_region_result(runtime_arguments_check iw(repeat ty(length tail_members)))
    (register_product_body iw ty tail_members iv(skipn 1 values)middle))
    (fun '(second_values,written)=>Returned(first_values++second_values,written)))=Returned(out,final))in Run.
   destruct(check_typed_region_result(runtime_arguments_check iw[ty])
    (register_member_body(source_register_runtime_member fuel iw cfg context parent ty member)iv(firstn 1 values)memory))
    as[[first_values middle]|reason| |reason|reason]eqn:First;cbn[bind_execution]in Run;try discriminate.
   destruct(check_typed_region_result(runtime_arguments_check iw(repeat ty(length tail_members)))
    (register_product_body iw ty tail_members iv(skipn 1 values)middle))
    as[[second_values written]|reason| |reason|reason]eqn:Second;cbn[bind_execution]in Run;try discriminate.
   injection Run as <- <-.
   destruct(checked_carried_result _ _ _ _ First)as[FirstRun FirstTypes].
   destruct(checked_carried_result _ _ _ _ Second)as[SecondRun SecondTypes].
   unfold tail_members in SecondTypes;rewrite length_map in SecondTypes.
   change(runtime_arguments_check iw([ty]++repeat ty(length(next::rest)))(first_values++second_values)=true).
   apply runtime_types_append;assumption.
Qed.
Lemma scoped_register_instances_bounded : forall members bound ty induction,
 Forall(source_register_member_bounded bound)members->
 Forall(scoped_product_member_bounded bound)(map(scoped_register_instance ty induction)members).
Proof.
 intros members bound ty induction Checked;induction Checked;[constructor|].
 constructor;[|exact IHChecked];destruct H as[Ids[Body Result]].
 unfold scoped_product_member_bounded,scoped_register_instance;cbn.
 repeat split;try assumption;constructor;[exact Result|constructor].
Qed.

Lemma scoped_register_result_types : forall members ty induction,
 scoped_product_result_types(map(scoped_register_instance ty induction)members)=repeat ty(length members).
Proof. induction members;intros;cbn[scoped_product_result_types scoped_register_instance flat_map map repeat length product_result_types app];[reflexivity|f_equal;apply IHmembers]. Qed.
Lemma scoped_register_result_ids : forall members ty induction,
 scoped_product_result_ids(map(scoped_register_instance ty induction)members)=map source_register_result members.
Proof. induction members;intros;cbn[scoped_product_result_ids scoped_register_instance flat_map map product_results app];[reflexivity|f_equal;apply IHmembers]. Qed.
Lemma concat_single_register_values : forall(values:list runtime_binding),concat(map(fun value=>[value])values)=values.
Proof. induction values;cbn;[reflexivity|f_equal;exact IHvalues]. Qed.
Theorem source_register_steps_are_actual_scoped_results : forall members inputs outputs fuel bound iw cfg context parent joint ty induction index memory,
 check_execution_context iw context=Returned tt->environments_agree_below bound parent joint->
 Forall(source_register_member_bounded bound)members->
 joint induction=Some(ScalarBinding(make_bits iw Index index))->
 Forall2(fun member value=>joint(source_register_operand member)=Some value)members inputs->
 runtime_arguments_check iw(repeat ty(length members))inputs=true->
 register_member_steps iw ty index memory(map(source_register_runtime_member fuel iw cfg context parent ty)members)inputs outputs->
 Forall2(scoped_product_source_result fuel iw cfg context joint memory)
  (map(scoped_register_instance ty induction)members)(map(fun output=>[output])outputs).
Proof.
 induction members as[|member rest IH];intros[|value values][|out remaining]fuel bound iw cfg context parent joint ty induction index memory
 Context Agree Bounded IndexLookup Inputs Typed Steps;cbn[map register_member_steps]in Steps;try contradiction;[constructor|].
 inversion Bounded as[|head tail Head Tail];subst.
 destruct Head as[Ids[Body Result]].
 inversion Inputs as[|head input tail inputs Value OtherValues];subst.
 destruct Steps as[Step[Out OtherSteps]].
 assert(ValueTyped:runtime_arguments_check iw[ty][value]=true).
 { cbn[length repeat runtime_arguments_check]in Typed|-*;apply Bool.andb_true_iff in Typed as[ValueType _].
   rewrite ValueType;reflexivity. }
 assert(OtherTyped:runtime_arguments_check iw(repeat ty(length rest))values=true).
 { cbn[length repeat runtime_arguments_check]in Typed;apply Bool.andb_true_iff in Typed;tauto. }
 constructor.
 - unfold source_register_runtime_member in Step;cbn[register_member_body]in Step.
   unfold ordinary_terminal_loop_body in Step.
   destruct(bind_runtime_values parent[source_register_induction member;source_register_argument member]
    [ScalarBinding(make_bits iw Index index);value])as[local|reason| |reason|reason]eqn:Bind;
    cbn[bind_execution]in Step;try discriminate.
   destruct(bounded_bind_runtime_values _ _ _ _ _ _ Ids Agree Bind)as[mapped[Mapped MappedAgreement]].
   exists[ScalarBinding(make_bits iw Index index);value],mapped;repeat split.
   + cbn[scoped_register_instance product_operands lookup_bindings];rewrite IndexLookup,Value;reflexivity.
   + apply runtime_index_arguments;exact ValueTyped.
   + exact Mapped.
   + eapply bounded_region_same_context;[exact Context|exact MappedAgreement|exact Body|exact Step].
 - eapply IH;try eassumption.
Qed.

Theorem checked_register_product_constructs_actual_ssa : forall members inputs outputs source_final fuel bound iw cfg context parent joint ty induction index condition memory after,
 check_execution_context iw context=Returned tt->environments_agree_below bound parent joint->
 Forall(source_register_member_bounded bound)members->
 Forall(fun member=>readonly_carried_body(register_member_body member))
  (map(source_register_runtime_member fuel iw cfg context parent ty)members)->
 joint induction=Some(ScalarBinding(make_bits iw Index index))->
 lookup_scalar joint condition=Returned(Bits(Integer W1)1%Z)->
 Forall2(fun member value=>joint(source_register_operand member)=Some value)members inputs->
 runtime_arguments_check iw(repeat ty(length members))inputs=true->
 check_typed_region_result(runtime_arguments_check iw(repeat ty(length members)))
  (register_product_body iw ty(map(source_register_runtime_member fuel iw cfg context parent ty)members)index inputs memory)
   =Returned(outputs,source_final)->
 bind_runtime_values joint(map source_register_result members)outputs=Returned after->
 source_final=memory/\eval_region_in_context(length members+S fuel)iw cfg context YieldExit(repeat ty(length members))
  (scoped_product_region condition(map(scoped_register_instance ty induction)members))joint memory=Returned(outputs,memory).
Proof.
 intros members inputs outputs source_final fuel bound iw cfg context parent joint ty induction index condition memory after
 Context Agree Bounded Readonly IndexLookup Condition Inputs Typed Product Bind.
 assert(MappedLength:length(map(source_register_runtime_member fuel iw cfg context parent ty)members)=length members)by(apply length_map).
 rewrite <-MappedLength in Typed,Product.
 destruct(checked_register_product_has_member_steps _ _ _ _ _ _ _ _ Readonly Typed Product)as[Memory Steps].
 rewrite MappedLength in Typed.
 pose proof(source_register_steps_are_actual_scoped_results members inputs outputs fuel bound iw cfg context parent joint ty induction index memory
  Context Agree Bounded IndexLookup Inputs Typed Steps)as Results.
 split;[exact Memory|].
 rewrite <-(concat_single_register_values outputs).
 rewrite <-scoped_register_result_types with(induction:=induction).
 replace(length members+S fuel)%nat with(length(map(scoped_register_instance ty induction)members)+S fuel)%nat by(rewrite length_map;reflexivity).
 eapply scoped_member_product_actual_execution with(bound:=bound)(parent:=joint)(after:=after).
 - exact Context.
 - intros id Below;reflexivity.
 - intros id value Known;exact Known.
 - exact Condition.
 - apply scoped_register_instances_bounded;exact Bounded.
 - exact Results.
 - rewrite scoped_register_result_ids,concat_single_register_values;exact Bind.
Qed.
