(** Common-loop result readback and real scoped publication. Result captures
    preserve every original binding and restore the saved outer environment. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence
 execution.TerminalValueLoopExecution execution.ScopedRegionApplication tiling.TiledRuntimeCallbacks
 staging.DenseOutputSource staging.RegisterProductRegion.
Import ListNotations.

Lemma mapped_runtime_bindings_readback {A} : forall members(f:A->nat)environment values,
 lookup_bindings environment(map f members)=Returned values->
 Forall2(fun member value=>environment(f member)=Some value)members values.
Proof.
 induction members as[|member members IH];intros f environment values Read;cbn[map lookup_bindings]in Read.
 - injection Read as <-;constructor.
 - destruct(environment(f member))as[value|]eqn:Head;[|discriminate].
   destruct(lookup_bindings environment(map f members))as[tail|reason| |reason|reason]eqn:Tail;
   cbn[bind_execution]in Read;try discriminate.
   injection Read as <-;constructor;[exact Head|apply IH;exact Tail].
Qed.
Lemma typed_repeated_values_are_singleton_typed : forall count iw ty values,
 runtime_arguments_check iw(repeat ty count)values=true->
 Forall(fun value=>runtime_arguments_check iw[ty][value]=true)values.
Proof.
 induction count as[|count IH];intros iw ty[|value values]Typed;cbn[repeat runtime_arguments_check]in Typed;
 try discriminate;[constructor|].
 apply Bool.andb_true_iff in Typed as[Head Tail].
 constructor;[cbn[runtime_arguments_check];rewrite Head;reflexivity|apply IH;exact Tail].
Qed.

Theorem actual_common_result_environment : forall base geometry environment outputs after bound,
 bound=product_source_bound base geometry->
 bind_runtime_values environment(map(product_final_result base geometry)(seq 0(product_member_count geometry)))outputs=Returned after->
 environments_agree_below bound environment after/\
 Forall2(fun member value=>after(product_final_result base geometry member)=Some value)
  (seq 0(product_member_count geometry))outputs.
Proof.
 intros base geometry environment outputs after bound Bound Bind;subst bound;split.
 - eapply fresh_runtime_values_preserve_below;[|exact Bind].
   apply Forall_forall;intros id Member;apply in_map_iff in Member as[index[<- Member]].
   unfold product_final_result;lia.
 - apply mapped_runtime_bindings_readback;eapply successful_runtime_results_readback;exact Bind.
Qed.

Theorem actual_captured_product_publication : forall base geometry description member fuel iw cfg context root common captured value memory final,
 check_execution_context iw context=Returned tt->
 environments_agree_below(product_source_bound base geometry)root common->
 (dense_inner_result(dense_output_inner description)<product_source_bound base geometry)%nat->
 bounded_structured_regionb(product_source_bound base geometry)(product_member_store_body base geometry description member)=true->
 bind_runtime_values root[dense_inner_result(dense_output_inner description)][value]=Returned captured->
 lookup_scalar common(base+2)%nat=Returned(Bits(Integer W1)1%Z)->
 common(product_final_result base geometry member)=Some value->
 runtime_arguments_check iw[FloatingType Binary32][value]=true->
 eval_region_in_context fuel iw cfg context YieldExit[](product_member_store_body base geometry description member)captured memory=Returned([],final)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
  (product_member_store base geometry description member)common memory=Returned(common,final).
Proof.
 intros base geometry description member fuel iw cfg context root common captured value memory final
 Context Agree ResultBound Body Capture Condition Value Typed Execute.
 unfold product_member_store.
 eapply scoped_original_instruction_application with(bound:=product_source_bound base geometry)(source_parent:=root)
  (source_local:=captured)(values:=[value])(source_result:=[]);try eassumption;try reflexivity.
 - constructor;[exact ResultBound|constructor].
 - cbn[lookup_bindings];rewrite Value;reflexivity.
Qed.
