(** Original readonly prefixes consult only their actual load allocations.
    Unrelated owned scratch need not occur in the original memory map. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeBinding RuntimeMemory RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext MemoryEquivalence OperationalMemory AddressBinding.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution prefix.PurePrefix.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
Import ListNotations.

Definition one_allocation_agreement (first second:byte_memory) id := match first id,second id with
 |None,None=>True|Some firstAllocation,Some secondAllocation=>allocation_equiv firstAllocation secondAllocation|_,_=>False end.
Definition prefix_load_allocations_agree instructions(environment:runtime_environment)first second :=
 forall id binding view,In id(readonly_prefix_views instructions)->environment id=Some binding ->
 runtime_view_layout binding=Some view ->one_allocation_agreement first second(view_allocation view).

Lemma admit_descriptor_one_allocation:forall iw cfg first second view,
 one_allocation_agreement first second(view_allocation view)->
 admit_descriptor iw cfg first view=admit_descriptor iw cfg second view.
Proof.
 intros iw cfg first second view Agree;unfold one_allocation_agreement in Agree;unfold admit_descriptor.
 destruct(descriptor_shape_check iw view);[|reflexivity].
 destruct(first(view_allocation view))as[left|],(second(view_allocation view))as[right|];try contradiction;[|reflexivity].
 destruct Agree as[Headers Cells].
 destruct(allocation_header_checks cfg {|context_block:=0;context_thread:=0|} ReadAccess 0 Store8 left right Headers)as[Valid Rest].
 rewrite Valid,(descriptor_allocation_header_check iw left right view Headers);reflexivity.
Qed.
Lemma byte_load_one_allocation:forall iw cfg context first second id offset width,
 one_allocation_agreement first second id ->eval_byte_load iw cfg context first id offset width=eval_byte_load iw cfg context second id offset width.
Proof.
 intros iw cfg context first second id offset width Agree;unfold one_allocation_agreement in Agree;unfold eval_byte_load.
 destruct(first id)as[left|],(second id)as[right|];try contradiction;[|reflexivity].
 destruct Agree as[Headers Cells];destruct(allocation_header_checks cfg context ReadAccess offset width left right Headers)as[Valid Access].
 rewrite Valid,Access;destruct(allocation_validb cfg right);[|reflexivity].
 destruct(byte_access_check cfg context ReadAccess right offset width);[|reflexivity].
 rewrite(read_bytes_extensional(storage_bytes width)(allocation_cells left)(allocation_cells right)offset
 ltac:(intros address Range;apply Cells));reflexivity.
Qed.
Lemma memref_load_one_allocation:forall iw cfg context first second view args,
 one_allocation_agreement first second(view_allocation view)->
 eval_memref_load iw cfg context first view args=eval_memref_load iw cfg context second view args.
Proof.
 intros iw cfg context first second view args Agree;unfold eval_memref_load.
 rewrite(admit_descriptor_one_allocation _ _ _ _ _ Agree).
 destruct(admit_descriptor iw cfg second view)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct(resolve_memref_access iw view args);cbn[bind_execution];try reflexivity.
 apply byte_load_one_allocation;exact Agree.
Qed.
Lemma runtime_load_one_allocation:forall iw cfg context first second binding args,
 (forall view,runtime_view_layout binding=Some view ->one_allocation_agreement first second(view_allocation view))->
 eval_runtime_memref_load iw cfg context first binding args=eval_runtime_memref_load iw cfg context second binding args.
Proof.
 intros iw cfg context first second binding args Agree;rewrite !runtime_load_erasure_equation.
 destruct(runtime_view_check binding);[|reflexivity].
 destruct(runtime_view_layout binding)as[view|]eqn:Layout;[|reflexivity].
 rewrite(memref_load_one_allocation _ _ _ _ _ _ _ (Agree view eq_refl));reflexivity.
Qed.

Lemma readonly_one_allocation_instruction:forall instruction iw cfg context fuel run env first second local final,
 readonly_prefix_primitiveb instruction=true ->prefix_load_allocations_agree[instruction]env first second ->
 eval_instruction_in_context iw cfg context fuel run instruction env first=Returned(local,final)->
 final=first /\eval_instruction_in_context iw cfg context fuel run instruction env second=Returned(local,second).
Proof.
 intros instruction iw cfg context fuel run env first second local final Primitive Allocations Execute.
 destruct instruction;try(cbn[readonly_prefix_primitiveb]in Primitive;discriminate).
 - rewrite(pure_instruction_memory_independent iw cfg context fuel run(ScalarInstruction result operation operands)env first eq_refl)in Execute.
   rewrite(pure_instruction_memory_independent iw cfg context fuel run(ScalarInstruction result operation operands)env second eq_refl).
   destruct(eval_pure_instruction iw context(ScalarInstruction result operation operands)env);cbn[bind_execution]in Execute|-*;try discriminate.
   inversion Execute;subst;auto.
 - unfold eval_instruction_in_context in Execute|-*.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(lookup_runtime_view env view)as[binding|reason| |reason|reason]eqn:Known;
   cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(lookup_scalars env indices)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   assert(Parent:env view=Some binding).
   { unfold lookup_runtime_view in Known;destruct(env view)as[value|]eqn:Value;[|discriminate].
     destruct value;try discriminate;inversion Known;subst;reflexivity. }
   rewrite <-(runtime_load_one_allocation iw cfg(execution_access_context context)first second binding args
   ltac:(intros layout Layout;apply(Allocations view binding layout);[cbn;auto|exact Parent|exact Layout])).
   destruct(eval_runtime_memref_load iw cfg(execution_access_context context)first binding args);
   cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result value)eqn:Bind;cbn[bind_execution]in Execute|-*;try discriminate.
   inversion Execute;subst;auto.
 - unfold eval_instruction_in_context in Execute|-*.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(lookup_bindings env operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(FloatingOps.eval_floating_in(config_hardware cfg)iw operation args)as[value|reason| |reason|reason];
   cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh env result value)eqn:Bind;cbn[bind_execution]in Execute|-*;try discriminate.
   inversion Execute;subst;auto.
Qed.

Theorem readonly_prefix_allocation_transport_core:forall instructions fuel iw cfg context env first second remaining local final,
 forallb readonly_prefix_primitiveb instructions=true ->
 (forall id,In id(readonly_prefix_views instructions)->~In id(readonly_prefix_results instructions))->
 prefix_load_allocations_agree instructions env first second ->
 eval_instruction_prefix fuel iw cfg context instructions env first=Returned(remaining,(local,final))->
 final=first /\eval_instruction_prefix fuel iw cfg context instructions env second=Returned(remaining,(local,second)).
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context env first second remaining local final Supported Separate Allocations Execute.
 - cbn[eval_instruction_prefix]in Execute|-*;inversion Execute;subst;auto.
 - cbn[forallb]in Supported;apply Bool.andb_true_iff in Supported as[Head Tail].
   cbn[eval_instruction_prefix]in Execute|-*.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct fuel as[|rest];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env first)
   as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   assert(HeadAllocations:prefix_load_allocations_agree[instruction]env first second).
   { intros id binding view Member Known Layout;apply(Allocations id binding view);[|exact Known|exact Layout].
     unfold readonly_prefix_views in *;cbn in *;apply in_or_app;left;apply in_app_or in Member as[Member|Member];[exact Member|contradiction]. }
   destruct(readonly_one_allocation_instruction _ _ _ _ _ _ _ _ _ _ _ Head HeadAllocations Step)as[State Mapped];subst state.
   assert(TailSeparate:forall id,In id(readonly_prefix_views following)->~In id(readonly_prefix_results following)).
   { intros id Member Changed;apply(Separate id);unfold readonly_prefix_views,readonly_prefix_results;cbn;
     apply in_or_app;right;assumption. }
   assert(TailAllocations:prefix_load_allocations_agree following next first second).
   { intros id binding view Member Known Layout;apply(Allocations id binding view);[unfold readonly_prefix_views;cbn;apply in_or_app;right;exact Member| |exact Layout].
     rewrite(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Step id)in Known;[exact Known|].
     rewrite(readonly_primitive_result_ids _ Head);intro Changed;apply(Separate id).
     - unfold readonly_prefix_views;cbn;apply in_or_app;right;exact Member.
     - unfold readonly_prefix_results;cbn;apply in_or_app;left;exact Changed. }
   destruct(IH _ _ _ _ _ _ _ _ _ _ Tail TailSeparate TailAllocations Execute)as[Frame Replayed].
   rewrite Mapped;cbn[bind_execution];auto.
Qed.

Theorem checked_readonly_prefix_allocation_transport:forall instructions fuel iw cfg context env first second remaining local final,
 readonly_prefix_checkb instructions=true ->prefix_load_allocations_agree instructions env first second ->
 eval_instruction_prefix fuel iw cfg context instructions env first=Returned(remaining,(local,final))->
 final=first /\eval_instruction_prefix fuel iw cfg context instructions env second=Returned(remaining,(local,second)).
Proof.
 intros instructions fuel iw cfg context env first second remaining local final Checked Allocations Execute.
 destruct(readonly_prefix_checkb_sound _ Checked)as[Supported[Distinct Separate]].
 eapply readonly_prefix_allocation_transport_core;eassumption.
Qed.
