(** A finite readonly fragment keeps its load views in the parent environment.
    Nested loop and branch results cannot replace those view bindings. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeTypes RuntimeMemory
 RuntimeStructured StructuredIR StaticStructured Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryFraming LaunchContext ThreadStep.
From Kcert.Analyses Require Import readonly.ReadonlyRegion readonly.ReadonlyPairedCarriedLoops readonly.ReadonlyAllocationLocalTransport readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import readonly.ReadonlyCarriedTransport.
Import ListNotations.

Definition fixed_view_ids_separateb views ids:=
 forallb(fun id=>negb(existsb(Nat.eqb id)views))ids.
Fixpoint fixed_views_regionb views body:=match body with
 |RegionEnd _ _=>true
 |RegionDo instruction following=>
 (match instruction with
 |ScalarInstruction result _ _|FloatingInstruction result _ _=>fixed_view_ids_separateb views[result]
 |LoadInstruction result view _=>existsb(Nat.eqb view)views&&fixed_view_ids_separateb views[result]
 |ForInstruction _ _ _ induction arguments _ results _ nested=>
 fixed_view_ids_separateb views(results++induction::arguments)&&fixed_views_regionb views nested
 |IfInstruction _ results _ yes no=>fixed_view_ids_separateb views results&&
 fixed_views_regionb views yes&&fixed_views_regionb views no
 |_=>false end)&&fixed_views_regionb views following end.
Definition fixed_views_instructionb views instruction:=
 fixed_views_regionb views(RegionDo instruction(RegionEnd YieldExit[])).
Definition fixed_views_memory_agree views(environment:runtime_environment)first second:=
 forall id binding view,In id views->environment id=Some binding->runtime_view_layout binding=Some view->
 one_allocation_agreement first second(view_allocation view).

Lemma fixed_view_ids_separateb_sound:forall views ids,
 fixed_view_ids_separateb views ids=true->forall id,In id ids->~In id views.
Proof.
 intros views ids Checked id Member;unfold fixed_view_ids_separateb in Checked.
 apply forallb_forall with(x:=id)in Checked;[|exact Member].
 apply Bool.negb_true_iff in Checked;intro Inside.
 assert(existsb(Nat.eqb id)views=true)by(apply existsb_exists;exists id;split;[exact Inside|apply Nat.eqb_refl]);congruence.
Qed.

Lemma fixed_views_head:forall views instruction following,
 fixed_views_regionb views(RegionDo instruction following)=true->
 fixed_views_instructionb views instruction=true/\fixed_views_regionb views following=true.
Proof.
 intros views instruction following Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 split;[destruct instruction;cbn[fixed_views_instructionb fixed_views_regionb];rewrite ?Bool.andb_true_r;exact Head|exact Tail].
Qed.

Lemma fixed_views_instruction_results:forall views instruction,
 fixed_views_instructionb views instruction=true->
 fixed_view_ids_separateb views(instruction_result_ids instruction)=true.
Proof.
 intros views instruction Checked;destruct instruction;cbn[fixed_views_instructionb fixed_views_regionb instruction_result_ids]in Checked|-*;
 try discriminate;repeat rewrite Bool.andb_true_r in Checked;try exact Checked.
 - apply Bool.andb_true_iff in Checked as[_ Separate];exact Separate.
 - repeat rewrite Bool.andb_true_iff in Checked;tauto.
 - repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[Separate Body].
   unfold fixed_view_ids_separateb in Separate|-*;rewrite forallb_app in Separate;apply Bool.andb_true_iff in Separate;tauto.
Qed.

Lemma fixed_views_binding_transport:forall views ids values environment local first second,
 fixed_view_ids_separateb views ids=true->bind_runtime_values environment ids values=Returned local->
 fixed_views_memory_agree views environment first second->fixed_views_memory_agree views local first second.
Proof.
 intros views ids values environment local first second Separate Bind Agree id binding view Member Known Layout.
 apply(Agree id binding view Member);[|exact Layout].
 rewrite <-(bind_runtime_values_outside_ids _ _ _ _ Bind id);[exact Known|].
 intro Inside;exact(fixed_view_ids_separateb_sound _ _ Separate id Inside Member).
Qed.

Lemma fixed_views_instruction_frame:forall views instruction iw cfg context fuel run environment first second local final,
 fixed_views_instructionb views instruction=true->fixed_views_memory_agree views environment first second->
 eval_instruction_in_context iw cfg context fuel run instruction environment first=Returned(local,final)->
 fixed_views_memory_agree views local first second.
Proof.
 intros views instruction iw cfg context fuel run environment first second local final Checked Agree Execute id binding view Member Known Layout.
 apply(Agree id binding view Member);[|exact Layout].
 rewrite <-(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Execute id);[exact Known|].
 intro Inside;exact(fixed_view_ids_separateb_sound _ _ (fixed_views_instruction_results _ _ Checked)id Inside Member).
Qed.

Lemma fixed_views_primitive_transport:forall views instruction iw cfg context fuel run environment first second local final,
 fixed_views_instructionb views instruction=true->primitive_instruction instruction=true->
 fixed_views_memory_agree views environment first second->
 eval_instruction_in_context iw cfg context fuel run instruction environment first=Returned(local,final)->
 final=first/\eval_instruction_in_context iw cfg context fuel run instruction environment second=Returned(local,second).
Proof.
 intros views instruction iw cfg context fuel run environment first second local final Checked Primitive Agree Execute.
 assert(Readonly:readonly_prefix_primitiveb instruction=true).
 { destruct instruction;cbn[fixed_views_instructionb fixed_views_regionb]in Checked;cbn[primitive_instruction]in Primitive;
   try discriminate;reflexivity. }
 eapply readonly_one_allocation_instruction;[exact Readonly| |exact Execute].
 intros id binding view Member Known Layout.
 destruct instruction;cbn[readonly_prefix_views readonly_prefix_load_views flat_map]in Member;try contradiction.
 destruct Member as[Same|Empty];[subst id|contradiction].
 cbn[fixed_views_instructionb fixed_views_regionb]in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 assert(existsb(Nat.eqb view0)views=true)by tauto.
 apply existsb_exists in H as[key[Inside Equal]];apply Nat.eqb_eq in Equal;subst key.
 exact(Agree view0 binding view Inside Known Layout).
Qed.

Lemma fixed_views_memory_agree_refl:forall views environment memory,
 fixed_views_memory_agree views environment memory memory.
Proof.
 intros views environment memory id binding view Member Known Layout.
 unfold one_allocation_agreement;destruct(memory(view_allocation view));[apply allocation_equiv_refl|exact I].
Qed.

Theorem fixed_views_instruction_transport:forall views instruction iw cfg context fuel run environment first second local final,
 fixed_views_instructionb views instruction=true->fixed_views_memory_agree views environment first second->
 (forall expected types body env source target values state,
 fixed_views_regionb views body=true->fixed_views_memory_agree views env source target->
 run expected types body env source=Returned(values,state)->
 state=source/\run expected types body env target=Returned(values,target))->
 eval_instruction_in_context iw cfg context fuel run instruction environment first=Returned(local,final)->
 final=first/\eval_instruction_in_context iw cfg context fuel run instruction environment second=Returned(local,second).
Proof.
 intros views instruction iw cfg context fuel run environment first second local final Checked Agree Nested Execute.
 destruct(primitive_instruction instruction)eqn:Primitive.
 - eapply fixed_views_primitive_transport;eassumption.
 - destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate.
   all:unfold eval_instruction_in_context in Execute|-*.
   all:destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;
   cbn[bind_execution]in Execute|-*;try discriminate.
   + cbn[fixed_views_instructionb fixed_views_regionb]in Checked.
     repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Separate Yes]No]_].
     destruct(lookup_scalar environment condition)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
     unfold eval_runtime_if,eval_typed_if in Execute|-*.
     destruct(scalar_arguments_check iw[Integer W1][value]);[|discriminate].
     destruct value as[ty bits|ty];[|discriminate].
     destruct(bits=?0)%Z.
     all:unfold bind_instruction_results,check_runtime_region_result,check_typed_region_result in Execute|-*.
     all:destruct(run YieldExit types _)as[[values state]|reason| |reason|reason]eqn:Run;
       cbn[bind_execution]in Execute;try discriminate.
     all:destruct(runtime_arguments_check iw types values)eqn:Types;cbn[bind_execution]in Execute;[|discriminate].
     all:destruct(bind_runtime_values environment results values)as[after|reason| |reason|reason]eqn:Bind;
       cbn[bind_execution]in Execute;try discriminate.
     all:injection Execute as Local Final;subst local final.
     all:match type of Run with
     |?runner YieldExit ?ts ?branch ?env ?before=Returned(?vs,?mem)=>
     destruct(Nested YieldExit types branch environment first second values state ltac:(assumption)Agree Run)as[State Other]end.
     all:subst state;rewrite Other;cbn[bind_execution];rewrite Types;cbn[bind_execution];rewrite Bind;auto.
   + cbn[fixed_views_instructionb fixed_views_regionb]in Checked.
     repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[Separate Body]_].
     assert(Arguments:fixed_view_ids_separateb views(induction::arguments)=true).
     { unfold fixed_view_ids_separateb in Separate|-*;rewrite forallb_app in Separate;apply Bool.andb_true_iff in Separate;tauto. }
     destruct(lookup_scalar environment lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
     destruct(lookup_scalar environment upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
     destruct(lookup_scalar environment step)as[stride|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
     destruct(lookup_bindings environment initial)as[initial_values|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
     destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
     unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Execute|-*.
     destruct(scalar_arguments_check iw[Index;Index;Index][lo;hi;stride]&&runtime_arguments_check iw types initial_values);[|discriminate].
     destruct lo,hi,stride;try discriminate.
     destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
     set(body_runner:=fun iv carried memory=>
       bind_execution(bind_runtime_values environment(induction::arguments)
       (ScalarBinding(make_bits iw Index iv)::carried))
       (fun env=>run YieldExit types body env memory)).
     assert(Readonly:readonly_carried_body body_runner).
     { intros iv carried memory values state Run;unfold body_runner in Run.
       destruct(bind_runtime_values environment(induction::arguments)(ScalarBinding(make_bits iw Index iv)::carried))
       as[env|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run;try discriminate.
       exact(proj1(Nested YieldExit types body env memory memory values state Body
       (fixed_views_memory_agree_refl views env memory)Run)). }
     assert(Transport:carried_memory_transport(fixed_views_memory_agree views environment)body_runner).
     { intros iv carried source target values state Frame Run;unfold body_runner in Run|-*.
       destruct(bind_runtime_values environment(induction::arguments)(ScalarBinding(make_bits iw Index iv)::carried))
       as[env|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run|-*;try discriminate.
       exact(proj2(Nested YieldExit types body env source target values state Body
       (fixed_views_binding_transport _ _ _ _ _ _ _ Arguments Bind Frame)Run)). }
     change(bind_execution(run_typed_for fuel iw(runtime_arguments_check iw types)body_runner
       (signed_bits iw Index bits)(signed_bits iw Index bits0)(signed_bits iw Index bits1)initial_values first)
       (fun '(values,state)=>bind_execution(bind_runtime_values environment results values)
       (fun next=>Returned(next,state)))=Returned(local,final))in Execute.
     destruct(run_typed_for fuel iw(runtime_arguments_check iw types)body_runner
       (signed_bits iw Index bits)(signed_bits iw Index bits0)(signed_bits iw Index bits1)initial_values first)
       as[[values state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Execute;try discriminate.
     destruct(bind_runtime_values environment results values)as[after|reason| |reason|reason]eqn:Bind;
       cbn[bind_execution]in Execute;try discriminate.
     injection Execute as Local Final;subst local final.
     destruct(readonly_carried_run_transport _ _ _ _ _ _ _ _ _ _ _ _ _ Readonly Transport Agree Run)as[State Other].
     subst state;split;[reflexivity|].
     change(bind_execution(run_typed_for fuel iw(runtime_arguments_check iw types)body_runner
       (signed_bits iw Index bits)(signed_bits iw Index bits0)(signed_bits iw Index bits1)initial_values second)
       (fun '(values,state)=>bind_execution(bind_runtime_values environment results values)
       (fun next=>Returned(next,state)))=Returned(after,second)).
     rewrite Other;cbn[bind_execution];rewrite Bind;reflexivity.
Qed.

Theorem checked_fixed_views_region_transport:forall fuel views iw cfg context expected types body environment first second values final,
 fixed_views_regionb views body=true->fixed_views_memory_agree views environment first second->
 eval_region_in_context fuel iw cfg context expected types body environment first=Returned(values,final)->
 final=first/\eval_region_in_context fuel iw cfg context expected types body environment second=Returned(values,second).
Proof.
 induction fuel as[|fuel IH];intros views iw cfg context expected types body environment first second values final Checked Agree Execute;
 cbn[eval_region_in_context]in Execute|-*;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;
 cbn[bind_execution]in Execute|-*;try discriminate.
 destruct body as[kind ids|instruction following].
 - destruct(exit_eqb kind expected);[|discriminate].
   destruct(lookup_bindings environment ids)as[bindings|reason| |reason|reason];
   unfold check_runtime_region_result,check_typed_region_result in Execute|-*;cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(runtime_arguments_check iw types bindings);[|discriminate].
   injection Execute as Values Final;subst;auto.
 - destruct(fixed_views_head _ _ _ Checked)as[Head Tail].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction environment first)
   as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   destruct(fixed_views_instruction_transport _ _ _ _ _ _ _ _ _ _ _ _ Head Agree
    ltac:(intros;eapply IH;eassumption)Step)as[State Other];subst state.
   change(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
    instruction environment second=Returned(local,second))in Other.
   rewrite Other;cbn[bind_execution].
   eapply IH;[exact Tail|eapply fixed_views_instruction_frame;eassumption|exact Execute].
Qed.

Definition fixed_views_carried_body fuel iw cfg context environment induction arguments types body:runtime_loop_body:=
 fun iv carried memory=>bind_execution
 (bind_runtime_values environment(induction::arguments)(ScalarBinding(make_bits iw Index iv)::carried))
 (fun local=>eval_region_in_context fuel iw cfg context YieldExit types body local memory).

Theorem checked_fixed_views_carried_readonly:forall fuel views iw cfg context environment induction arguments types body,
 fixed_views_regionb views body=true->readonly_carried_body
 (fixed_views_carried_body fuel iw cfg context environment induction arguments types body).
Proof.
 intros fuel views iw cfg context environment induction arguments types body Checked iv carried memory values final Execute.
 unfold fixed_views_carried_body in Execute.
 destruct(bind_runtime_values environment(induction::arguments)(ScalarBinding(make_bits iw Index iv)::carried))
 as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 exact(proj1(checked_fixed_views_region_transport fuel views iw cfg context YieldExit types body local memory memory values final Checked
 (fixed_views_memory_agree_refl views local memory)Execute)).
Qed.

Theorem checked_fixed_views_carried_transport:forall fuel views iw cfg context environment induction arguments types body,
 fixed_views_regionb views body=true->fixed_view_ids_separateb views(induction::arguments)=true->
 carried_memory_transport(fixed_views_memory_agree views environment)
 (fixed_views_carried_body fuel iw cfg context environment induction arguments types body).
Proof.
 intros fuel views iw cfg context environment induction arguments types body Checked Separate iv carried first second values final Frame Execute.
 unfold fixed_views_carried_body in Execute|-*.
 destruct(bind_runtime_values environment(induction::arguments)(ScalarBinding(make_bits iw Index iv)::carried))
 as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute|-*;try discriminate.
 exact(proj2(checked_fixed_views_region_transport fuel views iw cfg context YieldExit types body local first second values final
 Checked(fixed_views_binding_transport _ _ _ _ _ _ _ Separate Bind Frame)Execute)).
Qed.


Definition fixed_views_store_separateb views(environment:runtime_environment)stored:=
 match runtime_view_layout stored with
 |None=>false
 |Some destination=>forallb(fun id=>match environment id with
 |None=>false
 |Some binding=>match runtime_view_layout binding with
 |None=>false|Some source=>negb(Nat.eqb(view_allocation source)(view_allocation destination))end end)views end.

Theorem checked_store_preserves_fixed_views:forall views environment iw cfg owner memory stored args value final,
 fixed_views_store_separateb views environment stored=true->
 eval_runtime_memref_store iw cfg owner memory stored args value=Returned final->
 fixed_views_memory_agree views environment final memory.
Proof.
 intros views environment iw cfg owner memory stored args value final Checked Store.
 rewrite runtime_store_erasure_equation in Store.
 destruct(runtime_view_check stored);[|discriminate].
 destruct(runtime_view_layout stored)as[destination|]eqn:Layout;[|discriminate].
 unfold fixed_views_store_separateb in Checked;rewrite Layout in Checked.
 destruct(runtime_store_value stored value)as[container|reason| |reason|reason]eqn:Value;
 cbn[bind_execution]in Store;try discriminate.
 intros id binding source Member Known Source.
 apply forallb_forall with(x:=id)in Checked;[|exact Member].
 rewrite Known,Source in Checked;apply Bool.negb_true_iff in Checked;apply Nat.eqb_neq in Checked.
 unfold one_allocation_agreement.
 rewrite(eval_memref_store_frame_other _ _ _ _ _ _ _ _ _ Store Checked).
 destruct(memory(view_allocation source));[apply allocation_equiv_refl|exact I].
Qed.

Theorem checked_carried_loop_moves_before_store:forall fuel body_fuel views iw cfg context environment
 induction arguments types body iv upper step carried memory stored args value published values final,
 fixed_views_regionb views body=true->fixed_view_ids_separateb views(induction::arguments)=true->
 fixed_views_store_separateb views environment stored=true->
 eval_runtime_memref_store iw cfg(execution_access_context context)memory stored args value=Returned published->
 run_runtime_for fuel iw types(fixed_views_carried_body body_fuel iw cfg context environment induction arguments types body)
 iv upper step carried published=Returned(values,final)->
 final=published/\run_runtime_for fuel iw types
 (fixed_views_carried_body body_fuel iw cfg context environment induction arguments types body)
 iv upper step carried memory=Returned(values,memory).
Proof.
 intros fuel body_fuel views iw cfg context environment induction arguments types body iv upper step carried memory
 stored args value published values final Body Arguments Separate Store Run.
 eapply readonly_carried_run_transport.
 - eapply checked_fixed_views_carried_readonly;exact Body.
 - eapply checked_fixed_views_carried_transport;[exact Body|exact Arguments].
 - eapply checked_store_preserves_fixed_views;[exact Separate|exact Store].
 - exact Run.
Qed.
