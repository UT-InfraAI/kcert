(** Read views and allocation separation follow from the decoded source,
    caller contracts, and actual owned initialization and execution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory AddressBinding
 LaunchContext Interleaving Barrier Trace Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyFixedViews execution.IterationControl base.ContractArguments collective.CollectiveInitializationFrame.
Import ListNotations.

Fixpoint region_read_view_ids body:=match body with
 |RegionEnd _ _=>[]
 |RegionDo instruction following=>
 (match instruction with
 |LoadInstruction _ view _=>[view]
 |IfInstruction _ _ _ yes no=>region_read_view_ids yes++region_read_view_ids no
 |ForInstruction _ _ _ _ _ _ _ _ nested=>region_read_view_ids nested
 |_=>[]end)++region_read_view_ids following end.
Definition inferred_readonly_views_checkb body:=fixed_views_regionb(region_read_view_ids body)body.
Definition memref_parameter_typeb ty:=match ty with
 |MemrefType _|FloatingMemrefType _ _=>true|_=>false end.
Fixpoint find_read_view_parameter(parameters:list(nat*runtime_type))id:option nat:=match parameters with
 |[]=>None
 |(key,ty)::rest=>if Nat.eqb id key then if memref_parameter_typeb ty then Some 0%nat else None
 else option_map S(find_read_view_parameter rest id)end.
Definition direct_read_view_parametersb parameters views:=
 forallb(fun id=>match find_read_view_parameter parameters id with Some _=>true|None=>false end)views.

Record checked_readonly_view_plan parameters body:={
 readonly_plan_body_checked:inferred_readonly_views_checkb body=true;
 readonly_plan_parameters_checked:direct_read_view_parametersb parameters(region_read_view_ids body)=true
}.
Definition certify_readonly_view_plan parameters body:option(checked_readonly_view_plan parameters body).
Proof.
 destruct(inferred_readonly_views_checkb body)eqn:Body;[|exact None].
 destruct(direct_read_view_parametersb parameters(region_read_view_ids body))eqn:Parameters;[|exact None].
 exact(Some{|readonly_plan_body_checked:=Body;readonly_plan_parameters_checked:=Parameters|}).
Defined.

Lemma find_read_view_parameter_sound:forall parameters id position,
 find_read_view_parameter parameters id=Some position->
 exists ty,nth_error parameters position=Some(id,ty)/\memref_parameter_typeb ty=true.
Proof.
 induction parameters as[|[key ty]rest IH];intros id position Found;cbn[find_read_view_parameter]in Found;[discriminate|].
 destruct(Nat.eqb id key)eqn:Equal.
 - destruct(memref_parameter_typeb ty)eqn:Memref;[|discriminate].
   inversion Found;subst;apply Nat.eqb_eq in Equal;subst;exists ty;auto.
 - destruct(find_read_view_parameter rest id)as[index|]eqn:Next;[|discriminate].
   inversion Found;subst;destruct(IH _ _ Next)as[actual[Position Memref]];exists actual;auto.
Qed.

Lemma typed_memref_parameter_has_view:forall iw ty binding,
 memref_parameter_typeb ty=true->runtime_binding_check iw ty binding=true->
 exists view,runtime_view_layout binding=Some view.
Proof.
 intros iw ty binding Memref Typed;destruct ty,binding;
 cbn[memref_parameter_typeb runtime_binding_check]in Memref,Typed;try discriminate;eexists;reflexivity.
Qed.

Theorem checked_parameter_read_view:forall iw cfg parameters schema values entries environment views id,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 parameter_environment parameters values environment->direct_read_view_parametersb parameters views=true->In id views->
 exists binding view,environment id=Some binding/\runtime_view_layout binding=Some view/\
 caller_view_valid iw cfg(listed_memory entries)view.
Proof.
 intros iw cfg parameters schema values entries environment views id Contract Parameters Checked Member.
 unfold direct_read_view_parametersb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_read_view_parameter parameters id)as[position|]eqn:Found;[|discriminate].
 destruct(find_read_view_parameter_sound _ _ _ Found)as[ty[Position Memref]].
 destruct(Parameters _ _ _ Position)as[binding[Value Known]].
 assert(TypePosition:nth_error(map snd parameters)position=Some ty).
 { rewrite nth_error_map,Position;reflexivity. }
 pose proof(input_contract_argument_type _ _ _ _ _ _ _ _ _ Contract TypePosition Value)as Typed.
 destruct(typed_memref_parameter_has_view _ _ _ Memref Typed)as[view Layout].
 pose proof(input_contract_caller_binding _ _ _ _ _ _ _ _ Contract Value)as Valid.
 exists binding,view;split;[exact Known|];split;[exact Layout|].
 destruct binding;cbn[runtime_view_layout]in Layout;try discriminate;inversion Layout;subst view;exact Valid.
Qed.

Definition caller_allocations_present entries(initial:byte_memory):=
 forall id allocation,listed_memory entries id=Some allocation->initial id=Some allocation.

Lemma initialized_extension_keeps_global:forall initial current id allocation,
 memory_initialized_extension initial current->initial id=Some allocation->allocation_domain allocation=GlobalDomain->
 exists actual,current id=Some actual/\allocation_domain actual=GlobalDomain.
Proof.
 intros initial current id allocation Extension Known Global;specialize(Extension id);rewrite Known in Extension.
 destruct(current id)as[actual|]eqn:Now;[|contradiction].
 destruct Extension as[Header Cells];exists actual;split;[reflexivity|].
 unfold allocation_header in Header;congruence.
Qed.

Lemma different_descriptor_spaces_separate_allocations:forall iw cfg memory source destination,
 admit_descriptor iw cfg memory source=Returned tt->admit_descriptor iw cfg memory destination=Returned tt->
 view_space source<>view_space destination->view_allocation source<>view_allocation destination.
Proof.
 intros iw cfg memory source destination Source Destination Different Equal.
 destruct(admit_descriptor_sound _ _ _ _ Source)as[_[left[Left[_[LeftSpace _]]]]].
 destruct(admit_descriptor_sound _ _ _ _ Destination)as[_[right[Right[_[RightSpace _]]]]].
 rewrite Equal in Left;rewrite Left in Right;injection Right as Same;subst right;congruence.
Qed.

Theorem checked_caller_workgroup_store_separated:forall iw cfg parameters schema values entries environment views initial current destination,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 parameter_environment parameters values environment->direct_read_view_parametersb parameters views=true->
 caller_allocations_present entries initial->memory_initialized_extension initial current->
 admit_descriptor iw cfg current destination=Returned tt->view_space destination=WorkgroupSpace->
 fixed_views_store_separateb views environment(MemrefBinding destination)=true.
Proof.
 intros iw cfg parameters schema values entries environment views initial current destination
 Contract Parameters Checked Present Extension Destination Workgroup.
 unfold fixed_views_store_separateb;apply forallb_forall;intros id Member.
 destruct(checked_parameter_read_view _ _ _ _ _ _ _ _ _ Contract Parameters Checked Member)
 as[binding[view[Known[Layout[Global[Descriptor[allocation[Allocation Live]]]]]]]].
 rewrite Known,Layout;apply Bool.negb_true_iff;apply Nat.eqb_neq.
 destruct(admit_descriptor_sound _ _ _ _ Descriptor)as[_[original[Original[_[Space Rest]]]]].
 assert(Domain:allocation_domain original=GlobalDomain).
 { rewrite Global in Space;destruct(allocation_domain original);cbn in Space;congruence. }
 destruct(initialized_extension_keeps_global _ _ _ _ Extension(Present _ _ Original)Domain)as[actual[Actual ActualGlobal]].
 destruct(admit_descriptor_sound _ _ _ _ Destination)as[_[scratch[Scratch[_[ScratchSpace _]]]]].
 intro Equal;rewrite Equal in Actual;rewrite Actual in Scratch;injection Scratch as Same;subst scratch.
 rewrite ActualGlobal in ScratchSpace;cbn in ScratchSpace;congruence.
Qed.

Theorem reachable_caller_workgroup_store_separated:forall iw cfg parameters schema values entries environment views initial current destination,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 parameter_environment parameters values environment->direct_read_view_parametersb parameters views=true->
 caller_allocations_present entries(collective_memory initial)->reachable_collective initial current->
 admit_descriptor iw cfg(collective_memory current)destination=Returned tt->view_space destination=WorkgroupSpace->
 fixed_views_store_separateb views environment(MemrefBinding destination)=true.
Proof.
 intros;eapply checked_caller_workgroup_store_separated;eauto.
 apply actual_collective_reachable_initialized_extension;exact H3.
Qed.

Lemma successful_runtime_store_admits_descriptor:forall iw cfg owner memory stored args value final,
 eval_runtime_memref_store iw cfg owner memory stored args value=Returned final->
 exists destination,runtime_view_layout stored=Some destination/\admit_descriptor iw cfg memory destination=Returned tt.
Proof.
 intros iw cfg owner memory stored args value final Store;rewrite runtime_store_erasure_equation in Store.
 destruct(runtime_view_check stored);[|discriminate].
 destruct(runtime_view_layout stored)as[destination|]eqn:Layout;[|discriminate].
 destruct(runtime_store_value stored value)as[container|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 unfold eval_memref_store in Store.
 destruct(admit_descriptor iw cfg memory destination)as[[]|reason| |reason|reason]eqn:Descriptor;
 cbn[bind_execution]in Store;try discriminate.
 exists destination;auto.
Qed.

Lemma fixed_store_separation_layout:forall views environment first second destination,
 runtime_view_layout first=Some destination->runtime_view_layout second=Some destination->
 fixed_views_store_separateb views environment first=fixed_views_store_separateb views environment second.
Proof. intros;unfold fixed_views_store_separateb;rewrite H,H0;reflexivity. Qed.

Theorem inferred_caller_workgroup_store_frames_reads:forall iw cfg parameters schema values entries environment body
 (checked:checked_readonly_view_plan parameters body)initial current owner stored args value final,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values environment->
 caller_allocations_present entries(collective_memory initial)->reachable_collective initial current->
 (forall destination,runtime_view_layout stored=Some destination->view_space destination=WorkgroupSpace)->
 eval_runtime_memref_store iw cfg owner
 (collective_memory current)stored args value=Returned final->
 fixed_views_memory_agree(region_read_view_ids body)environment final(collective_memory current).
Proof.
 intros iw cfg parameters schema values entries environment body checked initial current owner stored args value final
 Contract Parameters Present Reach Workgroup Store.
 destruct(successful_runtime_store_admits_descriptor _ _ _ _ _ _ _ _ Store)as[destination[Layout Descriptor]].
 assert(Separate:fixed_views_store_separateb(region_read_view_ids body)environment(MemrefBinding destination)=true).
 { eapply reachable_caller_workgroup_store_separated;[exact Contract|exact Parameters|exact(readonly_plan_parameters_checked _ _ checked)|
   exact Present|exact Reach|exact Descriptor|apply Workgroup;exact Layout]. }
 eapply checked_store_preserves_fixed_views;[|exact Store].
 rewrite(fixed_store_separation_layout _ _ stored(MemrefBinding destination)destination Layout eq_refl);exact Separate.
Qed.
