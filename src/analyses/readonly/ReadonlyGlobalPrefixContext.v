(** Context transport uses the actual original load-view spaces.  Owned shared
    scratch may coexist in the memory map.  No GPU identity operation is cloned. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR StaticStructured RuntimeMemory RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory Memref AddressBinding LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.GlobalMemoryContext readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution memory.DirectParameterReadFraming execution.IterationFootprints execution.IterationControl.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
Import ListNotations.

Lemma global_view_memref_load_context:forall iw cfg first second memory view args,
 view_space view=GlobalSpace ->
 eval_memref_load iw cfg first memory view args=eval_memref_load iw cfg second memory view args.
Proof.
 intros iw cfg first second memory view args Global;unfold eval_memref_load.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:Descriptor;
 cbn[bind_execution];try reflexivity.
 destruct(admit_descriptor_sound _ _ _ _ Descriptor)as[_[allocation[Known[_[Space _]]]]].
 assert(Domain:allocation_domain allocation=GlobalDomain).
 { rewrite Global in Space;destruct(allocation_domain allocation);cbn in Space;congruence. }
 destruct(resolve_memref_access iw view args)as[offset|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 unfold eval_byte_load;rewrite Known.
 rewrite(global_byte_access_context cfg first second ReadAccess allocation offset(view_element view)Domain);reflexivity.
Qed.

Lemma global_view_runtime_load_context:forall iw cfg first second memory binding args,
 (forall view,runtime_view_layout binding=Some view ->view_space view=GlobalSpace)->
 eval_runtime_memref_load iw cfg first memory binding args=eval_runtime_memref_load iw cfg second memory binding args.
Proof.
 intros iw cfg first second memory binding args Global;rewrite !runtime_load_erasure_equation.
 destruct(runtime_view_check binding);[|reflexivity].
 destruct(runtime_view_layout binding)as[view|]eqn:Layout;[|reflexivity].
 rewrite(global_view_memref_load_context iw cfg first second memory view args(Global _ eq_refl));reflexivity.
Qed.

Definition readonly_prefix_global_views instructions(environment:runtime_environment):=
 forall id binding view,In id(readonly_prefix_views instructions)->environment id=Some binding ->
 runtime_view_layout binding=Some view ->view_space view=GlobalSpace.

Lemma readonly_global_instruction_context:forall instruction iw cfg first_context second_context
 first_fuel second_fuel first_run second_run environment memory,
 readonly_prefix_primitiveb instruction=true ->
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 readonly_prefix_global_views[instruction]environment ->
 eval_instruction_in_context iw cfg first_context first_fuel first_run instruction environment memory=
 eval_instruction_in_context iw cfg second_context second_fuel second_run instruction environment memory.
Proof.
 intros instruction iw cfg first_context second_context first_fuel second_fuel first_run second_run environment memory
 Primitive First Second Global.
 destruct instruction;try(cbn[readonly_prefix_primitiveb]in Primitive;discriminate).
 all:unfold eval_instruction_in_context;rewrite First,Second;cbn[bind_execution];try reflexivity.
 destruct(lookup_runtime_view environment view)as[binding|reason| |reason|reason]eqn:View;
 cbn[bind_execution];try reflexivity.
 destruct(lookup_scalars environment indices)as[args|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 assert(Known:environment view=Some binding).
 { unfold lookup_runtime_view in View;destruct(environment view)as[value|]eqn:E;[|discriminate].
   destruct value;try discriminate;inversion View;subst;reflexivity. }
 rewrite(global_view_runtime_load_context iw cfg(execution_access_context first_context)
   (execution_access_context second_context)memory binding args
   ltac:(intros layout Layout;apply(Global view binding layout);[cbn;auto|exact Known|exact Layout]));reflexivity.
Qed.

Lemma readonly_primitive_result_ids:forall instruction,
 readonly_prefix_primitiveb instruction=true ->instruction_result_ids instruction=readonly_prefix_result_ids instruction.
Proof. intros [];cbn;intros;reflexivity || discriminate. Qed.

Theorem checked_readonly_prefix_context_transport:forall instructions fuel iw cfg first_context second_context
 environment memory remaining local final,
 readonly_prefix_checkb instructions=true ->
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 readonly_prefix_global_views instructions environment ->
 eval_instruction_prefix fuel iw cfg first_context instructions environment memory=Returned(remaining,(local,final))->
 eval_instruction_prefix fuel iw cfg second_context instructions environment memory=Returned(remaining,(local,final)).
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg first_context second_context environment memory remaining local final
 Checked First Second Global Execute.
 - cbn[eval_instruction_prefix]in Execute|-*;exact Execute.
 - destruct(readonly_prefix_checkb_sound _ Checked)as[Supported[Distinct Separate]].
   cbn[forallb]in Supported;apply Bool.andb_true_iff in Supported as[Primitive Following].
   cbn[eval_instruction_prefix]in Execute|-*;rewrite First in Execute;rewrite Second;cbn[bind_execution]in Execute|-*.
   destruct fuel as[|rest];[discriminate|].
   assert(HeadGlobal:readonly_prefix_global_views[instruction]environment).
   { intros id binding view Member Known Layout;unfold readonly_prefix_views in Member;cbn[flat_map]in Member;rewrite app_nil_r in Member;apply(Global id binding view);[unfold readonly_prefix_views;cbn;apply in_or_app;left;exact Member|exact Known|exact Layout]. }
   rewrite <-(readonly_global_instruction_context instruction iw cfg first_context second_context rest rest
     (eval_region_in_context rest iw cfg first_context)(eval_region_in_context rest iw cfg second_context)environment memory Primitive First Second HeadGlobal).
   destruct(eval_instruction_in_context iw cfg first_context rest(eval_region_in_context rest iw cfg first_context)instruction environment memory)
     as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute|-*;try discriminate.
   assert(TailChecked:readonly_prefix_checkb following=true).
   { unfold readonly_prefix_checkb;rewrite Following;cbn.
     apply Bool.andb_true_iff;split.
     - apply mapping_ids_distinctb_spec;apply nodup_append_right with(first:=readonly_prefix_result_ids instruction);exact Distinct.
     - apply forallb_forall;intros id Member;apply Bool.negb_true_iff.
       destruct(existsb(Nat.eqb id)(readonly_prefix_results following))eqn:Exists;[|reflexivity].
       apply existsb_exists in Exists as[result[Inside Equal]];apply Nat.eqb_eq in Equal;subst result.
       exfalso;apply(Separate id);[unfold readonly_prefix_views;cbn;apply in_or_app;right;exact Member|
         unfold readonly_prefix_results;cbn;apply in_or_app;right;exact Inside]. }
   assert(TailGlobal:readonly_prefix_global_views following next).
   { intros id binding view Member Known Layout;apply(Global id binding view).
     - unfold readonly_prefix_views;cbn;apply in_or_app;right;exact Member.
     - rewrite <-(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Step id).
       + exact Known.
       + rewrite(readonly_primitive_result_ids _ Primitive);intro Inside;apply(Separate id).
         * change(In id(readonly_prefix_load_views instruction++readonly_prefix_views following));apply in_or_app;right;exact Member.
         * change(In id(readonly_prefix_result_ids instruction++readonly_prefix_results following));apply in_or_app;left;exact Inside.
     - exact Layout. }
   exact(IH rest iw cfg first_context second_context next state remaining local final TailChecked First Second TailGlobal Execute).
Qed.

Definition direct_parameter_loadsb parameters instructions:=
 forallb(fun id=>match find_iteration_view parameters id with Some _=>true|None=>false end)(readonly_prefix_views instructions).

Theorem checked_direct_parameter_global_views:forall iw cfg signature schema values entries parameters environment instructions,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values environment ->
 direct_parameter_loadsb parameters instructions=true ->readonly_prefix_global_views instructions environment.
Proof.
 intros iw cfg signature schema values entries parameters environment instructions Contract Parameters Checked id binding view Member Known Layout.
 unfold direct_parameter_loadsb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|discriminate].
 destruct(find_iteration_view_sound _ _ _ _ _ Found)as[ty[Position Shape]].
 destruct(Parameters _ _ _ Position)as[actual[Value Env]];rewrite Known in Env;inversion Env;subst actual.
 destruct Contract as[_[_[_[Callers _]]]].
 apply Forall_forall with(x:=binding)in Callers;[|eapply nth_error_In;exact Value].
 destruct binding;try discriminate;inversion Layout;subst view;exact(proj1 Callers).
Qed.

Theorem checked_readonly_prefix_cross_context_transport:forall instructions fuel iw cfg first_context second_context
 first second source target observations remaining local final,
 readonly_prefix_checkb instructions=true ->
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 readonly_prefix_global_views instructions first ->
 environments_agree_on(readonly_prefix_required_ids instructions observations)first second ->
 prefix_results_fresh instructions second ->memory_headers_equal source target ->
 prefix_load_memory_agreement iw cfg(execution_access_context second_context)instructions first source target ->
 eval_instruction_prefix fuel iw cfg first_context instructions first source=Returned(remaining,(local,final))->
 final=source /\exists after,
 eval_instruction_prefix fuel iw cfg second_context instructions second target=Returned(remaining,(after,target))/\
 environments_agree_on observations local after.
Proof.
 intros instructions fuel iw cfg first_context second_context first second source target observations remaining local final
 Checked First Second Global Agree Fresh Headers Reads Execute.
 pose proof(checked_readonly_prefix_context_transport _ _ _ _ _ _ _ _ _ _ _ Checked First Second Global Execute)as Other.
 exact(checked_readonly_prefix_readset_transport _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Agree Fresh Headers Reads Other).
Qed.
