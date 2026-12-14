(** Caller-derived separation keeps subgroup input observations immutable.
    Writes replace only the output allocation, preserving all its metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref MemoryEquivalence I32SubgroupLaunch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation
 readonly.ReadonlyAllocationLocalTransport readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution.
Import ListNotations.

Definition subgroup_output_memory memory output allocation cells:=
 replace_allocation memory output(with_cells allocation cells).
Theorem subgroup_output_memory_inputs:forall memory output allocation cells input,
 input<>output ->one_allocation_agreement memory(subgroup_output_memory memory output allocation cells)input.
Proof.
 intros memory output allocation cells input Different;unfold subgroup_output_memory,one_allocation_agreement.
 rewrite replace_allocation_other by exact Different;destruct(memory input);[apply allocation_equiv_refl|exact I].
Qed.
Theorem subgroup_contract_input_stable:forall iw cfg signature schema values entries output input output_view input_view allocation cells,
 input_contract_valid iw cfg signature schema values entries ->
 native_argument_noaliasb signature schema output=true ->output<>input ->
 argument_view values output=Some output_view ->argument_view values input=Some input_view ->
 one_allocation_agreement(listed_memory entries)
  (subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation cells)(view_allocation input_view).
Proof.
 intros iw cfg signature schema values entries output input output_view input_view allocation cells
  Contract Checked Different Output Input.
 destruct(native_argument_noalias_sound _ _ _ _ _ _ _ Contract Checked)as[Exists Separated].
 apply subgroup_output_memory_inputs;intro Equal;apply(Separated input output_view input_view Different Output Input);symmetry;exact Equal.
Qed.
Theorem subgroup_output_preserves_load:forall iw cfg context memory output allocation cells binding args view,
 runtime_view_layout binding=Some view ->view_allocation view<>output ->
 eval_runtime_memref_load iw cfg context(subgroup_output_memory memory output allocation cells)binding args=
 eval_runtime_memref_load iw cfg context memory binding args.
Proof.
 intros iw cfg context memory output allocation cells binding args view Layout Different;symmetry.
 apply runtime_load_one_allocation;intros actual Found;rewrite Layout in Found;injection Found as <-.
 apply subgroup_output_memory_inputs;exact Different.
Qed.
Theorem subgroup_output_preserves_prefix:forall instructions fuel iw cfg context env memory output allocation cells remaining local final,
 readonly_prefix_checkb instructions=true ->
 (forall id binding view,In id(readonly_prefix_views instructions) ->env id=Some binding ->
  runtime_view_layout binding=Some view ->view_allocation view<>output) ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final)) ->
 final=memory /\eval_instruction_prefix fuel iw cfg context instructions env
  (subgroup_output_memory memory output allocation cells)=
  Returned(remaining,(local,subgroup_output_memory memory output allocation cells)).
Proof.
 intros instructions fuel iw cfg context env memory output allocation cells remaining local final Checked Separated Run.
 eapply checked_readonly_prefix_allocation_transport;[exact Checked| |exact Run].
 intros id binding view Member Known Layout;apply subgroup_output_memory_inputs;eapply Separated;eassumption.
Qed.
Theorem subgroup_output_memory_complete:forall memory output allocation first second,
 (forall address,first address=second address) ->
 byte_memory_equiv(subgroup_output_memory memory output allocation first)
  (subgroup_output_memory memory output allocation second).
Proof.
 intros memory output allocation first second Same id;unfold subgroup_output_memory.
 destruct(Nat.eq_dec id output)as[->|Different].
 - rewrite !replace_allocation_same;split;[reflexivity|exact Same].
 - rewrite !replace_allocation_other by exact Different;destruct(memory id);[apply allocation_equiv_refl|exact I].
Qed.
Theorem subgroup_output_memory_retains_headers:forall memory output allocation cells,
 memory output=Some allocation ->
 forall id,match memory id,subgroup_output_memory memory output allocation cells id with
 |Some first,Some second=>allocation_header first=allocation_header second|None,None=>True|_,_=>False end.
Proof.
 intros memory output allocation cells Present id;unfold subgroup_output_memory.
 destruct(Nat.eq_dec id output)as[->|Different].
 - rewrite replace_allocation_same,Present;reflexivity.
 - rewrite replace_allocation_other by exact Different;destruct(memory id);[reflexivity|exact I].
Qed.
