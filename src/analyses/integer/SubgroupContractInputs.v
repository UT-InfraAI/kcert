(** Input frames are consequences of immutable caller separation and actual
    parameter captures. No term or memory-correctness callback is accepted. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTernaryDot RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation execution.IterationFootprints execution.IterationControl
 execution.StructuredBindingFrame memory.DirectParameterReadFraming readonly.ReadonlyPrefixReadSetTransport
 readonly.ReadonlyAllocationLocalTransport integer.SubgroupSourceWord integer.SubgroupNativeRecipe integer.SubgroupObservedTerm integer.SubgroupInputPositions.
Import ListNotations.
Theorem subgroup_parameter_read_view_separated:forall iw cfg signature schema values entries parameters environment output output_view views,
 input_contract_valid iw cfg signature schema values entries ->native_argument_noaliasb signature schema output=true ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 subgroup_parameter_read_views_checkb parameters output views=true ->
 forall id binding view,In id views ->environment id=Some binding ->runtime_view_layout binding=Some view ->
 view_allocation view<>view_allocation output_view.
Proof.
 intros iw cfg signature schema values entries parameters environment output output_view views
 Contract Noalias Parameters Output Checked id binding view Member Known Layout.
 unfold subgroup_parameter_read_views_checkb in Checked;rewrite forallb_forall in Checked;specialize(Checked id Member).
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|discriminate].
 apply Bool.negb_true_iff,Nat.eqb_neq in Checked.
 pose proof(parameter_environment_argument_view _ _ _ _ _ _ _ _ _ Parameters Found Known Layout)as Input.
 destruct(native_argument_noalias_sound _ _ _ _ _ _ _ Contract Noalias)as[Exists Separated].
 intro Equal;apply(Separated position output_view view);try assumption;congruence.
Qed.
Definition subgroup_unchanged_inputs output(current snapshot:byte_memory):=
 forall id,id<>output ->current id=snapshot id.
Theorem subgroup_caller_prefix_snapshot_frame:forall iw cfg signature schema values entries parameters environment output output_view instructions current snapshot,
 input_contract_valid iw cfg signature schema values entries ->native_argument_noaliasb signature schema output=true ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 subgroup_parameter_read_views_checkb parameters output(readonly_prefix_views instructions)=true ->
 subgroup_unchanged_inputs(view_allocation output_view)current snapshot ->
 prefix_load_allocations_agree instructions environment current snapshot.
Proof.
 intros iw cfg signature schema values entries parameters environment output output_view instructions current snapshot
 Contract Noalias Parameters Output Checked Frame id binding view Member Known Layout.
 pose proof(subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output Checked
  id binding view Member Known Layout)as Different.
 unfold one_allocation_agreement;rewrite(Frame _ Different);destruct(snapshot(view_allocation view));[apply allocation_equiv_refl|exact I].
Qed.
Theorem subgroup_caller_observer_snapshot_frame:forall iw cfg signature schema values entries parameters parent output output_view syntax word current snapshot,
 input_contract_valid iw cfg signature schema values entries ->native_argument_noaliasb signature schema output=true ->
 parameter_environment parameters values parent ->argument_view values output=Some output_view ->
 subgroup_parameter_read_views_checkb parameters output(readonly_prefix_views(subgroup_native_word_prefix syntax word))=true ->
 subgroup_unchanged_inputs(view_allocation output_view)current snapshot ->
 subgroup_observer_input_frame syntax word parent current snapshot.
Proof.
 intros iw cfg signature schema values entries parameters parent output output_view syntax word current snapshot
 Contract Noalias Parameters Output Checked Frame index env Bound.
 eapply subgroup_caller_prefix_snapshot_frame;[exact Contract|exact Noalias| |exact Output|exact Checked|exact Frame].
 eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact Bound|exact Parameters].
Qed.

Theorem subgroup_caller_activation_snapshot_frame:forall iw cfg signature schema values entries parameters parent output output_view word current snapshot,
 input_contract_valid iw cfg signature schema values entries ->native_argument_noaliasb signature schema output=true ->
 parameter_environment parameters values parent ->argument_view values output=Some output_view ->
 subgroup_parameter_read_views_checkb parameters output(subgroup_activation_view_ids word)=true ->
 subgroup_unchanged_inputs(view_allocation output_view)current snapshot ->
 subgroup_activation_input_frame word parent current snapshot.
Proof.
 intros iw cfg signature schema values entries parameters parent output output_view word current snapshot
 Contract Noalias Parameters Output Checked Frame.
 destruct word as[source|dot types wordbase wordindex weights columns source];[exact I|].
 intros activation Known.
 pose proof(subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output Checked
  (NormalizedTernaryDot.dot_view(SubgroupSourceWord.subgroup_dot_inputs source))(MemrefBinding activation)activation
  ltac:(left;reflexivity)Known eq_refl)as Different.
 unfold one_allocation_agreement;rewrite(Frame _ Different);destruct(snapshot(view_allocation activation));[apply allocation_equiv_refl|exact I].
Qed.
