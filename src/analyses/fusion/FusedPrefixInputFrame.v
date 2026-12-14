(** Caller parameters connect readonly input frames across reachable states. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext Interleaving Barrier Trace Progress MemoryTotality MemoryFraming.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.IterationControl execution.InferredReadWriteFrames memory.InferredWriteOrigins collective.CollectiveStructuredFrame collective.CollectiveInferredReadFrames collective.CollectiveInitializationFrame scheduling.WorkgroupMemoryContext.
Import ListNotations.
Theorem fusion_parameter_views_agree : forall parameters values reads first second,
 parameter_environment parameters values first->parameter_environment parameters values second->
 direct_read_view_parametersb parameters reads=true->forall id,In id reads->first id=second id.
Proof.
 intros parameters values reads first second First Second Direct id Member.
 unfold direct_read_view_parametersb in Direct;apply forallb_forall with(x:=id)in Direct;[|exact Member].
 destruct(find_read_view_parameter parameters id)as[position|]eqn:Found;[|discriminate].
 destruct(find_read_view_parameter_sound _ _ _ Found)as[ty[At Memref]].
 destruct(First _ _ _ At)as[value[Value Binding]],(Second _ _ _ At)as[other[Other Known]].
 assert(value=other)by congruence;subst;congruence.
Qed.
Theorem fusion_parameter_memory_frame : forall parameters values reads origin env first second,
 parameter_environment parameters values origin->parameter_environment parameters values env->
 direct_read_view_parametersb parameters reads=true->fixed_views_memory_agree reads origin first second->
 fixed_views_memory_agree reads env first second.
Proof.
 intros parameters values reads origin env first second Origin Env Direct Frame id binding view Member Known Layout.
 apply(Frame id binding view Member);[|exact Layout].
 rewrite(fusion_parameter_views_agree _ _ _ _ _ Origin Env Direct id Member);exact Known.
Qed.
Theorem fusion_reachable_input_agreement : forall parameters schema values entries owned root reads origin initial first second env,
 input_contract_valid(launch_index_width(settings_limits(collective_settings initial)))(settings_memory(collective_settings initial))
 (map snd parameters)schema values entries->
 parameter_environment parameters values origin->parameter_environment parameters values env->
 direct_read_view_parametersb parameters reads=true->
 inferred_read_write_separationb parameters schema reads(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->
 collective_structured_frame root(inferred_write_environment parameters values owned)initial->
 caller_allocations_present entries(collective_memory initial)->
 reachable_collective initial first->reachable_collective initial second->
 fixed_views_memory_agree reads env(collective_memory first)(collective_memory second).
Proof.
 intros parameters schema values entries owned root reads origin initial first second env
 Contract Origin Env Direct Separate Writes Frames Caller First Second.
 eapply fusion_parameter_memory_frame;[exact Origin|exact Env|exact Direct|].
 eapply fixed_views_memory_agree_trans.
 - eapply checked_source_reachable_frames_inferred_reads;[exact Contract|exact Origin|exact Direct|exact Separate|exact Writes|exact Frames|exact Caller|exact First].
 - apply fixed_views_memory_agree_sym;eapply checked_source_reachable_frames_inferred_reads;
   [exact Contract|exact Origin|exact Direct|exact Separate|exact Writes|exact Frames|exact Caller|exact Second].
Qed.
Theorem fusion_reachable_nonprivate : forall initial state,
 memory_nonprivate_domains(collective_memory initial)->reachable_collective initial state->
 memory_nonprivate_domains(collective_memory state).
Proof. intros;eapply headers_preserve_nonprivate_domains;[|exact H].
 pose proof(actual_collective_reachable_initialized_extension _ _ H0)as Extension.
 intro id;specialize(Extension id);destruct(collective_memory initial id),(collective_memory state id);cbn in *;try contradiction;[f_equal;exact(proj1 Extension)|reflexivity]. Qed.
