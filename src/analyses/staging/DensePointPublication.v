(** * Actual retained C publication preserves the source A/B allocations.
    Separation is checked on real runtime views; the pointer and source store
    survive fresh SSA result/index bindings. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses Require Import execution.IterationFootprints execution.StructuredBindingFrame
 readonly.ReadonlySetup readonly.ReadonlyRegion readonly.ReadonlyFixedViews
 staging.DenseOutputSource staging.DensePointEvaluation.
Import ListNotations.
Lemma fixed_view_store_separation_preserved : forall views first second stored,
 existing_bindings_preserved first second->fixed_views_store_separateb views first stored=true->
 fixed_views_store_separateb views second stored=true.
Proof.
 intros views first second stored Frame Separate;unfold fixed_views_store_separateb in Separate|-*.
 destruct(runtime_view_layout stored)as[destination|];[|discriminate].
 apply forallb_forall;intros id Member;apply forallb_forall with(x:=id)in Separate;[|exact Member].
 destruct(first id)as[binding|]eqn:Known;[|discriminate].
 rewrite(Frame _ _ Known);exact Separate.
Qed.
Lemma existing_lookup_runtime_view : forall first second id stored,
 existing_bindings_preserved first second->lookup_runtime_view first id=Returned stored->
 lookup_runtime_view second id=Returned stored.
Proof.
 intros first second id stored Frame Lookup;unfold lookup_runtime_view in Lookup|-*.
 destruct(first id)as[binding|]eqn:Known;[|discriminate].
 rewrite(Frame _ _ Known);exact Lookup.
Qed.
Theorem actual_single_store_suffix_frames_fixed_views : forall views fuel iw cfg context source value environment memory final stored,
 check_execution_context iw context=Returned tt->
 forallb readonly_setup_instructionb(dense_store_prefix source)=true->
 lookup_runtime_view environment(dense_store_view source)=Returned stored->
 fixed_views_store_separateb views environment stored=true->
 eval_region_in_context fuel iw cfg context YieldExit[](described_dense_output_store value source)environment memory=Returned([],final)->
 fixed_views_memory_agree views environment final memory.
Proof.
 intros views fuel iw cfg context source value environment memory final stored Context Prefix StoreView Separate Execute.
 unfold described_dense_output_store in Execute.
 destruct(readonly_setup_source_prefix _ _ _ _ _ _ _ _ _ _ _ _ Context Prefix Execute)
  as[local[remaining[Setup StoreRun]]].
 assert(Frame:existing_bindings_preserved environment local)by(eapply readonly_setup_preserves_existing;eassumption).
 assert(LocalView:lookup_runtime_view local(dense_store_view source)=Returned stored)
  by(eapply existing_lookup_runtime_view;eassumption).
 destruct remaining as[|remaining];[cbn[eval_region_in_context]in StoreRun;rewrite Context in StoreRun;discriminate|].
 change(bind_execution(check_execution_context iw context)(fun _=>
  bind_execution(eval_instruction_in_context iw cfg context remaining(eval_region_in_context remaining iw cfg context)
   (StoreInstruction(dense_store_view source)value[dense_store_index source])local memory)
   (fun '(after,written)=>eval_region_in_context remaining iw cfg context YieldExit[](RegionEnd YieldExit[])after written))=Returned([],final))in StoreRun.
 rewrite Context in StoreRun;cbn[bind_execution]in StoreRun.
 destruct(eval_instruction_in_context iw cfg context remaining(eval_region_in_context remaining iw cfg context)
  (StoreInstruction(dense_store_view source)value[dense_store_index source])local memory)
  as[[after written]|reason| |reason|reason]eqn:Store;cbn[bind_execution]in StoreRun;try discriminate.
 pose proof(readonly_region_memory remaining iw cfg context YieldExit[](RegionEnd YieldExit[])after written[]final eq_refl StoreRun)as Final;subst written.
 unfold eval_instruction_in_context in Store;rewrite Context in Store;cbn[bind_execution]in Store.
 rewrite LocalView in Store;cbn[bind_execution]in Store.
 destruct(lookup_binding local value)as[binding|reason| |reason|reason]eqn:Value;cbn[bind_execution]in Store;try discriminate.
 destruct(lookup_scalars local[dense_store_index source])as[indices|reason| |reason|reason]eqn:Index;cbn[bind_execution]in Store;try discriminate.
 destruct(eval_runtime_memref_store iw cfg(execution_access_context context)memory stored indices binding)
  as[written|reason| |reason|reason]eqn:Write;cbn[bind_execution]in Store;try discriminate.
 injection Store as _ Written;subst written.
 pose proof(checked_store_preserves_fixed_views views local iw cfg(execution_access_context context)memory stored indices binding final
  (fixed_view_store_separation_preserved _ _ _ _ Frame Separate)Write)as Preserved.
 intros id source_binding layout Member Known Layout.
 eapply Preserved;[exact Member|apply Frame;exact Known|exact Layout].
Qed.
Theorem actual_dense_point_store_frame : forall views fuel iw cfg context reduction environment values memory final stored,
 check_execution_context iw context=Returned tt->
 forallb readonly_setup_instructionb(dense_store_prefix(dense_inner_store reduction))=true->
 lookup_runtime_view environment(dense_store_view(dense_inner_store reduction))=Returned stored->
 fixed_views_store_separateb views environment stored=true->
 dense_point_store fuel iw cfg context reduction environment values memory=Returned final->
 fixed_views_memory_agree views environment final memory.
Proof.
 intros views fuel iw cfg context reduction environment values memory final stored Context Prefix StoreView Separate Execute.
 unfold dense_point_store in Execute.
 destruct(bind_runtime_values environment[dense_inner_result reduction]values)as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 destruct(eval_region_in_context fuel iw cfg context YieldExit[]
  (described_dense_output_store(dense_inner_result reduction)(dense_inner_store reduction))local memory)
  as[[out written]|reason| |reason|reason]eqn:Store;cbn[bind_execution]in Execute;try discriminate.
 injection Execute as Written;subst written.
 assert(Out:out=[]).
 { pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Store)as Typed;destruct out;[reflexivity|discriminate]. }
 subst out.
 assert(Frame:existing_bindings_preserved environment local)by(eapply bind_runtime_values_preserves_existing;exact Bind).
 pose proof(actual_single_store_suffix_frames_fixed_views views fuel iw cfg context(dense_inner_store reduction)(dense_inner_result reduction)
  local memory final stored Context Prefix(existing_lookup_runtime_view _ _ _ _ Frame StoreView)
  (fixed_view_store_separation_preserved _ _ _ _ Frame Separate)Store)as Preserved.
 intros id binding layout Member Known Layout;eapply Preserved;[exact Member|apply Frame;exact Known|exact Layout].
Qed.
