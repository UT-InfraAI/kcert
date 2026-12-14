(** Exact initialized publication words determine the actual leader bindings.
    Waiting-word and release frames establish these words in the complete
    collective proof; the leader reads them through the ordinary interpreter. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Domains.halfdot Require Import LeaderReadSequence.
From Kcert.Forms.distribute_carries Require Import IndependentCarryPublicationReads.
From Kcert.Analyses.publication Require Import BlockWordPublication.
From Kcert.Domains.halfdot Require Import LaneCaptureInference.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition independent_fp32_bindings raws:=map(fun raw=>FloatingBinding(FloatBits Binary32 raw))raws.
Theorem actual_published_partial_vector_bindings:forall lanes ids raws partial_id fresh iw cfg context memory first after
 remaining final fuel view,
 (lanes<=1024)%nat->List.length ids=lanes->List.length raws=lanes->
 first partial_id=Some(FloatingMemrefBinding Binary32 view)->
 dense_owned_word_access iw cfg(execution_access_context context)memory view(Z.of_nat lanes)->
 (forall lane raw,nth_error raws lane=Some raw->
   initialized_word cfg memory(view_allocation view)(4*Z.of_nat lane)raw/\value_well_formed iw(Bits(Integer W32)raw))->
 eval_instruction_prefix fuel iw cfg context(independent_partial_read_program partial_id fresh 0 ids)first memory=
   Returned(remaining,(after,final))->
 lookup_bindings after ids=Returned(independent_fp32_bindings raws)/\final=memory.
Proof.
 intros lanes ids raws partial_id fresh iw cfg context memory first after remaining final fuel view Lanes Ids Raws View Access Published Run.
 assert(Readonly:forallb read_compute_instructionb(independent_partial_read_program partial_id fresh 0 ids)=true).
 { clear - ids partial_id fresh;generalize 0%nat as index;induction ids as[|id following IH];intros index;
   cbn[independent_partial_read_program forallb capture_index_constant read_compute_instructionb];[reflexivity|apply IH]. }
 destruct(actual_read_compute_prefix_sequence _ _ _ _ _ _ _ _ _ _ Readonly Run)as[Sequence Memory].
 split;[|exact Memory].
 eapply(actual_independent_partial_reads ids(independent_fp32_bindings raws)partial_id fresh 0 iw cfg
   (execution_access_context context)memory first after(FloatingMemrefBinding Binary32 view));[| |exact View| |exact Sequence].
 - unfold independent_fp32_bindings;rewrite length_map;congruence.
 - rewrite Ids;assert(Bound:(1024<scalar_modulus iw Index)%Z)by(destruct iw;vm_compute;reflexivity);lia.
 - intros lane value Lookup;unfold independent_fp32_bindings in Lookup;rewrite nth_error_map in Lookup.
   destruct(nth_error raws lane)as[raw|]eqn:Raw;[|discriminate].
   cbn[option_map]in Lookup;injection Lookup as <-.
   destruct(Published lane raw Raw)as[Word Valid].
   assert(Lane:(0<=Z.of_nat lane<Z.of_nat lanes)%Z).
   { assert(Bound:(lane<List.length raws)%nat)by(apply nth_error_Some;rewrite Raw;discriminate).
     rewrite Raws in Bound;lia. }
   destruct(dense_owned_exact_fp32_published_read iw cfg(execution_access_context context)memory view(Z.of_nat lanes)(Z.of_nat lane)raw
     Access Lane Word Valid)as[event[Loaded Fields]].
   eapply traced_runtime_load_result;exact Loaded.
Qed.

End OutputProfile.
