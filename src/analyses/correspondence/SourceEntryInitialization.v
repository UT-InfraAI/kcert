(** Initialized-byte validity along the actual recorded serial loop chain. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
Import ListNotations.

Theorem actual_empty_source_loop_initialized:forall iw body lower upper first entries final,
 empty_source_loop_trace iw body lower upper first entries final->
 Forall(fun entry=>memory_initialized_extension(source_entry_before entry)(source_entry_after entry))entries->
 memory_initialized_extension first final.
Proof.
 intros iw body lower upper first entries final Trace;induction Trace;intros Frames.
 - apply memory_initialized_extension_refl.
 - inversion Frames as[|entry rest Current Rest];subst.
   eapply memory_initialized_extension_trans;[exact Current|apply IHTrace;exact Rest].
Qed.

Theorem actual_empty_source_loop_before_initialized:forall iw body lower upper first entries final selected,
 empty_source_loop_trace iw body lower upper first entries final->
 Forall(fun entry=>memory_initialized_extension(source_entry_before entry)(source_entry_after entry))entries->
 In selected entries->memory_initialized_extension first(source_entry_before selected).
Proof.
 intros iw body lower upper first entries final selected Trace;induction Trace;intros Frames Member;[contradiction|].
 inversion Frames as[|entry rest Current Rest];subst.
 destruct Member as[Same|Later];[subst selected;apply memory_initialized_extension_refl|].
 eapply memory_initialized_extension_trans;[exact Current|apply IHTrace;assumption].
Qed.
