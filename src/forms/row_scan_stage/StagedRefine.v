(** * Caller memories of the staged candidate and the serial source agree.
    Both start from the same caller allocations, keep every header, leave every
    caller cell outside the output's active range unchanged, and store the same
    word to every active output element. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence AddressBinding FiniteMemory NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses.phases Require Import PhaseRun WordMemory WordCells.
Import ListNotations.
Open Scope Z_scope.

Section Agree.
Variable input:normalized_invocation_input.
Variables (candidate_initial source_initial candidate_final source_final:byte_memory).
Variable output_id:nat.
Variable active:Z.
Variable word:Z->list Z.
Local Notation caller id:=(existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input)=true).
Hypothesis initial_same:forall id,caller id -> candidate_initial id=source_initial id.
Hypothesis candidate_headers:memory_headers_equal candidate_initial candidate_final.
Hypothesis source_headers:memory_headers_equal source_initial source_final.
Hypothesis candidate_untouched:forall id offset,caller id -> id<>output_id ->
  phase_cell candidate_final id offset=phase_cell candidate_initial id offset.
Hypothesis source_untouched:forall id offset,caller id -> id<>output_id ->
  phase_cell source_final id offset=phase_cell source_initial id offset.
Hypothesis candidate_outside:forall offset,offset<0 \/ 4*active<=offset ->
  phase_cell candidate_final output_id offset=phase_cell candidate_initial output_id offset.
Hypothesis source_outside:forall offset,offset<0 \/ 4*active<=offset ->
  phase_cell source_final output_id offset=phase_cell source_initial output_id offset.
Hypothesis candidate_words:forall g,0<=g<active -> word_at candidate_final output_id g (word g).
Hypothesis source_words:forall g,0<=g<active -> word_at source_final output_id g (word g).

Lemma caller_cell : forall memory id offset,phase_cell (caller_result input memory) id offset=
  if existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input) then phase_cell memory id offset else None.
Proof. intros memory id offset;unfold phase_cell,caller_result;destruct (existsb _ _);reflexivity. Qed.

Theorem caller_results_agree : byte_memory_equiv (caller_result input source_final) (caller_result input candidate_final).
Proof.
  apply cells_byte_memory_equiv.
  - intros id;unfold caller_result;destruct (existsb _ _) eqn:Caller;[|reflexivity].
    rewrite <-(source_headers id),<-(candidate_headers id),initial_same by exact Caller;reflexivity.
  - intros id offset;rewrite !caller_cell;destruct (existsb _ _) eqn:Caller;[|reflexivity].
    destruct (Nat.eq_dec id output_id) as [->|Other].
    + destruct (Z_lt_dec offset 0) as [Negative|Nonnegative];[|destruct (Z_lt_dec offset (4*active)) as [Inside|Above]].
      * rewrite candidate_outside,source_outside by lia;unfold phase_cell;rewrite initial_same by exact Caller;reflexivity.
      * set (g:=offset/4);set (byte:=offset mod 4).
        assert (Split:offset=4*g+Z.of_nat (Z.to_nat byte)) by (unfold g,byte;rewrite Z2Nat.id by (apply Z.mod_pos_bound;lia);apply Z.div_mod;lia).
        assert (Byte:(Z.to_nat byte<4)%nat) by (unfold byte;pose proof (Z.mod_pos_bound offset 4);lia).
        assert (G:0<=g<active) by (unfold g;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
        destruct (word_at_cells _ _ _ _ (candidate_words g G)) as [_ [_ [_ Cand]]].
        destruct (word_at_cells _ _ _ _ (source_words g G)) as [_ [_ [_ Src]]].
        rewrite Split,(Cand _ Byte),(Src _ Byte);reflexivity.
      * rewrite candidate_outside,source_outside by lia;unfold phase_cell;rewrite initial_same by exact Caller;reflexivity.
    + rewrite candidate_untouched,source_untouched by assumption;unfold phase_cell;rewrite initial_same by exact Caller;reflexivity.
Qed.
End Agree.
