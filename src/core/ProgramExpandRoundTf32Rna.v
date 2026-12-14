(** * [Session.expand(stage, via="round_tf32_rna")]: the [tf32-rna/v1] 1 -> 1 expansion check (#1618).

    The worker synthesizes the rounded stage with [rna_prepare_auto] (the first strict FP32 FMA path of the admitted
    original at which the rewrite checks), prints it, and the session admits the printed stage as the expansion's
    single candidate. [program_expand_round_tf32_rna_check] does not trust the synthesis: it re-admits the candidate
    module that enters the program with the original's contract and decides every fact of [rna_pair_facts] on it
    ([rna_check]). The candidate therefore carries [rna_stage_refinement] (forms/round_tf32_rna/Refinement.v) and,
    once lowered by [contraction.tf32_mma_gemm] under [a100-tf32-mma/v1], [rna_a100_tf32_mma_outputs]
    (numerics/output/RoundTf32RnaComposition.v). *)
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Framework Require Import SourceFamily.
From Kcert.Forms.round_tf32_rna Require Import Refinement Candidate.

Definition program_expand_round_tf32_rna_check target original selector schema
    (initial:checked_serial_source target original selector schema) (premises:list value_premise)
    (candidate:normalized_module) : bool :=
  match rna_check target original selector schema initial candidate premises with
  | inl _=>true
  | inr _=>false
  end.

Theorem program_expand_round_tf32_rna_check_sound : forall target original selector schema
    (initial:checked_serial_source target original selector schema) premises candidate,
  program_expand_round_tf32_rna_check target original selector schema initial premises candidate=true ->
  exists after:checked_serial_source target candidate selector schema,
    inhabited (rna_pair_facts target original candidate selector schema initial after premises).
Proof.
  intros target original selector schema initial premises candidate H.
  unfold program_expand_round_tf32_rna_check in H.
  destruct (rna_check target original selector schema initial candidate premises) as [[after facts]|];
    [|discriminate].
  exists after;exact (inhabits facts).
Qed.
