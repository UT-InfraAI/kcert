(** * Proved composite emission for [cta.stable_row/{tail,pipeline}] (KCert #1706 Wave 4) *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncBarrierKernel StableRowComposite.
From Kcert.Emit Require Import NormalizedPrinter StableRowCompositePrinter.
From Kcert.Core Require Import NativeKernelModule WgmmaStableRowSource WgmmaStableRowEmission.
Import ListNotations.
Open Scope string_scope.

Definition srbc_ro (plan : srb_row_plan) : list srbc_ro_desc :=
  let layout := srb_readonly_layout plan in
  map (fun '((arg, words), slot) => (arg, slot, words))
      (combine layout (seq 3 (List.length layout))).

Definition srbc_lse_post (plan : srb_row_plan) : option stable_program :=
  match srb_finalization plan with
  | SrbNormalize _ => None
  | SrbLogSumExp post => Some post
  end.

Definition srbc_arguments_sig (plan : srb_row_plan) : list string :=
  let layout := srb_readonly_layout plan in
  let args := [normalized_ssa 0 ++ ": " ++ srb_matrix_type plan;
               normalized_ssa 1 ++ ": " ++ srb_output_type plan;
               normalized_ssa 2 ++ ": index"] in
  let pointers := map (fun '((_, words), slot) => normalized_ssa slot ++ ": " ++ srb_f32_type words)
                      (combine layout (seq 3 (List.length layout))) in
  (args ++ pointers)%list.

Definition srbc_labelled_row (plan : srb_row_plan) (vector_width : nat)
    : option (srbc_label * string) :=
  let rows := srb_capacity plan in
  let width := srb_width plan in
  let leaves := srb_leaf_columns plan in
  let out_words := srb_output_words plan in
  let mat_id := srb_matrix plan in
  let max_arg := srb_fold_output (srb_max_final plan) in
  let ro := srbc_ro plan in
  let post := srbc_lse_post plan in
  match vector_width with
  | 1%nat =>
      match srbc_try_body false rows width leaves out_words mat_id max_arg ro
              (srb_transform plan) (srb_exponential plan) post with
      | Some body =>
          Some (SrbcAsyncSyncProved,
                wgn_native_module srb_row_entry (srbc_arguments_sig plan) rows leaves "" body)
      | None => None
      end
  | 4%nat =>
      match srbc_try_body true rows width leaves out_words mat_id max_arg ro
              (srb_transform plan) (srb_exponential plan) post with
      | Some body =>
          Some (SrbcAsyncSyncProved,
                wgn_native_module srb_row_entry (srbc_arguments_sig plan) rows leaves "" body)
      | None => None
      end
  | _ => None
  end.

Theorem srbc_emit_proved : forall plan vw out,
  srbc_labelled_row plan vw = Some (SrbcAsyncSyncProved, out) ->
  let is_vec := Nat.eqb vw 4 in
  let rows := srb_capacity plan in
  let width := srb_width plan in
  let leaves := srb_leaf_columns plan in
  let out_words := srb_output_words plan in
  let mat_id := srb_matrix plan in
  let max_arg := srb_fold_output (srb_max_final plan) in
  let ro := srbc_ro plan in
  let post := srbc_lse_post plan in
  exists prog,
    srbc_prog_opt is_vec rows width leaves out_words mat_id max_arg ro
      (srb_transform plan) (srb_exponential plan) post = Some prog /\
    out = wgn_native_module srb_row_entry (srbc_arguments_sig plan) rows leaves ""
            (srbc_print_body is_vec width leaves prog) /\
    forall bo tc,
      bridge_safe (ring_st0g (srbc_slots is_vec) leaves) (solo (bk_trace leaves bo tc prog)) /\
      thread_settled (bk_trace leaves bo tc prog).
Proof.
  intros plan vw out H is_vec rows width leaves out_words mat_id max_arg ro post.
  unfold srbc_labelled_row in H.
  fold rows width leaves out_words mat_id max_arg ro post in H.
  destruct vw as [|[|[|[|[|vw']]]]]; try discriminate.
  - (* vw = 1 *)
    subst is_vec; cbn.
    destruct (srbc_try_body false rows width leaves out_words mat_id max_arg ro
                (srb_transform plan) (srb_exponential plan) post) as [body|] eqn:Et.
    + injection H as <-.
      destruct (srbc_try_body_proved false rows width leaves out_words mat_id max_arg ro
                  (srb_transform plan) (srb_exponential plan) post body Et) as (prog & Hp & Hb & Hsync).
      subst body. exists prog. split; [exact Hp | split; [reflexivity | exact Hsync]].
    + discriminate.
  - (* vw = 4 *)
    subst is_vec; cbn.
    destruct (srbc_try_body true rows width leaves out_words mat_id max_arg ro
                (srb_transform plan) (srb_exponential plan) post) as [body|] eqn:Et.
    + injection H as <-.
      destruct (srbc_try_body_proved true rows width leaves out_words mat_id max_arg ro
                  (srb_transform plan) (srb_exponential plan) post body Et) as (prog & Hp & Hb & Hsync).
      subst body. exists prog. split; [exact Hp | split; [reflexivity | exact Hsync]].
    + discriminate.
Qed.
