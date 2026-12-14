(** * Verified composite printer for [cta.stable_row/{tail,pipeline}] (KCert #1706 Wave 4) *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import FloatingSoftware.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel StableRowComposite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Inductive srbc_label : Type :=
| SrbcAsyncSyncProved
| SrbcLegacy.

Definition srbc_gateb (is_vec : bool) (rows width leaves out_words : nat)
    (ro : list srbc_ro_desc) (prog : async_mlir_stmt) : bool :=
  srbc_gate is_vec rows width leaves out_words ro prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition srbc_print_body (is_vec : bool) (width leaves : nat) (prog : async_mlir_stmt) : string :=
  bk_print_body (srbc_slots is_vec) leaves (srbc_plan is_vec width leaves)
    async_prim_render normalized_print_type "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition srbc_try_body (is_vec : bool) (rows width leaves out_words mat_id max_arg : nat)
    (ro : list srbc_ro_desc) (transform : stable_program)
    (exp_alg : floating_software_algorithm) (lse_post : option stable_program) : option string :=
  match srbc_prog_opt is_vec rows width leaves out_words mat_id max_arg ro transform exp_alg lse_post with
  | Some prog =>
      if srbc_gateb is_vec rows width leaves out_words ro prog
      then Some (srbc_print_body is_vec width leaves prog)
      else None
  | None => None
  end.

Theorem srbc_try_body_proved :
  forall is_vec rows width leaves out_words mat_id max_arg ro transform exp_alg lse_post text,
  srbc_try_body is_vec rows width leaves out_words mat_id max_arg ro transform exp_alg lse_post = Some text ->
  exists prog,
    srbc_prog_opt is_vec rows width leaves out_words mat_id max_arg ro transform exp_alg lse_post = Some prog /\
    text = srbc_print_body is_vec width leaves prog /\
    forall bo tc,
      bridge_safe (ring_st0g (srbc_slots is_vec) leaves) (solo (bk_trace leaves bo tc prog)) /\
      thread_settled (bk_trace leaves bo tc prog).
Proof.
  intros is_vec rows width leaves out_words mat_id max_arg ro transform exp_alg lse_post text H.
  unfold srbc_try_body in H.
  set (po := srbc_prog_opt is_vec rows width leaves out_words mat_id max_arg ro transform exp_alg lse_post) in *.
  destruct po as [prog|] eqn:Ep; [|discriminate].
  destruct (srbc_gateb is_vec rows width leaves out_words ro prog) eqn:Eg; [|discriminate].
  injection H as <-. exists prog. split; [reflexivity|]. split; [reflexivity|].
  unfold srbc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (srbc_gate_one_role is_vec rows width leaves out_words ro prog Eg).
Qed.
