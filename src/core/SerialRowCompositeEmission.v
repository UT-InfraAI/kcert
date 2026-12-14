(** * Proved composite emission for [cta.stable_row/serial_residual] (KCert #1706 Wave 4) *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf OrderedSerialRowReduction.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncBarrierKernel SerialRowComposite.
From Kcert.Emit Require Import NormalizedPrinter SerialRowCompositePrinter.
From Kcert.Core Require Import NativeKernelModule WgmmaWidePointwiseFusion WgmmaStridedReductionFusion
  WgmmaSerialRowPipeline.
Import ListNotations.
Open Scope string_scope.

Definition osrpc_views (plan : osrp_plan) : list osrpc_view_desc :=
  map (fun '(v, arg) => (gfw_view_id v, arg, gfw_view_words v)) (osrp_column_reads plan).

Definition osrpc_arguments_sig (plan : osrp_plan) : list string :=
  let args := [normalized_ssa 0 ++ ": " ++ osrp_matrix_type plan;
               normalized_ssa 1 ++ ": " ++ osrp_matrix_type plan;
               normalized_ssa 2 ++ ": " ++ osrp_matrix_type plan;
               normalized_ssa 3 ++ ": index"] in
  let views := map (fun '(view, arg) => normalized_ssa arg ++ ": " ++ gfw_view_type view)
                   (osrp_column_reads plan) in
  (args ++ views)%list.

Definition osrpc_labelled_native (plan : osrp_plan) : option (osrpc_label * string) :=
  let base := osrp_base plan in
  let final := osrp_final plan in
  let leaf := gr_leaf base in
  let source := osr_syntax final in
  let rows := osrp_rows plan in
  let width := osrp_width plan in
  let leaves := gr_leaves base in
  let steps := gr_steps base in
  let threads := osrp_threads plan in
  let views := osrpc_views plan in
  match osrpc_try_body rows width leaves steps threads views
          (wf_root (sr_syntax leaf)) (sr_instructions leaf) (sr_dot leaf) (sr_column leaf) (sr_value leaf)
          (wf_root source) (osr_epilogue final) (osr_sum final) (wf_value source) with
  | Some body =>
      Some (OsrpcAsyncSyncProved,
            wgn_native_module osrp_entry (osrpc_arguments_sig plan) rows threads "" body)
  | None => None
  end.

Theorem osrpc_emit_proved : forall plan out,
  osrpc_labelled_native plan = Some (OsrpcAsyncSyncProved, out) ->
  let base := osrp_base plan in
  let final := osrp_final plan in
  let leaf := gr_leaf base in
  let source := osr_syntax final in
  let rows := osrp_rows plan in
  let width := osrp_width plan in
  let leaves := gr_leaves base in
  let steps := gr_steps base in
  let threads := osrp_threads plan in
  let views := osrpc_views plan in
  exists prog,
    osrpc_prog_opt rows width leaves steps threads views
      (wf_root (sr_syntax leaf)) (sr_instructions leaf) (sr_dot leaf) (sr_column leaf) (sr_value leaf)
      (wf_root source) (osr_epilogue final) (osr_sum final) (wf_value source) = Some prog /\
    out = wgn_native_module osrp_entry (osrpc_arguments_sig plan) rows threads ""
            (osrpc_print_body leaves threads prog) /\
    forall bo tc,
      bridge_safe (ring_st0g osrpc_slots threads) (solo (bk_trace threads bo tc prog)) /\
      thread_settled (bk_trace threads bo tc prog).
Proof.
  intros plan out H base final leaf source rows width leaves steps threads views.
  unfold osrpc_labelled_native in H. fold base final leaf source rows width leaves steps threads views in H.
  destruct (osrpc_try_body rows width leaves steps threads views
              (wf_root (sr_syntax leaf)) (sr_instructions leaf) (sr_dot leaf) (sr_column leaf) (sr_value leaf)
              (wf_root source) (osr_epilogue final) (osr_sum final) (wf_value source)) as [body|] eqn:Et.
  - injection H as <-.
    destruct (osrpc_try_body_proved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ body Et) as (prog & Hp & Hb & Hsync).
    subst body. exists prog. split; [exact Hp | split; [reflexivity | exact Hsync]].
  - discriminate.
Qed.

Theorem osrpc_bind_emit_proved :
  forall target gemm leaf final residual powers normals grid leaves order threads plan out,
  osrp_bind target gemm leaf final residual powers normals grid leaves order threads = Some plan ->
  osrpc_labelled_native plan = Some (OsrpcAsyncSyncProved, out) ->
  let base := osrp_base plan in
  let fin := osrp_final plan in
  let lf := gr_leaf base in
  let source := osr_syntax fin in
  let rows := osrp_rows plan in
  let width := osrp_width plan in
  let lvs := gr_leaves base in
  let steps := gr_steps base in
  let th := osrp_threads plan in
  let views := osrpc_views plan in
  exists prog,
    osrpc_prog_opt rows width lvs steps th views
      (wf_root (sr_syntax lf)) (sr_instructions lf) (sr_dot lf) (sr_column lf) (sr_value lf)
      (wf_root source) (osr_epilogue fin) (osr_sum fin) (wf_value source) = Some prog /\
    out = wgn_native_module osrp_entry (osrpc_arguments_sig plan) rows th ""
            (osrpc_print_body lvs th prog) /\
    forall bo tc,
      bridge_safe (ring_st0g osrpc_slots th) (solo (bk_trace th bo tc prog)) /\
      thread_settled (bk_trace th bo tc prog).
Proof.
  intros target gemm leaf final residual powers normals grid leaves order threads plan out _ H.
  exact (osrpc_emit_proved plan out H).
Qed.
