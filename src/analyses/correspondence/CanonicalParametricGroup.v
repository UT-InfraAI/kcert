(** * Execute a source inner loop inside a selected participant group.
    The shared scheduler retains each saved outer frame. The group embedding
    retains all parked participant controls and complete memory effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import correspondence.CanonicalParametricIteration collective.CollectiveControlInvariant collective.CollectiveGroupExecution.
Import ListNotations.
Open Scope Z_scope.
Theorem canonical_parametric_frontier_views : forall bound settings P expected first following rest induction body owner owners upper stride cutoff state,
  canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride cutoff state ->
  collective_control_invariant P (fun _ _ _=>True) state.
Proof.
  intros bound settings P expected first following rest induction body owner owners upper stride cutoff state [Es [Hglobal [Eowners Hthreads]]].
  apply Forall_forall;intros thread Hin.
  destruct (proj1 (Forall_forall _ _) Hthreads thread Hin)
    as [context [parent [control [Ethread [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]].
  exists context,control;split;[exact Ethread|];rewrite Es;split;[exact Hcontext|];split;[exact Hviews|exact I].
Qed.
Theorem reference_loop_canonical_group : forall iterations bound settings P expected first following rest induction body owner owners upper stride
    reference_body cutoff group final,
  0<stride -> 0<=cutoff -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  canonical_parametric_executor bound settings P expected first following rest induction body owner upper stride reference_body ->
  canonical_parametric_frontier bound settings P expected first following rest induction body owner owners upper stride cutoff group ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) [] reference_body
    cutoff upper 1 [] (collective_memory group)=Returned ([],final) -> forall state prefix suffix,
  collective_settings group=collective_settings state -> collective_capabilities group=collective_capabilities state ->
  collective_memory group=collective_memory state -> collective_publications group=collective_publications state ->
  collective_threads state=prefix++collective_threads group++suffix ->
  exists schedule events next,run_trace schedule state=Returned (embed_collective_group state prefix suffix next,events) /\
    canonical_parametric_resumed bound settings P expected first following rest owner owners stride next /\ collective_memory next=final.
Proof.
  intros iterations bound settings P expected first following rest induction body owner owners upper stride reference_body cutoff group final
    Hstride Hcutoff Hlast Hunique Hcomplete Hexecute Hfrontier Ebody state prefix suffix Es Ec Em Ep Et.
  destruct (reference_loop_canonical_parametric iterations bound settings P expected first following rest induction body owner owners upper stride
    reference_body cutoff group final Hstride Hcutoff Hlast Hunique Hcomplete Hexecute Hfrontier Ebody)
    as [schedule [events [next [Erun [Hresumed Hmemory]]]]].
  exists (map (shift_group_action (length prefix)) schedule),events,next;split;[|auto].
  eapply advance_trace_group_embed;[|exact Erun|exact Es|exact Ec|exact Em|exact Ep|exact Et].
  eapply fixed_view_trace_advances;[|exact Erun].
  eapply canonical_parametric_frontier_views;exact Hfrontier.
Qed.
