(** * Dense FP32 views of a [loop.map_group_pipeline] kernel thread (#1639 step 3b).
    Every view bound in a thread's initial environment is a dense rank-one FP32 view ([StoreEvents.gp_dense32]):
    the arguments by [PassCheck.gpf_flat] and their runtime type checks, the workgroup copies by
    [Candidate.gp_declaration] (Store32, extent [SZ], stride 1). Hence [gp_entry_dense] (the side condition of
    [StoreEvents.gp_event_word]) and [gp_entry_views] ([environment_views descriptor_injective], fixed views). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR FloatingBits.
From Kcert.Spec.machine Require Import RankedLayout ByteEncoding Memref KernelArguments StaticAttributions FixedViews PhaseAdmission.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate PassCheck StoreEvents.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_flat_binding_dense : forall iw ty b d, gp_flat_typeb ty = true -> runtime_binding_check iw ty b = true ->
  runtime_view_layout b = Some d -> exists E, gp_dense32 d E.
Proof.
  intros iw ty b d Flat Check Lay.
  destruct ty as [t|c|f|f c]; cbn [gp_flat_typeb] in Flat; try discriminate.
  - destruct b; cbn in Check, Lay; discriminate.
  - destruct f; try discriminate.
    destruct b as [|d'|fv|f' d']; cbn [runtime_binding_check] in Check; try discriminate.
    apply runtime_floating_memref_binding_spec in Check as [_ [_ Cast]].
    cbn in Lay; injection Lay as <-.
    destruct (memref_cast_type_guarantee _ _ _ _ Cast) as [_ [_ [W [_ [_ [Ex [St _]]]]]]].
    apply andb_true_iff in Flat as [Ew Rest].
    destruct (constraint_extents c) as [|[e|] [|]]; try discriminate.
    destruct (constraint_strides c) as [|[s|] [|]]; try discriminate.
    apply Z.eqb_eq in Rest; subst s.
    apply known_dimensions_single in Ex, St.
    exists e; split; [|split; [exact Ex|exact St]].
    rewrite W; destruct (constraint_element c); cbn in Ew; try discriminate; reflexivity.
Qed.

Lemma gp_args_dense : forall params values arguments id b d,
  runtime_arguments_valid Index64 (map snd params) values -> attach_arguments params values = Returned arguments ->
  (forall p, In p params -> gp_flat_typeb (snd p) = true) ->
  argument_environment arguments id = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E.
Proof.
  induction params as [|[x ty] rest IH]; intros values arguments id b d Valid Attach Flat L Lay.
  - destruct values; cbn [attach_arguments] in Attach; [injection Attach as <-; discriminate|discriminate].
  - destruct values as [|v later]; [discriminate|].
    inversion Valid as [|? ? ? ? Vb Vr]; subst.
    cbn [attach_arguments] in Attach.
    destruct (attach_arguments rest later) as [args'| | | |] eqn:A'; cbn [bind_execution] in Attach; try discriminate.
    injection Attach as <-; unfold argument_environment in L; cbn [lookup_argument argument_identity argument_binding] in L.
    destruct (Nat.eqb id x).
    + injection L as <-; exact (gp_flat_binding_dense Index64 ty v d (Flat (x, ty) (or_introl eq_refl)) Vb Lay).
    + exact (IH later args' id b d Vr A' (fun p I => Flat p (or_intror I)) L Lay).
Qed.

Lemma gp_copy_dense : forall e r, gp_dense32 (attribution_descriptor (gp_declaration e) r) (ge_sz e).
Proof. intros; split; [reflexivity|split; reflexivity]. Qed.

(** A thread's initial environment: arguments outside the workgroup copies, the copies by [gp_declaration]
    ([Thread.gp_thread_entry] gives [frame] and, through [gp_copy_facts], [copies]). *)
Section Entry.
Variables (params:list (nat * runtime_type)) (plan:group_pipeline_plan) (values:list runtime_binding).
Variables (arguments:list kernel_argument) (env0:runtime_environment).
Hypothesis valid : runtime_arguments_valid Index64 (map snd params) values.
Hypothesis attach : attach_arguments params values = Returned arguments.
Hypothesis flat : forall p, In p params -> gp_flat_typeb (snd p) = true.
Hypothesis frame : forall id, ~ In id (map ge_wview (gpp_entriesB plan)) -> env0 id = argument_environment arguments id.
Hypothesis copies : forall e, In e (gpp_entriesB plan) -> exists r,
  env0 (ge_wview e) = Some (FloatingMemrefBinding Binary32 (attribution_descriptor (gp_declaration e) r)).

Theorem gp_entry_dense : forall id b d, env0 id = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E.
Proof.
  intros id b d L Lay.
  destruct (in_dec Nat.eq_dec id (map ge_wview (gpp_entriesB plan))) as [I|N].
  - apply in_map_iff in I as [e [<- Ie]]; destruct (copies e Ie) as [r Er].
    rewrite Er in L; injection L as <-; cbn in Lay; injection Lay as <-.
    exists (ge_sz e); apply gp_copy_dense.
  - rewrite (frame id N) in L; exact (gp_args_dense params values arguments id b d valid attach flat L Lay).
Qed.

Lemma gp_dense_injective : forall d E, gp_dense32 d E -> descriptor_injective d.
Proof.
  intros d E [W [Ex St]] indices other Ci Co Eq.
  rewrite Ex in Ci, Co.
  destruct indices as [|i [|]]; cbn in Ci; try discriminate; [|rewrite andb_false_r in Ci; discriminate].
  destruct other as [|o [|]]; cbn in Co; try discriminate; [|rewrite andb_false_r in Co; discriminate].
  unfold memref_byte_offset in Eq; rewrite W, St in Eq; cbn [dot_indices storage_bytes Z.of_nat] in Eq.
  f_equal; lia.
Qed.

Theorem gp_entry_views : environment_views descriptor_injective env0.
Proof.
  intros id b L; destruct b as [v|d|f|fmt d]; cbn [binding_views]; try exact I;
    destruct (gp_entry_dense id _ d L eq_refl) as [E De]; exact (gp_dense_injective d E De).
Qed.
End Entry.
