(** * Extracted decidable checkers and soundness theorems for unified pipeline sessions.

    Provides the verified Coq entrypoints called by the OCaml [--worker] core:
    - [program_admit_check] & [program_admit_components_check]
    - [program_reorder_graph_check] & [program_reorder_check]
    - [program_prune_dead_graph_check] & [program_prune_dead_check]
    - [program_same_index_fuse_check]

    Every operational checker inspects the decoded kernel ASTs' actual load/store
    view sets ([region_load_views], [region_store_views]) and proves full
    refinement on all public allocations ([byte_memory_equiv_outside_set])
    via [framework/ProgramSession.v] and [core/PipelineFusion.v]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory NormalizedStructured NormalizedDeclarations StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InitializationEvidence execution.StoreViewFrame.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
From Kcert.Framework Require Import SourceLaunch SourcePipeline SourcePipelineFusion SourcePipelineChain SourcePipelinePruneFusion ProgramSession.
From Kcert.Analyses.samefusion Require Import InlineGuardForm.
From Kcert.Framework Require Import SourcePipelineInlineGuard.
From Kcert.Analyses.samefusion Require Import SameGroupStores.
From Kcert.Framework Require Import SourcePipelineGroupFusion ProgramSessionGroup.
From Kcert.Core Require Import PipelineFusion.
Import ListNotations.

(** ** Mapping decoded SSA view IDs to stage parameter positions and pipeline arguments. *)
Fixpoint find_parameter_position_aux (pos : nat) (params : list (nat * runtime_type)) (id : nat) : option nat :=
  match params with
  | [] => None
  | (pid, _) :: rest => if Nat.eqb pid id then Some pos else find_parameter_position_aux (S pos) rest id
  end.

Definition find_parameter_position (params : list (nat * runtime_type)) (id : nat) : option nat :=
  find_parameter_position_aux 0 params id.

Lemma find_parameter_position_aux_sound : forall params pos id found,
  find_parameter_position_aux pos params id = Some found ->
  (pos <= found)%nat /\ exists ty, nth_error params (found - pos) = Some (id, ty).
Proof.
  induction params as [|[pid ty] rest IH]; intros pos id found H; cbn in H; [discriminate|].
  destruct (Nat.eqb pid id) eqn:E.
  - apply Nat.eqb_eq in E; subst pid; injection H as <-; split; [lia|].
    rewrite Nat.sub_diag; exists ty; reflexivity.
  - destruct (IH (S pos) id found H) as [Hle [ty' Hnth]].
    split; [lia|].
    replace (found - pos)%nat with (S (found - S pos))%nat by lia.
    exists ty'; exact Hnth.
Qed.

Lemma find_parameter_position_sound : forall params id found,
  find_parameter_position params id = Some found ->
  exists ty, nth_error params found = Some (id, ty).
Proof.
  intros params id found H.
  destruct (find_parameter_position_aux_sound params 0 id found H) as [_ [ty Hnth]].
  rewrite Nat.sub_0_r in Hnth; exists ty; exact Hnth.
Qed.

(** Collect the pipeline argument indices accessed by a list of SSA view IDs. *)
Fixpoint views_pipeline_arguments (params : list (nat * runtime_type))
  (bindings : list source_pipeline_argument) (views : list nat) : option (list nat) :=
  match views with
  | [] => Some []
  | v :: rest =>
      match find_parameter_position params v with
      | Some pos =>
          match nth_error bindings pos, views_pipeline_arguments params bindings rest with
          | Some (PipelineArgument k), Some tail => Some (k :: tail)
          | _, _ => None
          end
      | None => None
      end
  end.

Definition component_store_pipeline_args target (c : source_pipeline_component target) : option (list nat) :=
  let k := pipeline_component_kernel target c in
  views_pipeline_arguments (decoded_function_parameters k) (pipeline_arguments _ c)
    (region_store_views (decoded_body (decoded_function_region k))).

Definition component_load_pipeline_args target (c : source_pipeline_component target) : option (list nat) :=
  let k := pipeline_component_kernel target c in
  views_pipeline_arguments (decoded_function_parameters k) (pipeline_arguments _ c)
    (region_load_views (decoded_body (decoded_function_region k))).

(** Connecting [attach_arguments] + [argument_environment] to [nth_error] on stage values. *)
Lemma attach_arguments_nth : forall params values attached pos id ty,
  attach_arguments params values = Returned attached ->
  nth_error params pos = Some (id, ty) ->
  exists val, nth_error values pos = Some val /\
    nth_error attached pos = Some {| argument_identity := id; argument_type := ty; argument_binding := val |}.
Proof.
  induction params as [|[pid pty] prest IH]; intros [|v vrest] attached pos id ty Hatt Hnth;
    cbn in Hatt; try discriminate.
  - destruct pos; discriminate.
  - destruct (attach_arguments prest vrest) as [tail|r| |r|r] eqn:Htail; cbn in Hatt; try discriminate.
    injection Hatt as <-.
    destruct pos as [|pos]; cbn in Hnth |- *.
    + injection Hnth as -> ->; exists v; auto.
    + eapply IH; eassumption.
Qed.

Lemma attach_arguments_ids : forall params values attached,
  attach_arguments params values = Returned attached ->
  argument_ids attached = map fst params.
Proof.
  induction params as [|[pid pty] prest IH]; intros [|v vrest] attached Hatt; cbn in Hatt; try discriminate.
  - injection Hatt as <-; reflexivity.
  - destruct (attach_arguments prest vrest) as [tail|r| |r|r] eqn:Htail; cbn in Hatt; try discriminate.
    injection Hatt as <-; cbn; f_equal; eapply IH; exact Htail.
Qed.

Lemma views_pipeline_arguments_in : forall params bindings views args v,
  views_pipeline_arguments params bindings views = Some args ->
  In v views ->
  exists pos k,
    find_parameter_position params v = Some pos /\
    nth_error bindings pos = Some (PipelineArgument k) /\
    In k args.
Proof.
  intros params bindings views; induction views as [|h t IH]; intros args v H Hin; [contradiction|].
  cbn in H.
  destruct (find_parameter_position params h) as [pos|] eqn:Hpos; [|discriminate].
  destruct (nth_error bindings pos) as [[k|z]|] eqn:Hbind; [|discriminate|discriminate].
  destruct (views_pipeline_arguments params bindings t) as [tail|] eqn:Htail; [|discriminate].
  injection H as <-.
  destruct Hin as [->|Hin].
  - exists pos, k; repeat split; [exact Hpos|exact Hbind|left; reflexivity].
  - destruct (IH tail v eq_refl Hin) as [pos' [k' [Hp [Hb Hink]]]].
    exists pos', k'; repeat split; [exact Hp|exact Hb|right; exact Hink].
Qed.

(** Map a list of pipeline argument indices to their runtime allocation IDs. *)
Fixpoint pipeline_arg_allocations (values : list runtime_binding) (args : list nat) : list nat :=
  match args with
  | [] => []
  | k :: rest =>
      match argument_view values k with
      | Some view => view_allocation view :: pipeline_arg_allocations values rest
      | None => pipeline_arg_allocations values rest
      end
  end.

Lemma pipeline_arg_allocations_in : forall values args k view,
  In k args ->
  argument_view values k = Some view ->
  In (view_allocation view) (pipeline_arg_allocations values args).
Proof.
  intros values args; induction args as [|h t IH]; intros k view Hin Hview; [contradiction|].
  cbn; destruct Hin as [->|Hin].
  - rewrite Hview; left; reflexivity.
  - destruct (argument_view values h); [right|]; exact (IH k view Hin Hview).
Qed.

Lemma pipeline_arg_allocations_spec : forall values args aid,
  In aid (pipeline_arg_allocations values args) ->
  exists k view, In k args /\ argument_view values k = Some view /\ view_allocation view = aid.
Proof.
  intros values args; induction args as [|h t IH]; intros aid Hin; cbn in Hin; [contradiction|].
  destruct (argument_view values h) as [vh|] eqn:Evh.
  - destruct Hin as [<-|Hin].
    + exists h, vh; split; [left; reflexivity|split; [exact Evh|reflexivity]].
    + destruct (IH aid Hin) as [k [v [Hk [Hv Ha]]]].
      exists k, v; split; [right; exact Hk|split; [exact Hv|exact Ha]].
  - destruct (IH aid Hin) as [k [v [Hk [Hv Ha]]]].
    exists k, v; split; [right; exact Hk|split; [exact Hv|exact Ha]].
Qed.

Lemma binding_argument_view : forall values pos binding,
  nth_error values pos = Some binding ->
  forall d, runtime_view_layout binding = Some d ->
  argument_view values pos = Some d.
Proof.
  intros values pos binding Hnth d Hlay; unfold argument_view; rewrite Hnth.
  destruct binding; cbn in Hlay |- *; congruence.
Qed.

(** Helper: every [PipelineArgument k] bound by a valid component whose SSA ID is used
    in a load or store instruction is bound in [argument_environment attached] to a view
    whose allocation is in [pipeline_arg_allocations values ...]. *)
Lemma component_view_binding_alloc : forall target component values stage_args entries attached v pos k,
  pipeline_component_callers target component stage_args entries ->
  bind_pipeline_arguments (pipeline_arguments _ component) values = Some stage_args ->
  attach_arguments (decoded_function_parameters (pipeline_component_kernel target component)) stage_args = Returned attached ->
  find_parameter_position (decoded_function_parameters (pipeline_component_kernel target component)) v = Some pos ->
  nth_error (pipeline_arguments _ component) pos = Some (PipelineArgument k) ->
  forall binding view,
    argument_environment attached v = Some binding ->
    runtime_view_layout binding = Some view ->
    argument_view values k = Some view.
Proof.
  intros target component values stage_args entries attached v pos k Caller Hbind Hatt Hpos Hpb binding view Henv Hlay.
  destruct (pipeline_component_run _ _ _ _ Caller) as [att0 [_ [_ [Hnd [Hatt0 _]]]]].
  rewrite Hatt in Hatt0; injection Hatt0 as <-.
  destruct (find_parameter_position_sound _ _ _ Hpos) as [ty HnthP].
  destruct (attach_arguments_nth _ _ _ _ _ _ Hatt HnthP) as [val [HnthS HnthA]].
  assert (HndA : NoDup (argument_ids attached)) by (rewrite (attach_arguments_ids _ _ _ Hatt); exact Hnd).
  pose proof (lookup_argument_member attached _ HndA (nth_error_In _ _ HnthA)) as Henv'.
  cbn in Henv'; rewrite Henv in Henv'; injection Henv' as ->.
  pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Hbind Hpb) as HnthV.
  cbn [pipeline_argument_value] in HnthV; rewrite HnthS in HnthV.
  eapply binding_argument_view; [symmetry; exact HnthV|exact Hlay].
Qed.

(** Every load/store view parameter in a valid admitted kernel has a memref runtime type. *)
Definition parameter_is_memref_type (ty : runtime_type) : bool :=
  match ty with
  | MemrefType _ | FloatingMemrefType _ _ => true
  | _ => false
  end.

Definition view_param_memrefb (params : list (nat * runtime_type)) (v : nat) : bool :=
  match find_parameter_position params v with
  | Some pos =>
      match nth_error params pos with
      | Some (_, ty) => parameter_is_memref_type ty
      | None => false
      end
  | None => false
  end.

Lemma runtime_binding_memref_has_view : forall iw ty b,
  parameter_is_memref_type ty = true ->
  runtime_binding_check iw ty b = true ->
  exists d, runtime_view_layout b = Some d.
Proof.
  intros iw ty b Hm Hchk; destruct ty; cbn in Hm; try discriminate;
    destruct b; cbn in Hchk; try discriminate; eexists; reflexivity.
Qed.

Lemma forall2_nth_error : forall {A B : Type} (P : A -> B -> Prop) xs ys pos x y,
  Forall2 P xs ys ->
  nth_error xs pos = Some x ->
  nth_error ys pos = Some y ->
  P x y.
Proof.
  intros A B P xs ys pos x y H; revert pos x y; induction H as [|a b l1 l2 Hab Hl IH];
    intros [|pos] x y Hx Hy; cbn in Hx, Hy; try discriminate.
  - injection Hx as <-; injection Hy as <-; exact Hab.
  - eapply IH; eassumption.
Qed.

Lemma component_views_bound_to_allocs : forall target component values stage_args entries views pargs,
  pipeline_component_callers target component stage_args entries ->
  bind_pipeline_arguments (pipeline_arguments _ component) values = Some stage_args ->
  views_pipeline_arguments (decoded_function_parameters (pipeline_component_kernel target component))
    (pipeline_arguments _ component) views = Some pargs ->
  forallb (view_param_memrefb (decoded_function_parameters (pipeline_component_kernel target component))) views = true ->
  forall attached,
    attach_arguments (decoded_function_parameters (pipeline_component_kernel target component)) stage_args = Returned attached ->
    forall v, In v views ->
      exists binding d,
        argument_environment attached v = Some binding /\
        runtime_view_layout binding = Some d /\
        In (view_allocation d) (pipeline_arg_allocations values pargs).
Proof.
  intros target component values stage_args entries views pargs Caller Hbind Hvp Hmem attached Hatt v Hv.
  destruct (pipeline_component_run _ _ _ _ Caller) as [att0 [_ [_ [Hnd [Hatt0 [Hcontract _]]]]]].
  rewrite Hatt in Hatt0; injection Hatt0 as <-.
  destruct (views_pipeline_arguments_in _ _ _ _ _ Hvp Hv) as [pos [k [Hpos [Hpb Hink]]]].
  destruct (find_parameter_position_sound _ _ _ Hpos) as [ty HnthP].
  destruct (attach_arguments_nth _ _ _ _ _ _ Hatt HnthP) as [val [HnthS HnthA]].
  assert (HndA : NoDup (argument_ids attached)) by (rewrite (attach_arguments_ids _ _ _ Hatt); exact Hnd).
  pose proof (lookup_argument_member attached _ HndA (nth_error_In _ _ HnthA)) as Henv.
  cbn in Henv.
  rewrite forallb_forall in Hmem; specialize (Hmem v Hv); unfold view_param_memrefb in Hmem.
  rewrite Hpos, HnthP in Hmem.
  destruct Hcontract as [Htypes _].
  assert (HnthTy : nth_error (map snd (decoded_function_parameters (pipeline_component_kernel target component))) pos = Some ty).
  { rewrite nth_error_map, HnthP; reflexivity. }
  pose proof (forall2_nth_error _ _ _ _ _ _ Htypes HnthTy HnthS) as Hchk.
  destruct (runtime_binding_memref_has_view _ _ _ Hmem Hchk) as [d Hlay].
  exists val, d; repeat split; try assumption.
  pose proof (component_view_binding_alloc _ _ _ _ _ _ _ _ _ Caller Hbind Hatt Hpos Hpb val d Henv Hlay) as Hview.
  eapply pipeline_arg_allocations_in; eassumption.
Qed.

(** Pairwise separation check between two lists of pipeline argument indices. *)
Definition arg_lists_separatedb (seps : list (nat * nat)) (xs ys : list nat) : bool :=
  forallb (fun x => forallb (fun y => pair_in_separationsb seps x y) ys) xs.

Lemma arg_lists_separated_allocs : forall values seps xs ys,
  Forall (argument_separation values) seps ->
  arg_lists_separatedb seps xs ys = true ->
  forall id, In id (pipeline_arg_allocations values xs) -> ~ In id (pipeline_arg_allocations values ys).
Proof.
  intros values seps xs ys Hseps Hchk id Hx Hy.
  destruct (pipeline_arg_allocations_spec _ _ _ Hx) as [kx [vx [Hkx [Hvx Hax]]]].
  destruct (pipeline_arg_allocations_spec _ _ _ Hy) as [ky [vy [Hky [Hvy Hay]]]].
  unfold arg_lists_separatedb in Hchk; rewrite forallb_forall in Hchk.
  specialize (Hchk kx Hkx); rewrite forallb_forall in Hchk; specialize (Hchk ky Hky).
  apply pair_in_separationsb_spec in Hchk; rewrite Forall_forall in Hseps.
  destruct Hchk as [Hin|Hin]; specialize (Hseps _ Hin); destruct Hseps as [l [r [Hl [Hr Hneq]]]]; cbn in Hl, Hr.
  - rewrite Hvx in Hl; rewrite Hvy in Hr; injection Hl as <-; injection Hr as <-; congruence.
  - rewrite Hvy in Hl; rewrite Hvx in Hr; injection Hl as <-; injection Hr as <-; congruence.
Qed.

(** ** 1. [program_admit_check]: pipeline well-formedness + derived contracts/provenance + bound check. *)
Definition program_admit_check (prog : pipeline_program) : bool :=
  pipeline_program_wfb prog &&
  forallb (fun call => match derive_stage_contract prog call with Some _ => true | None => false end)
    (pp_stages prog) &&
  forallb (fun idx => match derive_stage_producers prog idx with Some _ => true | None => false end)
    (seq 0 (List.length (pp_stages prog))).

Theorem program_admit_check_sound : forall prog,
  program_admit_check prog = true ->
  pipeline_program_wfb prog = true /\
  NoDup (map psc_id (pp_stages prog)) /\
  NoDup (internal_alloc_ids (pp_buffers prog)) /\
  (forall call, In call (pp_stages prog) -> exists schema, derive_stage_contract prog call = Some schema) /\
  (forall idx, (idx < List.length (pp_stages prog))%nat -> exists prods, derive_stage_producers prog idx = Some prods).
Proof.
  intros prog H; unfold program_admit_check in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[Hwf Hcon] Hprod].
  repeat split.
  - exact Hwf.
  - apply pipeline_program_wf_unique_stage_ids; exact Hwf.
  - apply pipeline_program_wf_unique_internal_ids; exact Hwf.
  - intros call Hin; rewrite forallb_forall in Hcon; specialize (Hcon call Hin).
    destruct (derive_stage_contract prog call) as [s|]; [exists s; reflexivity|discriminate].
  - intros idx Hlt; rewrite forallb_forall in Hprod.
    assert (Hin : In idx (seq 0 (List.length (pp_stages prog)))) by (apply in_seq; lia).
    specialize (Hprod idx Hin).
    destruct (derive_stage_producers prog idx) as [p|]; [exists p; reflexivity|discriminate].
Qed.

Definition program_admit_components_check target (prog : pipeline_program)
  (components : list (source_pipeline_component target))
  (values : list runtime_binding) (entries : list allocation_entry)
  (evidence : initialization_evidence entries) : bool :=
  program_admit_check prog &&
  Nat.eqb (List.length components) (List.length (pp_stages prog)) &&
  source_pipeline_bound_check target components values entries evidence.

Theorem program_admit_components_check_sound : forall target prog components values entries evidence internal_allocs,
  program_admit_components_check target prog components values entries evidence = true ->
  pipeline_program_wfb prog = true /\
  exists arguments,
    source_pipeline_arguments target components values = Some arguments /\
    source_pipeline_callers target components arguments entries /\
    (exists memory, source_pipeline_outcome target true components arguments entries memory) /\
    (forall memory, source_pipeline_outcome target true components arguments entries memory ->
      exists original,
        source_pipeline_outcome target false components arguments entries original /\
        byte_memory_equiv_outside_set internal_allocs original memory).
Proof.
  intros target prog components values entries evidence internal_allocs H.
  unfold program_admit_components_check in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[Hadm _] Hbound].
  destruct (program_admit_check_sound prog Hadm) as [Hwf _].
  destruct (source_pipeline_bound_check_sound _ _ _ _ _ Hbound) as [args [Hargs [Hcallers [Hcomp Href]]]].
  split; [exact Hwf|].
  exists args; repeat split; try assumption.
  intros memory Hout; exists memory; split; [apply Href; exact Hout|apply byte_memory_equiv_outside_set_refl].
Qed.

(** ** 2. [program_reorder_check]: graph-level and component-level adjacent reorder checks. *)
Fixpoint swap_adjacent_at {A : Type} (pos : nat) (xs : list A) : option (list A) :=
  match pos, xs with
  | O, a :: b :: rest => Some (b :: a :: rest)
  | S n, x :: rest => option_map (cons x) (swap_adjacent_at n rest)
  | _, _ => None
  end.

Definition program_reorder_graph_check (prog : pipeline_program) (pos : nat) : option pipeline_program :=
  match nth_error (pp_stages prog) pos, nth_error (pp_stages prog) (S pos) with
  | Some s1, Some s2 =>
      if stages_independentb prog s1 s2 then
        match swap_adjacent_at pos (pp_stages prog) with
        | Some stages' =>
            Some {| pp_public_arity := pp_public_arity prog;
                    pp_buffers := pp_buffers prog;
                    pp_public_buffers := pp_public_buffers prog;
                    pp_scalars := pp_scalars prog;
                    pp_separations := pp_separations prog;
                    pp_stages := stages' |}
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition component_views_memrefb target (c : source_pipeline_component target) : bool :=
  let k := pipeline_component_kernel target c in
  let params := decoded_function_parameters k in
  let body := decoded_body (decoded_function_region k) in
  forallb (view_param_memrefb params) (region_store_views body) &&
  forallb (view_param_memrefb params) (region_load_views body).

Definition program_reorder_check target (c1 c2 : source_pipeline_component target)
  (seps : list (nat * nat)) : bool :=
  component_views_memrefb target c1 &&
  component_views_memrefb target c2 &&
  match component_store_pipeline_args target c1, component_load_pipeline_args target c1,
        component_store_pipeline_args target c2, component_load_pipeline_args target c2 with
  | Some w1, Some r1, Some w2, Some r2 =>
      arg_lists_separatedb seps w1 r2 &&
      arg_lists_separatedb seps r1 w2 &&
      arg_lists_separatedb seps w1 w2
  | _, _, _, _ => false
  end.

Theorem program_reorder_check_sound : forall target internal_allocs prefix c1 c2 suffix
  values vp a1 a2 vs seps entries m_reordered,
  program_reorder_check target c1 c2 seps = true ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  bind_pipeline_arguments (pipeline_arguments _ c1) values = Some a1 ->
  bind_pipeline_arguments (pipeline_arguments _ c2) values = Some a2 ->
  source_pipeline_callers target (prefix ++ [c1; c2] ++ suffix) (vp ++ [a1; a2] ++ vs) entries ->
  source_pipeline_outcome target false (prefix ++ [c2; c1] ++ suffix) (vp ++ [a2; a1] ++ vs) entries m_reordered ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [c1; c2] ++ suffix) (vp ++ [a1; a2] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set internal_allocs m_orig m_reordered.
Proof.
  intros target internal_allocs prefix c1 c2 suffix values vp a1 a2 vs seps entries m_reordered
    Hchk Hseps Hlen Hb1 Hb2 Callers OutReord.
  unfold program_reorder_check in Hchk.
  repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[Hm1 Hm2] Hsep].
  unfold component_views_memrefb in Hm1, Hm2.
  apply Bool.andb_true_iff in Hm1 as [Hms1 Hml1]; apply Bool.andb_true_iff in Hm2 as [Hms2 Hml2].
  destruct (component_store_pipeline_args target c1) as [w1|] eqn:Ew1; [|discriminate].
  destruct (component_load_pipeline_args target c1) as [r1|] eqn:Er1; [|discriminate].
  destruct (component_store_pipeline_args target c2) as [w2|] eqn:Ew2; [|discriminate].
  destruct (component_load_pipeline_args target c2) as [r2|] eqn:Er2; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Hsep; destruct Hsep as [[Hraw Hwar] Hwaw].
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [_ [C1 [C2 _]]].
  eapply (program_reorder_refines target internal_allocs prefix c1 c2 suffix vp a1 a2 vs
    (pipeline_arg_allocations values w1) (pipeline_arg_allocations values w2)
    (pipeline_arg_allocations values r1) (pipeline_arg_allocations values r2) entries m_reordered);
    try assumption.
  - intros att Hatt v Hv.
    eapply component_views_bound_to_allocs; [exact C1|exact Hb1|exact Ew1|exact Hms1|exact Hatt|exact Hv].
  - intros att Hatt v Hv.
    destruct (component_views_bound_to_allocs _ _ _ _ _ _ _ C1 Hb1 Er1 Hml1 att Hatt v Hv) as [b [d [Eb [El Hin]]]].
    exists b, d; repeat split; [exact Eb|exact El|intro Hnot; exact (Hnot Hin)].
  - intros att Hatt v Hv.
    eapply component_views_bound_to_allocs; [exact C2|exact Hb2|exact Ew2|exact Hms2|exact Hatt|exact Hv].
  - intros att Hatt v Hv.
    destruct (component_views_bound_to_allocs _ _ _ _ _ _ _ C2 Hb2 Er2 Hml2 att Hatt v Hv) as [b [d [Eb [El Hin]]]].
    exists b, d; repeat split; [exact Eb|exact El|intro Hnot; exact (Hnot Hin)].
  - eapply arg_lists_separated_allocs; eassumption.
  - eapply arg_lists_separated_allocs; eassumption.
  - eapply arg_lists_separated_allocs; eassumption.
Qed.

(** ** 3. [program_prune_dead_check]: graph-level and component-level dead-stage pruning checks. *)
Fixpoint remove_at {A : Type} (pos : nat) (xs : list A) : option (list A) :=
  match pos, xs with
  | O, _ :: rest => Some rest
  | S n, x :: rest => option_map (cons x) (remove_at n rest)
  | _, _ => None
  end.

Definition program_prune_dead_graph_check (prog : pipeline_program) (pos : nat) : option pipeline_program :=
  match nth_error (pp_stages prog) pos with
  | Some call =>
      let later := skipn (S pos) (pp_stages prog) in
      if stage_is_internal_deadb prog call later then
        match remove_at pos (pp_stages prog) with
        | Some stages' =>
            Some {| pp_public_arity := pp_public_arity prog;
                    pp_buffers := pp_buffers prog;
                    pp_public_buffers := pp_public_buffers prog;
                    pp_scalars := pp_scalars prog;
                    pp_separations := pp_separations prog;
                    pp_stages := stages' |}
        | None => None
        end
      else None
  | None => None
  end.

Definition component_loads_separated_fromb target (seps : list (nat * nat)) (writes : list nat)
  (c : source_pipeline_component target) : bool :=
  component_views_memrefb target c &&
  match component_load_pipeline_args target c with
  | Some reads => arg_lists_separatedb seps writes reads
  | None => false
  end.

Definition program_prune_dead_check target (c : source_pipeline_component target)
  (later : list (source_pipeline_component target))
  (internal_args : list nat) (seps : list (nat * nat)) : bool :=
  component_views_memrefb target c &&
  match component_store_pipeline_args target c with
  | Some writes =>
      forallb (fun w => existsb (Nat.eqb w) internal_args) writes &&
      forallb (component_loads_separated_fromb target seps writes) later
  | None => false
  end.

Lemma pipeline_loads_avoid_from_sep : forall target suffix values vs entries seps writes,
  Forall (argument_separation values) seps ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target suffix vs entries ->
  forallb (component_loads_separated_fromb target seps writes) suffix = true ->
  pipeline_loads_avoid target suffix vs (fun id => In id (pipeline_arg_allocations values writes)).
Proof.
  intros target suffix; induction suffix as [|c rest IH]; intros values [|a vs] entries seps writes
    Hseps Hargs Callers Hchk; cbn in Hargs; try discriminate; try contradiction.
  - exact I.
  - destruct (bind_pipeline_arguments (pipeline_arguments _ c) values) as [a'|] eqn:Hba; [|discriminate].
    destruct (source_pipeline_arguments target rest values) as [vs'|] eqn:Hvs; [|discriminate].
    injection Hargs as <- <-.
    cbn in Hchk; apply Bool.andb_true_iff in Hchk as [Hc Hrest].
    destruct Callers as [Cc Crest].
    split.
    + unfold component_loads_separated_fromb in Hc; apply Bool.andb_true_iff in Hc as [Hmem Hsep].
      unfold component_views_memrefb in Hmem; apply Bool.andb_true_iff in Hmem as [_ Hml].
      destruct (component_load_pipeline_args target c) as [reads|] eqn:Ereads; [|discriminate].
      intros att Hatt v Hv.
      destruct (component_views_bound_to_allocs _ _ _ _ _ _ _ Cc Hba Ereads Hml att Hatt v Hv) as [b [d [Eb [El Hin]]]].
      exists b, d; split; [exact Eb|split; [exact El|]].
      intro Hw; exact (arg_lists_separated_allocs _ _ _ _ Hseps Hsep _ Hw Hin).
    + eapply IH; eassumption.
Qed.

Theorem program_prune_dead_check_sound : forall target prefix c suffix values vp a vs
  internal_args seps entries m_pruned,
  program_prune_dead_check target c suffix internal_args seps = true ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  bind_pipeline_arguments (pipeline_arguments _ c) values = Some a ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target (prefix ++ c :: suffix) (vp ++ a :: vs) entries ->
  source_pipeline_outcome target false (prefix ++ suffix) (vp ++ vs) entries m_pruned ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ c :: suffix) (vp ++ a :: vs) entries m_orig /\
    byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m_orig m_pruned.
Proof.
  intros target prefix c suffix values vp a vs internal_args seps entries m_pruned
    Hchk Hseps Hlen Hba Hvs Callers OutPruned.
  unfold program_prune_dead_check in Hchk; apply Bool.andb_true_iff in Hchk as [Hmem Hrest].
  unfold component_views_memrefb in Hmem; apply Bool.andb_true_iff in Hmem as [Hms _].
  destruct (component_store_pipeline_args target c) as [writes|] eqn:Ewrites; [|discriminate].
  apply Bool.andb_true_iff in Hrest as [Hint Hlater].
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [_ [Cc CSuf]].
  eapply (program_prune_dead_refines target (pipeline_arg_allocations values internal_args)
    prefix c suffix vp a vs (pipeline_arg_allocations values writes) entries m_pruned);
    try assumption.
  - intros att Hatt v Hv.
    eapply component_views_bound_to_allocs; [exact Cc|exact Hba|exact Ewrites|exact Hms|exact Hatt|exact Hv].
  - intros id Hin.
    destruct (pipeline_arg_allocations_spec _ _ _ Hin) as [k [view [Hkw [Hv Ha]]]].
    rewrite forallb_forall in Hint; specialize (Hint k Hkw); apply existsb_exists in Hint as [k' [Hk' Heq]].
    apply Nat.eqb_eq in Heq; subst k' id.
    eapply pipeline_arg_allocations_in; eassumption.
  - eapply pipeline_loads_avoid_from_sep; eassumption.
Qed.

(** ** 4. [program_same_index_fuse_check]: wraps [pipeline_fusion_check3] & [pipeline_fusion_inplace_check3]
    for keep, inplace, and internal-intermediate drop inside a full session pipeline. *)
Inductive program_fuse_mode :=
  | ProgramFuseKeep
  | ProgramFuseDrop
  | ProgramFuseInplace.

Definition program_same_index_fuse_check target (cA cB cF : source_pipeline_component target)
  (mode : program_fuse_mode) (later : list (source_pipeline_component target))
  (internal_args : list nat) (seps : list (nat * nat)) : option nat :=
  match mode with
  | ProgramFuseKeep =>
      pipeline_fusion_check3 target cA cB cF true later
  | ProgramFuseInplace =>
      pipeline_fusion_inplace_check3 target cA cB cF
  | ProgramFuseDrop =>
      match pipeline_fusion_check3 target cA cB cF false later with
      | Some pos =>
          match nth_error (pipeline_arguments _ cA) pos with
          | Some (PipelineArgument k) =>
              if existsb (Nat.eqb k) internal_args &&
                 forallb (component_loads_separated_fromb target seps [k]) later
              then Some pos
              else None
          | _ => None
          end
      | None => None
      end
  end.

Theorem program_same_index_fuse_check_sound : forall target prefix cA cB cF suffix mode
  position values vp aA aB aF vs internal_args seps entries m_fused,
  program_same_index_fuse_check target cA cB cF mode suffix internal_args seps = Some position ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  source_pipeline_arguments target [cA; cB] values = Some [aA; aB] ->
  bind_pipeline_arguments (pipeline_arguments _ cF) values = Some aF ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries ->
  pipeline_component_callers target cF aF entries ->
  source_pipeline_outcome target false (prefix ++ cF :: suffix) (vp ++ aF :: vs) entries m_fused ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m_orig m_fused.
Proof.
  intros target prefix cA cB cF suffix mode position values vp aA aB aF vs internal_args seps entries m_fused
    Hchk Hseps Hlen Hab Haf Hvs Callers CF OutFused.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [_ [CA [CB CSuf]]].
  destruct mode; unfold program_same_index_fuse_check in Hchk.
  - (* ProgramFuseKeep *)
    eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
      prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
    intros e mF CAe CBe CFe OutFe.
    destruct (pipeline_fusion_check3_sound target cA cB cF true suffix position values e aA aB aF mF
      Hchk Hab Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [_ [OutAB [_ Heq]]]].
    exists mAB; split; assumption.
  - (* ProgramFuseDrop *)
    destruct (pipeline_fusion_check3 target cA cB cF false suffix) as [pos|] eqn:Hfus; [|discriminate].
    destruct (nth_error (pipeline_arguments _ cA) pos) as [[k|z]|] eqn:Hpb; [|discriminate|discriminate].
    destruct (existsb (Nat.eqb k) internal_args && forallb (component_loads_separated_fromb target seps [k]) suffix)
      eqn:Hcond; [|discriminate].
    injection Hchk as <-.
    apply Bool.andb_true_iff in Hcond as [HkInt Hlater].
    (* Extract the view allocation of k from [cA; cB] arguments *)
    cbn [source_pipeline_arguments] in Hab.
    destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [aA'|] eqn:Hba; [|discriminate].
    destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB'|] eqn:Hbb; [|discriminate].
    injection Hab as H1; inversion H1; subst aA' aB'.
    assert (Hab' : source_pipeline_arguments target [cA; cB] values = Some [aA; aB]).
    { cbn; rewrite Hba, Hbb; reflexivity. }
    (* Obtain the dropped allocation ID from aA at position pos *)
    destruct (source_stage_outcome_exists _ _ _ _ _ _ CF) as [mF0 OutF0].
    destruct (pipeline_fusion_check3_sound target cA cB cF false suffix pos values entries aA aB aF mF0
      Hfus Hab' Haf (conj CA (conj CB I)) CF OutF0) as [_ [view [_ [HviewA _]]]].
    assert (HviewK : argument_view values k = Some view).
    { pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Hba Hpb) as Hnth.
      cbn [pipeline_argument_value] in Hnth.
      unfold argument_view in HviewA |- *; rewrite <- Hnth; exact HviewA. }
    eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
      prefix cA cB cF suffix vp aA aB aF vs (Some (view_allocation view)) entries m_fused); try assumption.
    + intros e mF CAe CBe CFe OutFe.
      destruct (pipeline_fusion_check3_sound target cA cB cF false suffix pos values e aA aB aF mF
        Hfus Hab' Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [view' [OutAB [HviewA' Hout]]]].
      rewrite HviewA in HviewA'; injection HviewA' as <-.
      exists mAB; split; [exact OutAB|split; [|exact Hout]].
      apply existsb_exists in HkInt as [k' [Hk' Heq]]; apply Nat.eqb_eq in Heq; subst k'.
      eapply pipeline_arg_allocations_in; eassumption.
    + pose proof (pipeline_loads_avoid_from_sep target suffix values vs entries seps [k] Hseps Hvs CSuf Hlater) as Hla.
      cbn in Hla; rewrite HviewK in Hla.
      clear - Hla.
      induction suffix as [|c rest IH] in vs, Hla |- *; destruct vs as [|a vs]; try contradiction; [exact I|].
      destruct Hla as [Hc Hrest]; split; [|apply IH; exact Hrest].
      intros att Hatt v Hv; destruct (Hc att Hatt v Hv) as [b [d [Eb [El Hnot]]]].
      exists b, d; repeat split; [exact Eb|exact El|intro Heq; apply Hnot; left; symmetry; exact Heq].
  - (* ProgramFuseInplace *)
    eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
      prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
    intros e mF CAe CBe CFe OutFe.
    destruct (pipeline_fusion_inplace_check3_sound target cA cB cF position values e aA aB aF mF
      Hchk Hab Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [_ [OutAB [_ Heq]]]].
    exists mAB; split; assumption.
Qed.

(** ** 5. Verified AST-level buffer footprint checks (root separations + same-root subview slices).
    These inspect the decoded Coq kernel AST's actual [region_load_views] and [region_store_views],
    so untrusted JSON [psc_reads]/[psc_writes] are never trusted even when [SubviewSlice] exists. *)
Definition program_reorder_ast_buffers_check target (prog : pipeline_program)
  (c1 c2 : source_pipeline_component target) : bool :=
  pipeline_program_wfb prog &&
  component_views_memrefb target c1 &&
  component_views_memrefb target c2 &&
  match component_store_pipeline_args target c1, component_load_pipeline_args target c1,
        component_store_pipeline_args target c2, component_load_pipeline_args target c2 with
  | Some w1, Some r1, Some w2, Some r2 =>
      buffer_lists_disjointb prog w1 r2 &&
      buffer_lists_disjointb prog r1 w2 &&
      buffer_lists_disjointb prog w1 w2
  | _, _, _, _ => false
  end.

Theorem program_reorder_ast_buffers_check_sound : forall target prog c1 c2,
  program_reorder_ast_buffers_check target prog c1 c2 = true ->
  pipeline_program_wfb prog = true /\
  component_views_memrefb target c1 = true /\
  component_views_memrefb target c2 = true /\
  exists w1 r1 w2 r2,
    component_store_pipeline_args target c1 = Some w1 /\
    component_load_pipeline_args target c1 = Some r1 /\
    component_store_pipeline_args target c2 = Some w2 /\
    component_load_pipeline_args target c2 = Some r2 /\
    (forall b1 b2, In b1 w1 -> In b2 r2 -> buffers_disjointb prog b1 b2 = true) /\
    (forall b1 b2, In b1 r1 -> In b2 w2 -> buffers_disjointb prog b1 b2 = true) /\
    (forall b1 b2, In b1 w1 -> In b2 w2 -> buffers_disjointb prog b1 b2 = true).
Proof.
  intros target prog c1 c2 H.
  unfold program_reorder_ast_buffers_check in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[[Hwf Hm1] Hm2] Hdisj].
  destruct (component_store_pipeline_args target c1) as [w1|] eqn:Ew1; [|discriminate].
  destruct (component_load_pipeline_args target c1) as [r1|] eqn:Er1; [|discriminate].
  destruct (component_store_pipeline_args target c2) as [w2|] eqn:Ew2; [|discriminate].
  destruct (component_load_pipeline_args target c2) as [r2|] eqn:Er2; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Hdisj; destruct Hdisj as [[Hraw Hwar] Hwaw].
  repeat split; try assumption.
  exists w1, r1, w2, r2; repeat split; try assumption;
    apply buffer_lists_disjointb_spec; assumption.
Qed.

Definition component_loads_buffers_disjoint_fromb target (prog : pipeline_program)
  (writes : list nat) (c : source_pipeline_component target) : bool :=
  component_views_memrefb target c &&
  match component_load_pipeline_args target c with
  | Some reads => buffer_lists_disjointb prog writes reads
  | None => false
  end.

Definition program_prune_dead_ast_buffers_check target (prog : pipeline_program)
  (c : source_pipeline_component target) (later : list (source_pipeline_component target)) : bool :=
  pipeline_program_wfb prog &&
  component_views_memrefb target c &&
  match component_store_pipeline_args target c with
  | Some writes =>
      forallb (buffer_is_internalb prog) writes &&
      forallb (component_loads_buffers_disjoint_fromb target prog writes) later
  | None => false
  end.

Theorem program_prune_dead_ast_buffers_check_sound : forall target prog c later,
  program_prune_dead_ast_buffers_check target prog c later = true ->
  pipeline_program_wfb prog = true /\
  component_views_memrefb target c = true /\
  exists writes,
    component_store_pipeline_args target c = Some writes /\
    (forall w, In w writes ->
      exists rb, resolve_buffer (pp_buffers prog) w = Some rb /\ rb_is_internal rb = true) /\
    (forall c', In c' later ->
      component_views_memrefb target c' = true /\
      exists reads,
        component_load_pipeline_args target c' = Some reads /\
        forall w r, In w writes -> In r reads -> buffers_disjointb prog w r = true).
Proof.
  intros target prog c later H.
  unfold program_prune_dead_ast_buffers_check in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[Hwf Hm] Hbody].
  destruct (component_store_pipeline_args target c) as [writes|] eqn:Ew; [|discriminate].
  apply Bool.andb_true_iff in Hbody as [Hint Hlater].
  split; [exact Hwf|split; [exact Hm|]].
  exists writes; split; [reflexivity|split].
  - intros w Hw; rewrite forallb_forall in Hint; specialize (Hint w Hw).
    unfold buffer_is_internalb in Hint.
    destruct (resolve_buffer (pp_buffers prog) w) as [rb|] eqn:Hrb; [|discriminate].
    exists rb; split; [reflexivity|exact Hint].
  - intros c' Hc'; rewrite forallb_forall in Hlater; specialize (Hlater c' Hc').
    unfold component_loads_buffers_disjoint_fromb in Hlater.
    apply Bool.andb_true_iff in Hlater as [Hmc' Hreads].
    destruct (component_load_pipeline_args target c') as [reads|] eqn:Er; [|discriminate].
    split; [exact Hmc'|exists reads; split; [reflexivity|intros w r Hw Hr; eapply (proj1 (buffer_lists_disjointb_spec _ _ _) Hreads); eassumption]].
Qed.

(** ** 6. Phase 2 verified fusion checkers: multi-load + dead-param pruning same-index fusion
    and horizontal sibling loop fusion. *)

Definition program_same_index_fuse_check2 target (cA cB cF : source_pipeline_component target)
    (mode : program_fuse_mode) (later : list (source_pipeline_component target))
    (internal_args : list nat) (seps : list (nat * nat)) : option nat :=
  match program_same_index_fuse_check target cA cB cF mode later internal_args seps with
  | Some pos => Some pos
  | None =>
      match mode with
      | ProgramFuseKeep =>
          same_index_prune_fusable target cA cB cF seps true false
      | ProgramFuseInplace =>
          same_index_prune_fusable target cA cB cF seps false true
      | ProgramFuseDrop =>
          match same_index_prune_fusable target cA cB cF seps false false with
          | Some pos =>
              match nth_error (pipeline_arguments _ cA) pos with
              | Some (PipelineArgument k) =>
                  if existsb (Nat.eqb k) internal_args &&
                     forallb (component_loads_separated_fromb target seps [k]) later
                  then Some pos
                  else None
              | _ => None
              end
          | None =>
              (* guarded producer inlining (form F3g, #1638): any producer bound *)
              match guard_fusable target cA cB cF with
              | Some plan =>
                  match nth_error (pipeline_arguments _ cA) (gp_positionT plan) with
                  | Some (PipelineArgument k) =>
                      if existsb (Nat.eqb k) internal_args &&
                         forallb (component_loads_separated_fromb target seps [k]) later
                      then Some (gp_positionT plan)
                      else None
                  | _ => None
                  end
              | None => None
              end
          end
      end
  end.

Theorem program_same_index_fuse_check2_sound : forall target prefix cA cB cF suffix mode
    position values vp aA aB aF vs internal_args seps entries m_fused,
  program_same_index_fuse_check2 target cA cB cF mode suffix internal_args seps = Some position ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  source_pipeline_arguments target [cA; cB] values = Some [aA; aB] ->
  bind_pipeline_arguments (pipeline_arguments _ cF) values = Some aF ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries ->
  pipeline_component_callers target cF aF entries ->
  source_pipeline_outcome target false (prefix ++ cF :: suffix) (vp ++ aF :: vs) entries m_fused ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m_orig m_fused.
Proof.
  intros target prefix cA cB cF suffix mode position values vp aA aB aF vs internal_args seps entries m_fused
    Hchk Hseps Hlen Hab Haf Hvs Callers CF OutFused.
  unfold program_same_index_fuse_check2 in Hchk.
  destruct (program_same_index_fuse_check target cA cB cF mode suffix internal_args seps) as [pos0|] eqn:Horig.
  - injection Hchk as <-.
    eapply program_same_index_fuse_check_sound; eassumption.
  - destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [_ [CA [CB CSuf]]].
    destruct mode.
    + (* ProgramFuseKeep *)
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
      intros e mF CAe CBe CFe OutFe.
      destruct (same_index_prune_fusion_refines target cA cB cF seps true false position values e aA aB aF mF
        Hchk Hseps Hab Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [view [OutAB [_ Heq]]]].
      exists mAB; split; assumption.
    + (* ProgramFuseDrop *)
      destruct (same_index_prune_fusable target cA cB cF seps false false) as [pos|] eqn:Hfus.
      2:{
      destruct (guard_fusable target cA cB cF) as [plan|] eqn:Hgfus; [|discriminate].
      set (pos := gp_positionT plan) in *.
      destruct (nth_error (pipeline_arguments _ cA) pos) as [[k|z]|] eqn:Hpb; [|discriminate|discriminate].
      destruct (existsb (Nat.eqb k) internal_args && forallb (component_loads_separated_fromb target seps [k]) suffix)
        eqn:Hcond; [|discriminate].
      injection Hchk as <-.
      apply Bool.andb_true_iff in Hcond as [HkInt Hlater].
      cbn [source_pipeline_arguments] in Hab.
      destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [aA'|] eqn:Hba; [|discriminate].
      destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB'|] eqn:Hbb; [|discriminate].
      injection Hab as H1; inversion H1; subst aA' aB'.
      assert (Hab' : source_pipeline_arguments target [cA; cB] values = Some [aA; aB]).
      { cbn; rewrite Hba, Hbb; reflexivity. }
      destruct (source_stage_outcome_exists _ _ _ _ _ _ CF) as [mF0 OutF0].
      destruct (guard_fusion_refines target cA cB cF plan values entries aA aB aF mF0
        Hgfus Hab' Haf (conj CA (conj CB I)) CF OutF0) as [_ [view [_ [HviewA _]]]].
      assert (HviewK : argument_view values k = Some view).
      { pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Hba Hpb) as Hnth.
        cbn [pipeline_argument_value] in Hnth.
        unfold argument_view in HviewA |- *; rewrite <- Hnth; exact HviewA. }
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs (Some (view_allocation view)) entries m_fused); try assumption.
      * intros e mF CAe CBe CFe OutFe.
        destruct (guard_fusion_refines target cA cB cF plan values e aA aB aF mF
          Hgfus Hab' Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [view' [OutAB [HviewA' Hout]]]].
        rewrite HviewA in HviewA'; injection HviewA' as <-.
        exists mAB; split; [exact OutAB|split; [|exact Hout]].
        apply existsb_exists in HkInt as [k' [Hk' Heq]]; apply Nat.eqb_eq in Heq; subst k'.
        eapply pipeline_arg_allocations_in; eassumption.
      * pose proof (pipeline_loads_avoid_from_sep target suffix values vs entries seps [k] Hseps Hvs CSuf Hlater) as Hla.
        cbn in Hla; rewrite HviewK in Hla.
        clear - Hla.
        induction suffix as [|c rest IH] in vs, Hla |- *; destruct vs as [|a vs]; try contradiction; [exact I|].
        destruct Hla as [Hc Hrest]; split; [|apply IH; exact Hrest].
        intros att Hatt v Hv; destruct (Hc att Hatt v Hv) as [b [d [Eb [El Hnot]]]].
        exists b, d; repeat split; [exact Eb|exact El|intro Heq; apply Hnot; left; symmetry; exact Heq]. }
      destruct (nth_error (pipeline_arguments _ cA) pos) as [[k|z]|] eqn:Hpb; [|discriminate|discriminate].
      destruct (existsb (Nat.eqb k) internal_args && forallb (component_loads_separated_fromb target seps [k]) suffix)
        eqn:Hcond; [|discriminate].
      injection Hchk as <-.
      apply Bool.andb_true_iff in Hcond as [HkInt Hlater].
      cbn [source_pipeline_arguments] in Hab.
      destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [aA'|] eqn:Hba; [|discriminate].
      destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB'|] eqn:Hbb; [|discriminate].
      injection Hab as H1; inversion H1; subst aA' aB'.
      assert (Hab' : source_pipeline_arguments target [cA; cB] values = Some [aA; aB]).
      { cbn; rewrite Hba, Hbb; reflexivity. }
      destruct (source_stage_outcome_exists _ _ _ _ _ _ CF) as [mF0 OutF0].
      destruct (same_index_prune_fusion_refines target cA cB cF seps false false pos values entries aA aB aF mF0
        Hfus Hseps Hab' Haf (conj CA (conj CB I)) CF OutF0) as [_ [view [_ [HviewA _]]]].
      assert (HviewK : argument_view values k = Some view).
      { pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Hba Hpb) as Hnth.
        cbn [pipeline_argument_value] in Hnth.
        unfold argument_view in HviewA |- *; rewrite <- Hnth; exact HviewA. }
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs (Some (view_allocation view)) entries m_fused); try assumption.
      * intros e mF CAe CBe CFe OutFe.
        destruct (same_index_prune_fusion_refines target cA cB cF seps false false pos values e aA aB aF mF
          Hfus Hseps Hab' Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [view' [OutAB [HviewA' Hout]]]].
        rewrite HviewA in HviewA'; injection HviewA' as <-.
        exists mAB; split; [exact OutAB|split; [|exact Hout]].
        apply existsb_exists in HkInt as [k' [Hk' Heq]]; apply Nat.eqb_eq in Heq; subst k'.
        eapply pipeline_arg_allocations_in; eassumption.
      * pose proof (pipeline_loads_avoid_from_sep target suffix values vs entries seps [k] Hseps Hvs CSuf Hlater) as Hla.
        cbn in Hla; rewrite HviewK in Hla.
        clear - Hla.
        induction suffix as [|c rest IH] in vs, Hla |- *; destruct vs as [|a vs]; try contradiction; [exact I|].
        destruct Hla as [Hc Hrest]; split; [|apply IH; exact Hrest].
        intros att Hatt v Hv; destruct (Hc att Hatt v Hv) as [b [d [Eb [El Hnot]]]].
        exists b, d; repeat split; [exact Eb|exact El|intro Heq; apply Hnot; left; symmetry; exact Heq].
    + (* ProgramFuseInplace *)
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
      intros e mF CAe CBe CFe OutFe.
      destruct (same_index_prune_fusion_refines target cA cB cF seps false true position values e aA aB aF mF
        Hchk Hseps Hab Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [view [OutAB [_ Heq]]]].
      exists mAB; split; assumption.
Qed.

Definition program_horizontal_fuse_check target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) : bool :=
  horizontal_fusable target cA cB cF seps.

Theorem program_horizontal_fuse_check_sound : forall target prefix cA cB cF suffix
    values vp aA aB aF vs internal_args seps entries m_fused,
  program_horizontal_fuse_check target cA cB cF seps = true ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  source_pipeline_arguments target [cA; cB] values = Some [aA; aB] ->
  bind_pipeline_arguments (pipeline_arguments _ cF) values = Some aF ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries ->
  pipeline_component_callers target cF aF entries ->
  source_pipeline_outcome target false (prefix ++ cF :: suffix) (vp ++ aF :: vs) entries m_fused ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m_orig m_fused.
Proof.
  intros target prefix cA cB cF suffix values vp aA aB aF vs internal_args seps entries m_fused
    Hchk Hseps Hlen Hab Haf Hvs Callers CF OutFused.
  eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
    prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
  intros e mF CAe CBe CFe OutFe.
  exact (horizontal_fusion_refines target cA cB cF seps values e aA aB aF mF
    Hchk Hseps Hab Haf (conj CAe (conj CBe I)) CFe OutFe).
Qed.

(** ** 7. [program_same_group_fuse_check] (#1639): [fuse.same_group] in drop and keep mode.
    Fuses a producer nest that stores several per-group intermediates (for example a LayerNorm's
    mean and denom) with a flat consumer that reads them at its group [i / S]; every intermediate
    must be an internal buffer that no later stage loads. Returns the intermediates' positions in
    [cA]'s parameters. Keep mode ([same_group_keep_fusable]) keeps the intermediates, bitwise equal;
    inplace mode is refused. *)
Fixpoint pipeline_slots (bindings : list source_pipeline_argument) (positions : list nat) : option (list nat) :=
  match positions with
  | [] => Some []
  | p :: rest =>
      match nth_error bindings p, pipeline_slots bindings rest with
      | Some (PipelineArgument k), Some ks => Some (k :: ks)
      | _, _ => None
      end
  end.

Definition program_same_group_fuse_check target (cA cB cF : source_pipeline_component target)
    (mode : program_fuse_mode) (later : list (source_pipeline_component target))
    (internal_args : list nat) (seps : list (nat * nat)) : option (list nat) :=
  match mode with
  | ProgramFuseDrop =>
      match same_group_fusable target cA cB cF seps with
      | Some tpos =>
          match pipeline_slots (pipeline_arguments _ cA) tpos with
          | Some ks =>
              if forallb (fun k => existsb (Nat.eqb k) internal_args) ks &&
                 forallb (component_loads_separated_fromb target seps ks) later
              then Some tpos else None
          | None => None
          end
      | None => None
      end
  | ProgramFuseKeep => same_group_keep_fusable target cA cB cF seps
  | _ => None
  end.

Lemma pipeline_slots_allocations : forall bindings values args tpos ks (Tl : list (runtime_binding * memref_descriptor)),
  pipeline_slots bindings tpos = Some ks ->
  bind_pipeline_arguments bindings values = Some args ->
  Forall2 (fun pT bd => argument_view args pT = Some (snd bd)) tpos Tl ->
  forall a, In a (t_allocs Tl) -> In a (pipeline_arg_allocations values ks).
Proof.
  intros bindings values args tpos ks Tl Slots Bind Views; revert ks Slots.
  induction Views as [|pT bd tr Tr Hv Rest IH]; intros ks Slots a Hin; [contradiction|].
  cbn [pipeline_slots] in Slots.
  destruct (nth_error bindings pT) as [[k|z]|] eqn:Hb; try discriminate.
  destruct (pipeline_slots bindings tr) as [ks'|] eqn:Hs; [|discriminate].
  injection Slots as <-.
  destruct Hin as [<-|Hin].
  - pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Bind Hb) as Hnth; cbn [pipeline_argument_value] in Hnth.
    apply (pipeline_arg_allocations_in values (k :: ks') k (snd bd)); [left; reflexivity|].
    unfold argument_view in Hv |- *; rewrite <- Hnth; exact Hv.
  - cbn [pipeline_arg_allocations]; destruct (argument_view values k); [right|]; exact (IH ks' eq_refl a Hin).
Qed.

Theorem program_same_group_fuse_check_sound : forall target prefix cA cB cF suffix mode
  positions values vp aA aB aF vs internal_args seps entries m_fused,
  program_same_group_fuse_check target cA cB cF mode suffix internal_args seps = Some positions ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  source_pipeline_arguments target [cA; cB] values = Some [aA; aB] ->
  bind_pipeline_arguments (pipeline_arguments _ cF) values = Some aF ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries ->
  pipeline_component_callers target cF aF entries ->
  source_pipeline_outcome target false (prefix ++ cF :: suffix) (vp ++ aF :: vs) entries m_fused ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m_orig m_fused.
Proof.
  intros target prefix cA cB cF suffix mode positions values vp aA aB aF vs internal_args seps entries m_fused
    Hchk Hseps Hlen Hab Haf Hvs Callers CF OutFused.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [_ [CA [CB CSuf]]].
  destruct mode; unfold program_same_group_fuse_check in Hchk; try discriminate.
  1:{ (* ProgramFuseKeep *)
    eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
      prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
    intros e mF CAe CBe CFe OutFe.
    exact (same_group_keep_fusion_refines target cA cB cF seps positions values e aA aB aF mF
      Hchk Hseps Hab Haf (conj CAe (conj CBe I)) CFe OutFe). }
  destruct (same_group_fusable target cA cB cF seps) as [tpos|] eqn:Hfus; [|discriminate].
  destruct (pipeline_slots (pipeline_arguments _ cA) tpos) as [ks|] eqn:Hslots; [|discriminate].
  destruct (forallb (fun k => existsb (Nat.eqb k) internal_args) ks &&
            forallb (component_loads_separated_fromb target seps ks) suffix) eqn:Hcond; [|discriminate].
  injection Hchk as <-.
  apply Bool.andb_true_iff in Hcond as [HkInt Hlater].
  assert (Hab' := Hab).
  cbn [source_pipeline_arguments] in Hab.
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [aA'|] eqn:Hba; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB'|] eqn:Hbb; [|discriminate].
  injection Hab as -> ->.
  eapply (program_fuse_step_refines_dead target (pipeline_arg_allocations values internal_args)
    prefix cA cB cF suffix vp aA aB aF vs (pipeline_arg_allocations values ks) entries m_fused);
    try assumption.
  - intros e mF CAe CBe CFe OutFe.
    destruct (same_group_fusion_refines target cA cB cF seps tpos values e aA aB aF mF
      Hfus Hseps Hab' Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [Tl [OutAB [Views Rel]]]].
    exists mAB; split; [exact OutAB|split].
    + intros d Hd.
      destruct (pipeline_arg_allocations_spec _ _ _ Hd) as [k [view [Hk [Hview <-]]]].
      rewrite forallb_forall in HkInt; specialize (HkInt k Hk).
      apply existsb_exists in HkInt as [k' [Hk' Heq]]; apply Nat.eqb_eq in Heq; subst k'.
      eapply pipeline_arg_allocations_in; eassumption.
    + intros id Hnot; apply Rel; intro Hin; apply Hnot.
      exact (pipeline_slots_allocations _ _ _ _ _ _ Hslots Hba Views id Hin).
  - exact (pipeline_loads_avoid_from_sep target suffix values vs entries seps ks Hseps Hvs CSuf Hlater).
Qed.
