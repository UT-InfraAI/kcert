(** * Every partial expanded group retains actual source access origins.
    Pure index prefixes suspend a checked scalar lane template.
    The invariant uses existing scalar outcomes and runtime bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured NormalizedVector.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace VectorTransport.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext execution.IterationFootprints execution.IterationControl prefix.PurePrefix vector.VectorScalarRenaming vector.VectorLaneProjection vector.VectorLaneInverse vector.VectorLanePlan vector.VectorLaneEmbedding vector.VectorLaneReference.
From Kcert.Forms.loop_vectorize Require Import VectorLaneOrigins.
From Kcert.Analyses Require Import vector.VectorIndexAliases vector.VectorGroupIndices vector.VectorMacroProjection vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorAccessCorrespondence.
Import ListNotations.
Open Scope Z_scope.

Definition vector_lane_source_origins parameters values induction body indices sources :=
  forall lane source,nth_error sources lane=Some source -> exists index,
    nth_error indices lane=Some index /\ iteration_suffix (vector_source_body source) body /\
    iteration_environment parameters values induction index (vector_source_environment source).

Inductive vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index
    iw context : structured_region -> runtime_environment -> Prop :=
| VectorGroupProgressEnd : forall env,
    vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context
      (RegionEnd YieldExit []) env
| VectorGroupProgressStep : forall sources divisors facts aliases lane instruction following renamed expanded erased final env,
    nth_error sources lane=Some {|vector_source_body:=RegionDo instruction following;vector_source_environment:=env|} ->
    (lane<List.length canonical)%nat -> bounded_elementwise_instruction bound instruction ->
    (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
    vector_rename_instruction (vector_lane_rename bound fresh lane local_ids) instruction=Some renamed ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors
      (vector_extend_facts divisors canonical renamed facts) aliases
      (vector_replace_lane lane following (vector_source_bodies sources)) expanded erased final ->
    forall merged,
    vector_lane_projections bound fresh local_ids sources merged ->
    (forall other source,nth_error sources other=Some source -> (other<List.length canonical)%nat) ->
    vector_present_alias_agreement aliases merged -> vector_group_bindings canonical base_index index merged ->
    vector_modular_invariant divisors facts index merged -> index mod 4=0 ->
    vector_lane_source_origins parameters values induction body indices sources ->
    vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context
      (RegionDo (vector_alias_memory_instruction aliases renamed) expanded) merged
| VectorGroupProgressPure : forall prefix following env,
    Forall (fun instruction=>pure_prefix_instruction instruction=true) prefix ->
    (forall after,eval_pure_prefix iw context prefix env=Returned after ->
      vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context following after) ->
    vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context
      (vector_prefix_region prefix following) env.

Theorem vector_template_group_progress : forall bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final,
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final ->
  forall parameters values induction body indices iw context sources merged index,
    vector_source_bodies sources=bodies -> (bound<=fresh)%nat ->
    check_execution_context iw context=Returned tt ->
    vector_lane_projections bound fresh local_ids sources merged ->
    (forall lane source,nth_error sources lane=Some source -> (lane<List.length canonical)%nat) ->
    vector_present_alias_agreement aliases merged -> vector_group_bindings canonical base_index index merged ->
    vector_modular_invariant divisors facts index merged -> index mod 4=0 ->
    vector_lane_source_origins parameters values induction body indices sources ->
    0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
    vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context expanded merged.
Proof.
  intros bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final Htemplate.
  induction Htemplate as [facts aliases bodies Hfinished|
    facts aliases bodies lane instruction following renamed expanded erased final Ebody Hlane Hbounded Hlocals Erename Htail IH|
    facts aliases bodies transport offset lanes expanded erased final Hpacket Hoffset Hmacro Htail IH|
    facts aliases bodies base offset divisor expanded erased final Hoffset Hquad Hok Hbase Htail IH];
    intros parameters values induction body indices iw context sources merged index Ebodies Hfresh Hcontext Hprojection Hlanes
      Hpresent Hbindings Hmodular Hfour Horigins Hindex Hlast.
  - constructor.
  - assert (Esource_body:nth_error (vector_source_bodies sources) lane=Some (RegionDo instruction following))
      by (rewrite Ebodies;exact Ebody).
    unfold vector_source_bodies in Esource_body;rewrite nth_error_map in Esource_body.
    destruct (nth_error sources lane) as [[source_body source_env]|] eqn:Esource;[|discriminate].
    inversion Esource_body;subst source_body.
    eapply VectorGroupProgressStep with (sources:=sources) (divisors:=divisors) (facts:=facts) (lane:=lane) (instruction:=instruction)
      (following:=following) (env:=source_env) (erased:=erased) (final:=final);
      try eassumption.
    rewrite Ebodies;exact Htail.
  - eapply VectorGroupProgressPure.
    + unfold vector_group_index_prefix;repeat constructor;reflexivity.
    + intros after Eprefix.
      destruct (vector_macro_alias_present _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hpacket Hbindings Hmodular Hoffset Hindex Hlast Hfour Eprefix)
        as [Hnewpresent [Hafter_bindings Hafter_modular]].
      assert (Hafter_projection:vector_lane_projections bound fresh local_ids sources after).
      { intros lane source Esource;eapply vector_macro_preserves_lane_projection;
          [exact Hfresh|eapply Hlanes;exact Esource|exact Hmacro|apply Hprojection;exact Esource|exact Eprefix]. }
      exact (IH parameters values induction body indices iw context sources after index Ebodies Hfresh Hcontext Hafter_projection Hlanes
        Hnewpresent Hafter_bindings Hafter_modular Hfour Horigins Hindex Hlast).
  - eapply VectorGroupProgressPure.
    + unfold vector_modular_index_prefix;repeat constructor;reflexivity.
    + intros after Eprefix.
      pose proof (pure_prefix_preserves_existing _ _ _ _ _ Eprefix) as Hpreserve.
      assert (Hafter_projection:vector_lane_projections bound fresh local_ids sources after).
      { intros lane source Esource;eapply vector_modular_prefix_preserves_lane_projection;
          [exact Hfresh|eapply Hlanes;exact Esource|exact Hbase|apply Hprojection;exact Esource|exact Eprefix]. }
      exact (IH parameters values induction body indices iw context sources after index Ebodies Hfresh Hcontext Hafter_projection Hlanes
        (vector_present_alias_agreement_preserved _ _ _ Hpreserve Hpresent) (vector_group_bindings_preserved _ _ _ _ _ Hpreserve Hbindings)
        (vector_modular_index_fact _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hbindings Hmodular Hoffset Hquad Hok Hindex Hlast Hfour Eprefix)
        Hfour Horigins Hindex Hlast).
Qed.

Theorem vector_group_progress_access_origin : forall parameters values induction body indices bound fresh local_ids canonical base_index index
    iw cfg context region env expected types continuation memory event,
  vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context region env ->
  thread_access iw cfg context (ThreadRunning expected types region env continuation) memory=Returned (Some event) ->
  exists lane source_index instruction following source_env,
    (lane<List.length canonical)%nat /\ nth_error indices lane=Some source_index /\
    iteration_instruction_in instruction body /\ iteration_environment parameters values induction source_index source_env /\
    thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) source_env continuation) memory=Returned (Some event).
Proof.
  intros parameters values induction body indices bound fresh local_ids canonical base_index index iw cfg context region env expected types continuation memory event Hprogress.
  induction Hprogress as [env|sources divisors facts aliases lane instruction following renamed expanded erased final source_env
    Esource Hlane Hbounded Hlocals Erename Htail merged Hprojections Hlanes Hpresent Hbindings Hmodular Hfour Horigins|
    prefix following env Hpure Hcallback IH];intros Eaccess.
  - discriminate.
  - destruct (Horigins _ _ Esource) as [source_index [Eindex [Hsuffix Henv]]].
    cbn [vector_source_body vector_source_environment] in Hsuffix,Henv.
    exists lane,source_index,instruction,following,source_env;split;[exact Hlane|];split;[exact Eindex|];split.
    + eapply iteration_suffix_member;exact Hsuffix.
    + split;[exact Henv|].
      rewrite (vector_expanded_thread_access aliases bound (vector_lane_rename bound fresh lane local_ids) iw cfg context instruction renamed
        source_env merged memory expected types expanded continuation
        (vector_present_alias_agreement_values _ _ Hpresent) (Hprojections lane _ Esource) Hbounded Erename) in Eaccess;exact Eaccess.
  - destruct prefix as [|instruction rest].
    + cbn [vector_prefix_region fold_right] in Eaccess;eapply IH;[reflexivity|exact Eaccess].
    + inversion Hpure as [|head tail Hhead Hrest];subst;cbn [vector_prefix_region fold_right] in Eaccess.
      destruct instruction;cbn [pure_prefix_instruction] in Hhead;try discriminate;discriminate.
Qed.

Theorem vector_group_progress_primitive_step : forall parameters values induction body indices bound fresh local_ids canonical base_index index
    iw cfg context region env,
  vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context region env ->
  forall instruction following memory after final footprints,
  region=RegionDo instruction following ->
  region_iteration_footprints parameters induction body=Some footprints ->
  (bound<=fresh)%nat -> check_execution_context iw context=Returned tt ->
  0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
  eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory=Returned (after,final) ->
  vector_group_progress parameters values induction body indices bound fresh local_ids canonical base_index index iw context following after.
Proof.
  intros parameters values induction body indices bound fresh local_ids canonical base_index index iw cfg context region env Hprogress.
  induction Hprogress as [env|sources divisors facts aliases lane instruction following renamed expanded erased final_bodies source_env
    Esource Hlane Hbounded Hlocals Erename Htail merged Hprojections Hlanes Hpresent Hbindings Hmodular Hfour Horigins|
    prefix following env Hpure Hcallback IH];
    intros actual rest memory after final footprints Eregion Efoot Hfresh Hcontext Hindex Hlast Eactual.
  - discriminate.
  - inversion Eregion;subst actual rest.
    rewrite (vector_alias_memory_instruction_execution aliases iw cfg context 0 no_nested_runner renamed merged memory
      (vector_present_alias_agreement_values _ _ Hpresent)) in Eactual.
    pose proof (Hprojections lane _ Esource) as Hcurrent;cbn [vector_source_environment] in Hcurrent.
    destruct (vector_renamed_instruction_inverse bound (vector_lane_rename bound fresh lane local_ids) iw cfg context 0 no_nested_runner
      instruction renamed source_env merged memory after final Hcontext
      (vector_lane_rename_injective _ _ _ _ Hfresh) Hcurrent Hbounded Erename Eactual) as [local [Elocal Hlocal]].
    assert (Hsupported:exists ids,elementwise_instruction_ids renamed=Some ids).
    { destruct Hbounded as [ids [Eids Hids]];destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;
        cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed;eexists;reflexivity. }
    pose proof (vector_elementwise_preserves_existing _ _ _ _ _ _ _ _ _ _ Hsupported Eactual) as Hpreserve.
    pose (changed:=vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources).
    assert (Echanged:vector_source_bodies changed=vector_replace_lane lane following (vector_source_bodies sources)).
    { unfold vector_source_bodies,changed;rewrite vector_replace_lane_map;reflexivity. }
    assert (Pchanged:vector_lane_projections bound fresh local_ids changed after).
    { intros other source Eother;unfold changed in Eother;destruct (Nat.eq_dec other lane) as [->|Hdifferent].
      - rewrite (vector_replace_lane_selected _ _ _ _ _ Esource) in Eother;inversion Eother;subst source;exact Hlocal.
      - rewrite vector_replace_lane_other in Eother by exact Hdifferent.
        eapply (vector_primitive_preserves_other_projection bound fresh lane other local_ids
          (vector_source_environment source) iw cfg context 0 no_nested_runner instruction merged memory after final Hfresh
          ltac:(congruence) Hbounded Hlocals (Hprojections other source Eother) renamed Erename Eactual). }
    assert (Lchanged:forall other source,nth_error changed other=Some source -> (other<List.length canonical)%nat).
    { intros other source Eother;unfold changed in Eother;destruct (Nat.eq_dec other lane) as [->|Hdifferent];[exact Hlane|].
      rewrite vector_replace_lane_other in Eother by exact Hdifferent;eapply Hlanes;exact Eother. }
    assert (Ochanged:vector_lane_source_origins parameters values induction body indices changed).
    { intros other source Eother;unfold changed in Eother;destruct (Nat.eq_dec other lane) as [->|Hdifferent].
      - rewrite (vector_replace_lane_selected _ _ _ _ _ Esource) in Eother;inversion Eother;subst source.
        destruct (Horigins lane _ Esource) as [source_index [Eindex [Hsuffix Henv]]].
        exists source_index;split;[exact Eindex|];split;[eapply iteration_suffix_next;exact Hsuffix|].
        destruct (region_iteration_footprints_member _ _ _ _ _ Efoot (iteration_suffix_member _ _ _ Hsuffix))
          as [foot [Ehead Hmember]].
        eapply iteration_environment_preserved;[eapply iteration_instruction_preserves_existing;[exact Ehead|exact Elocal]|exact Henv].
      - rewrite vector_replace_lane_other in Eother by exact Hdifferent;eapply Horigins;exact Eother. }
    eapply vector_template_group_progress;[exact Htail|exact Echanged|exact Hfresh|exact Hcontext|exact Pchanged|exact Lchanged|
      eapply vector_present_alias_agreement_preserved;[exact Hpreserve|exact Hpresent]|
      eapply vector_group_bindings_preserved;[exact Hpreserve|exact Hbindings]|
      exact (vector_extend_facts_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hbindings Hindex Hlast Hmodular Hpreserve Eactual)|
      exact Hfour|exact Ochanged|exact Hindex|exact Hlast].
  - destruct prefix as [|instruction remaining].
    + cbn [vector_prefix_region fold_right] in Eregion;eapply IH;[reflexivity|exact Eregion|exact Efoot|exact Hfresh|exact Hcontext|
        exact Hindex|exact Hlast|exact Eactual].
    + cbn [vector_prefix_region fold_right] in Eregion;inversion Eregion;subst actual rest.
      inversion Hpure as [|head tail Hhead Hremaining];subst head tail.
      rewrite (pure_instruction_memory_independent iw cfg context 0 no_nested_runner instruction env memory Hhead) in Eactual.
      destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Elocal;
        cbn [bind_execution] in Eactual;try discriminate;inversion Eactual;subst after final.
      eapply VectorGroupProgressPure;[exact Hremaining|];intros after Eremaining.
      apply Hcallback;cbn [eval_pure_prefix];rewrite Elocal;cbn [bind_execution];exact Eremaining.
Qed.
