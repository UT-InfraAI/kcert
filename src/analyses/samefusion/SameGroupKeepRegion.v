(** * Two-run correspondence of a consumer iteration and its fused copy in keep mode (#1639).
    [gk_regionb] relates a source region [R1] (one column iteration of the consumer) to its renamed copy
    [R2] in the fused stage. Unlike the drop relation [gf_region], no load is substituted: the consumer
    reads the kept intermediates [T] from memory in both runs. A load of a [T] view must have an index
    fact (SameGroupSlice.v) placing it in [[0, PT*r + KA*d + KA)], below the producer's progress when the
    fused stage runs this iteration. The two memories need only agree on the read allocations and on
    those [T] cells ([kmem]). The main theorem relates two given runs: equal results and a
    [group_effect] on memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexLoop SameIndexTransport SameIndexForm SameIndexNest
  InlineRegion SameGroupEffect SameGroupRegion SameGroupCheck SameGroupSlice.
Import ListNotations.
Open Scope Z_scope.

Lemma group_effect_sym : forall D W m1 m1' m2 m2', group_effect D W m1 m1' m2 m2' -> group_effect D W m2 m2' m1 m1'.
Proof.
  intros D W m1 m1' m2 m2' [H1 [H2 [F E]]].
  split; [exact H2|split; [exact H1|split]].
  - intros id z NW; destruct (F id z NW) as [A B]; split; assumption.
  - intros id z ND; destruct (E id z ND) as [[A B]|A]; [left; split; assumption|right; symmetry; exact A].
Qed.

Lemma bind_values_head : forall env id ids v vs local,
  bind_runtime_values env (id :: ids) (v :: vs) = Returned local -> local id = Some v.
Proof.
  intros env id ids v vs local B; cbn [bind_runtime_values] in B.
  destruct (bind_fresh env id v) as [next|e| |e|e] eqn:F; cbn [bind_execution] in B; try discriminate.
  apply (bind_values_preserves _ _ _ _ B); exact (bind_fresh_lookup _ _ _ _ F).
Qed.

Section KeepRegion.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (scope:list nat) (rename:nat->nat) (Lv Sv Tv:nat->bool) (Rm Dm PT KA:Z).

Definition gk_slice facts idx :=
  match sk_lookup facts idx with
  | Some f => (sk_r f =? PT) && (sk_d f =? KA) && (sk_hi f <? KA)
  | None => false end.

Definition gk_view_okb facts instruction : bool :=
  match instruction with
  | LoadInstruction _ v [idx] => Lv v || (Tv v && gk_slice facts idx)
  | LoadInstruction _ v _ => Lv v
  | StoreInstruction v _ _ => Sv v
  | _ => true end.

Fixpoint gk_regionb facts body renamed {struct body} : bool :=
  match body with
  | RegionEnd kind ids =>
      structured_region_equalb renamed (RegionEnd kind (map rename ids)) && forallb (fun x => memb x scope) ids
  | RegionDo instruction following =>
      match renamed with
      | RegionDo instruction' following' =>
          (match instruction, instruction' with
           | ForInstruction lower upper step induction arguments initial results types nested,
             ForInstruction _ _ _ _ _ _ _ _ nested' =>
               structured_region_equalb (RegionDo instruction' (RegionEnd YieldExit []))
                 (RegionDo (ForInstruction (rename lower) (rename upper) (rename step) (rename induction)
                    (map rename arguments) (map rename initial) (map rename results) types nested')
                    (RegionEnd YieldExit [])) &&
               forallb (fun x => memb x scope) (lower :: upper :: step :: induction :: arguments ++ initial ++ results) &&
               gk_regionb (sk_loop_facts iw Rm Dm facts lower upper induction) nested nested'
           | IfInstruction condition results types yes no, IfInstruction _ _ _ yes' no' =>
               structured_region_equalb (RegionDo instruction' (RegionEnd YieldExit []))
                 (RegionDo (IfInstruction (rename condition) (map rename results) types yes' no')
                    (RegionEnd YieldExit [])) &&
               forallb (fun x => memb x scope) (condition :: results) &&
               gk_regionb facts yes yes' && gk_regionb facts no no'
           | ForInstruction _ _ _ _ _ _ _ _ _, _ => false
           | IfInstruction _ _ _ _ _, _ => false
           | _, _ =>
               (if certify_scoped_primitive scope rename instruction instruction' then true else false) &&
               gk_view_okb facts instruction
           end) && gk_regionb (sk_step iw Rm Dm facts instruction) following following'
      | RegionEnd _ _ => false
      end
  end.

Variables (Etop Etop2:runtime_environment) (Reads W:nat->Prop) (Tl:list (runtime_binding * memref_descriptor)) (r d:Z).
Let D0 := fun _:nat => False.
Let Sc := fun x => In x scope.

Definition kv_in (P:nat->Prop) v :=
  exists b dv, Etop v = Some b /\ runtime_view_layout b = Some dv /\ P (view_allocation dv).

Definition t_below (m1 m2:byte_memory) :=
  forall n bd y, nth_error Tl n = Some bd -> 0 <= y < PT * r + KA * d + KA ->
    index_view_agree iw (snd bd) [make_bits iw Index y] m1 m2.

Definition kmem m1 m2 := mem_agree Reads m1 m2 /\ t_below m1 m2.

Hypothesis Injective : scoped_renaming_injective Sc rename.
Hypothesis LoadViews : forall v, Lv v = true -> kv_in Reads v.
Hypothesis StoreViews : forall v, Sv v = true -> kv_in W v.
Hypothesis TViews : forall v, Tv v = true -> exists n bd, nth_error Tl n = Some bd /\ Etop v = Some (fst bd) /\
  runtime_view_layout (fst bd) = Some (snd bd).
Hypothesis TnotW : forall n bd, nth_error Tl n = Some bd -> ~ W (view_allocation (snd bd)).
Hypothesis Rrange : 0 <= r <= Rm.
Hypothesis Drange : 0 <= d <= Dm.

Lemma kmem_after : forall m1 m1' m2 m2', kmem m1 m2 -> group_effect D0 W m1 m1' m2 m2' -> kmem m1' m2'.
Proof.
  intros m1 m1' m2 m2' [MA TB] Eff; split.
  - eapply mem_agree_after_effect; [|exact MA|exact Eff]; intros id _ F; exact F.
  - intros n bd y Nb Hy.
    pose proof (TB n bd y Nb Hy) as I.
    pose proof (group_effect_unwritten_agree _ _ _ _ _ _ _ Eff (TnotW n bd Nb)) as A1.
    pose proof (group_effect_unwritten_agree _ _ _ _ _ _ _ (group_effect_sym _ _ _ _ _ _ Eff) (TnotW n bd Nb)) as A2.
    destruct I as [a [b [Ea [Eb _]]]].
    eapply index_view_agree_trans; [apply index_view_agree_of_agree; [|exact A1]|].
    { unfold allocation_agree in A1; rewrite Ea in A1; destruct (m1' (view_allocation (snd bd))); [discriminate|contradiction]. }
    eapply index_view_agree_trans; [exact (TB n bd y Nb Hy)|].
    apply index_view_agree_of_agree; [rewrite Eb; discriminate|].
    apply allocation_agree_sym; exact A2.
Qed.

Lemma kv_binding_lookup : forall P v env b, kv_in P v -> existing_bindings_preserved Etop env ->
  lookup_runtime_view env v = Returned b ->
  exists dv, Etop v = Some b /\ runtime_view_layout b = Some dv /\ P (view_allocation dv).
Proof.
  intros P v env b [b' [dv [E [L Hp]]]] Ext Look.
  rewrite (lookup_runtime_view_layout _ _ _ _ (Ext _ _ E) L) in Look; injection Look as <-.
  exists dv; auto.
Qed.

Lemma gk_slice_sound : forall facts env idx, gk_slice facts idx = true -> sk_models iw Rm Dm r d facts env ->
  exists y, env idx = Some (ScalarBinding (make_bits iw Index y)) /\ 0 <= y < PT * r + KA * d + KA.
Proof.
  intros facts env idx S M; unfold gk_slice in S.
  destruct (sk_lookup facts idx) as [f|] eqn:L; [|discriminate].
  repeat rewrite andb_true_iff in S; destruct S as [[Er Ed] Eh].
  apply Z.eqb_eq in Er, Ed; apply Z.ltb_lt in Eh.
  destruct (M idx f L) as [Wf [t [T E]]].
  pose proof (sk_wfb_sound _ _ _ _ Wf) as Ws.
  exists (sk_value r d f t); split.
  - rewrite (make_bits_half iw (sk_value r d f t)); [exact E|unfold sk_value; nia].
  - unfold sk_value; rewrite Er, Ed in *; nia.
Qed.

(** Primitive instructions executed in both runs. *)
Lemma gk_primitive_step : forall facts fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a,
  scoped_primitive_ids Sc instruction -> vector_rename_instruction rename instruction = Some instruction' ->
  gk_view_okb facts instruction = true -> existing_bindings_preserved Etop L1 ->
  sk_models iw Rm Dm r d facts L1 ->
  gf_env Sc rename L1 L2 -> kmem m1 m2 ->
  eval_instruction_in_context iw cfg context fuel1 run1 instruction L1 m1 = Returned (L1a, m1a) ->
  eval_instruction_in_context iw cfg context fuel2 run2 instruction' L2 m2 = Returned (L2a, m2a) ->
  gf_env Sc rename L1a L2a /\ group_effect D0 W m1 m1a m2 m2a /\
  existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2a.
Proof.
  intros facts fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a
    [ids [Ids Included]] Rename ViewOk Ext Models Agree [MemAgree TB] Run1 Run2.
  destruct instruction; cbn [elementwise_instruction_ids] in Ids; try discriminate; injection Ids as <-;
  cbn [vector_rename_instruction] in Rename; injection Rename as <-.
  all: inversion Included as [|head tail Head Tail]; subst.
  all: unfold eval_instruction_in_context in Run1, Run2; rewrite Context in Run1, Run2; cbn [bind_execution] in Run1, Run2.
  - (* scalar *)
    destruct (lookup_scalars L1 operands) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Tail La) in Run2; cbn [bind_execution] in Run2.
    destruct (eval_scalar iw operation args) as [value|e| |e|e]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh L1 result (ScalarBinding value)) as [next|e| |e|e] eqn:B1; cbn [bind_execution] in Run1;
    try discriminate; injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) (ScalarBinding value)) as [after|e| |e|e] eqn:B2; cbn [bind_execution] in Run2;
    try discriminate; injection Run2 as <- <-.
    split; [eapply gf_bind_fresh; eassumption|split; [apply group_effect_refl|split; eapply bind_fresh_preserves_existing; eassumption]].
  - (* load *)
    inversion Tail as [|h t View Indices]; subst.
    destruct (lookup_runtime_view L1 view) as [b|e| |e|e] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree View Lb) in Run2; cbn [bind_execution] in Run2.
    destruct (lookup_scalars L1 indices) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La) in Run2; cbn [bind_execution] in Run2.
    assert (SameLoad : eval_runtime_memref_load iw cfg (execution_access_context context) m1 b args =
      eval_runtime_memref_load iw cfg (execution_access_context context) m2 b args).
    { cbn [gk_view_okb] in ViewOk.
      assert (Lcase : Lv view = true ->
        eval_runtime_memref_load iw cfg (execution_access_context context) m1 b args =
        eval_runtime_memref_load iw cfg (execution_access_context context) m2 b args).
      { intros IsL; destruct (kv_binding_lookup _ _ _ _ (LoadViews view IsL) Ext Lb) as [dv [_ [Layout InR]]].
        exact (load_mem_agree _ _ _ _ _ _ _ _ _ Layout MemAgree InR). }
      destruct indices as [|idx [|i2 rest]]; try (apply Lcase; exact ViewOk).
      apply orb_true_iff in ViewOk as [IsL|IsT]; [apply Lcase; exact IsL|].
      apply andb_true_iff in IsT as [IsT Slice].
      destruct (TViews view IsT) as [n [bd [Nb [Eb Layout]]]].
      rewrite (lookup_runtime_view_layout _ _ _ _ (Ext _ _ Eb) Layout) in Lb; injection Lb as <-.
      destruct (gk_slice_sound _ _ _ Slice Models) as [y [Ey Hy]].
      cbn [lookup_scalars] in La; rewrite Ey in La; cbn [bind_execution] in La; injection La as <-.
      apply runtime_load_index_agree with (view := snd bd); [exact Layout|exact (TB n bd y Nb Hy)]. }
    rewrite <- SameLoad in Run2.
    destruct (eval_runtime_memref_load _ _ _ m1 b args) as [value|e| |e|e]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh L1 result value) as [next|e| |e|e] eqn:B1; cbn [bind_execution] in Run1;
    try discriminate; injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) value) as [after|e| |e|e] eqn:B2; cbn [bind_execution] in Run2;
    try discriminate; injection Run2 as <- <-.
    split; [exact (gf_bind_fresh _ _ Injective _ _ _ _ _ _ Agree Head B1 B2)|split; [apply group_effect_refl|split; eapply bind_fresh_preserves_existing; eassumption]].
  - (* store *)
    inversion Tail as [|h t Value Indices]; subst.
    destruct (lookup_runtime_view L1 view) as [b|e| |e|e] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree Head Lb) in Run2; cbn [bind_execution] in Run2.
    cbn [gk_view_okb] in ViewOk.
    destruct (kv_binding_lookup _ _ _ _ (StoreViews view ViewOk) Ext Lb) as [dv [_ [Layout InW]]].
    destruct (lookup_binding L1 value) as [stored|e| |e|e] eqn:Lv1; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_binding _ _ _ _ _ _ Agree Value Lv1) in Run2; cbn [bind_execution] in Run2.
    destruct (lookup_scalars L1 indices) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La) in Run2; cbn [bind_execution] in Run2.
    destruct (eval_runtime_memref_store _ _ _ m1 b args stored) as [s1|e| |e|e] eqn:S1;
    cbn [bind_execution] in Run1; try discriminate; injection Run1 as <- <-.
    destruct (eval_runtime_memref_store _ _ _ m2 b args stored) as [s2|e| |e|e] eqn:S2;
    cbn [bind_execution] in Run2; try discriminate; injection Run2 as <- <-.
    split; [exact Agree|split; [eapply store_group_effect; eassumption|split; apply preserved_refl]].
  - (* floating *)
    destruct (lookup_bindings L1 operands) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Tail La) in Run2; cbn [bind_execution] in Run2.
    destruct (eval_floating_in _ iw operation args) as [value|e| |e|e]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh L1 result value) as [next|e| |e|e] eqn:B1; cbn [bind_execution] in Run1;
    try discriminate; injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) value) as [after|e| |e|e] eqn:B2; cbn [bind_execution] in Run2;
    try discriminate; injection Run2 as <- <-.
    split; [eapply gf_bind_fresh; eassumption|split; [apply group_effect_refl|split; eapply bind_fresh_preserves_existing; eassumption]].
Qed.

Theorem gk_region_effect : forall fuel1 fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' v2 m2' expected types,
  gk_regionb facts R1 R2 = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  gf_env Sc rename L1 L2 ->
  sk_models iw Rm Dm r d facts L1 ->
  kmem m1 m2 ->
  eval_region_in_context fuel1 iw cfg context expected types R1 L1 m1 = Returned (v1, m1') ->
  eval_region_in_context fuel2 iw cfg context expected types R2 L2 m2 = Returned (v2, m2') ->
  v1 = v2 /\ group_effect D0 W m1 m1' m2 m2'.
Proof.
  induction fuel1 as [|f1 IH];
  intros fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' v2 m2' expected types
    Rel Ext1 Ext2 Agree Models MemAgree Run1 Run2;
  cbn [eval_region_in_context] in Run1; rewrite Context in Run1; cbn [bind_execution] in Run1; [discriminate|].
  destruct R1 as [kind ids|instruction following].
  - (* end *)
    cbn [gk_regionb] in Rel; apply andb_true_iff in Rel as [Eq ScIds].
    apply structured_region_equalb_spec in Eq; subst R2.
    pose proof (forallb_memb_Forall scope _ ScIds) as Sc'.
    destruct fuel2 as [|f2]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
    [discriminate|].
    destruct (exit_eqb kind expected); [|discriminate].
    destruct (lookup_results_end _ _ _ _ _ _ _ Run1) as [V1 ->].
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Sc' V1) in Run2.
    unfold check_runtime_region_result, check_typed_region_result in Run2; cbn [bind_execution] in Run2.
    destruct (runtime_arguments_check iw types v1); cbn [bind_execution] in Run2; [|discriminate].
    injection Run2 as <- <-; split; [reflexivity|apply group_effect_refl].
  - cbn [gk_regionb] in Rel.
    destruct R2 as [|instruction' following']; [discriminate|].
    apply andb_true_iff in Rel as [Head Rest].
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) instruction L1 m1)
      as [[L1a m1a]|e| |e|e] eqn:I1; cbn [bind_execution] in Run1; try discriminate.
    destruct fuel2 as [|f2]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
    [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) instruction' L2 m2)
      as [[L2a m2a]|e| |e|e] eqn:I2; cbn [bind_execution] in Run2; try discriminate.
    assert (Step : gf_env Sc rename L1a L2a /\ group_effect D0 W m1 m1a m2 m2a /\
      existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2a).
    { destruct instruction as [| | | | | | | |condition results types0 yes no|lower upper step induction arguments initial results types0 nested| |];
      try (destruct instruction' as [| | | | | | | |? ? ? ? ?|? ? ? ? ? ? ? ? ?| |]; try discriminate;
           cbn iota beta in Head; apply andb_true_iff in Head as [Cert Ok];
           destruct (certify_scoped_primitive scope rename _ _) as [[Ids Ren]|]; try discriminate;
           eapply gk_primitive_step; eassumption).
      - (* if *)
        destruct instruction' as [| | | | | | | |condition' results' types' yes0 no0| | |]; try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[[Eq ScH] Yes] No].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h t Hc Hr]; subst.
        unfold eval_instruction_in_context in I1, I2; rewrite Context in I1, I2; cbn [bind_execution] in I1, I2.
        destruct (lookup_scalar L1 condition) as [c|e| |e|e] eqn:Ec; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hc Ec) in I2; cbn [bind_execution] in I2.
        unfold bind_instruction_results, eval_runtime_if, eval_typed_if in I1, I2.
        destruct (scalar_arguments_check iw [Integer W1] [c]); [|discriminate].
        destruct c as [ty z|ty]; [|discriminate].
        unfold check_typed_region_result in I1, I2.
        destruct (z =? 0).
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 no L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (eval_region_in_context f2 iw cfg context YieldExit types0 no0 L2 m2) as [[w2 t2]|e| |e|e] eqn:B2;
          cbn [bind_execution] in I2; try discriminate.
          destruct (IH f2 facts no no0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 No Ext1 Ext2 Agree Models
            MemAgree B1 B2) as [<- Eff].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1, I2; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          injection I1 as <- <-.
          destruct (bind_runtime_values L2 (map rename results) w1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
          try discriminate; injection I2 as <- <-.
          split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; eapply bind_values_preserves; eassumption]].
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 yes L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (eval_region_in_context f2 iw cfg context YieldExit types0 yes0 L2 m2) as [[w2 t2]|e| |e|e] eqn:B2;
          cbn [bind_execution] in I2; try discriminate.
          destruct (IH f2 facts yes yes0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 Yes Ext1 Ext2 Agree Models
            MemAgree B1 B2) as [<- Eff].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1, I2; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          injection I1 as <- <-.
          destruct (bind_runtime_values L2 (map rename results) w1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
          try discriminate; injection I2 as <- <-.
          split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; eapply bind_values_preserves; eassumption]].
      - (* for *)
        destruct instruction' as [| | | | | | | | |lower' upper' step' induction' arguments' initial' results' types' nested0| |];
          try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[Eq ScH] Body].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> -> -> -> -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h t Hlo Sc1]; subst; inversion Sc1 as [|h t Hhi Sc2]; subst;
        inversion Sc2 as [|h t Hst Sc3]; subst; inversion Sc3 as [|h t Hj Sc4]; subst.
        apply Forall_app in Sc4 as [Hargs Sc5]; apply Forall_app in Sc5 as [Hinit Hres].
        unfold eval_instruction_in_context in I1, I2; rewrite Context in I1, I2; cbn [bind_execution] in I1, I2.
        destruct (lookup_scalar L1 lower) as [lo|e| |e|e] eqn:Elo; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 upper) as [hi|e| |e|e] eqn:Ehi; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 step) as [st|e| |e|e] eqn:Est; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_bindings L1 initial) as [vals|e| |e|e] eqn:Ein; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hlo Elo), (gf_lookup_scalar _ _ _ _ _ _ Agree Hhi Ehi),
          (gf_lookup_scalar _ _ _ _ _ _ Agree Hst Est), (gf_lookup_bindings _ _ _ _ _ _ Agree Hinit Ein), !length_map in I2.
        cbn [bind_execution] in I2.
        destruct (Nat.eqb (length arguments) (length types0) && Nat.eqb (length results) (length types0)) eqn:Arity;
        [|discriminate].
        unfold bind_instruction_results in I1, I2.
        match type of I1 with context [eval_runtime_for f1 iw types0 ?b1 lo hi st vals m1] =>
          set (BODY1 := b1) in I1 end.
        match type of I2 with context [eval_runtime_for f2 iw types0 ?b2 lo hi st vals m2] =>
          set (BODY2 := b2) in I2 end.
        destruct (eval_runtime_for f1 iw types0 BODY1 lo hi st vals m1) as [[out1 s1]|e| |e|e] eqn:Loop1;
        cbn [bind_execution] in I1; try discriminate.
        destruct (eval_runtime_for f2 iw types0 BODY2 lo hi st vals m2) as [[out2 s2]|e| |e|e] eqn:Loop2;
        cbn [bind_execution] in I2; try discriminate.
        destruct (eval_runtime_for_related_range (fun c1 c2 => group_effect D0 W m1 c1 m2 c2) f1 f2 iw types0 BODY1 BODY2
          lo hi st vals m1 m2 out1 s1 out2 s2) as [<- Eff]; [|apply group_effect_refl|exact Loop1|exact Loop2|].
        { intros i vs c1 c2 w1 t1 w2 t2 Range P B1 B2; unfold BODY1, BODY2 in B1, B2; cbn beta in B1, B2.
          destruct (bind_runtime_values L1 (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: vs))
            as [local1|e| |e|e] eqn:Bl1; cbn [bind_execution] in B1; try discriminate.
          destruct (bind_runtime_values L2 (rename induction :: map rename arguments) (ScalarBinding (make_bits iw Index i) :: vs))
            as [local2|e| |e|e] eqn:Bl2; cbn [bind_execution] in B2; try discriminate.
          pose proof (gf_bind_values _ _ Injective (induction :: arguments) _ _ _ _ _ Agree (Forall_cons (P:=Sc) _ Hj Hargs) Bl1 Bl2) as Rel'.
          pose proof (bind_values_preserves _ _ _ _ Bl1) as P1.
          pose proof (bind_values_preserves _ _ _ _ Bl2) as P2.
          pose proof (kmem_after _ _ _ _ MemAgree P) as MA.
          pose proof (sk_loop_facts_sound iw Rm Dm r d Rrange Drange facts L1 lower upper induction lo hi i local1
            Models Elo Ehi Range P1 (bind_values_head _ _ _ _ _ _ Bl1)) as Models'.
          destruct (IH f2 _ nested nested0 local1 local2 c1 c2 w1 t1 w2 t2 YieldExit types0 Body
            (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Rel' Models' MA B1 B2) as [<- Eff'].
          split; [reflexivity|eapply group_effect_trans; eassumption]. }
        destruct (bind_runtime_values L1 results out1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
        injection I1 as <- <-.
        destruct (bind_runtime_values L2 (map rename results) out1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
        try discriminate; injection I2 as <- <-.
        split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; eapply bind_values_preserves; eassumption]]. }
    destruct Step as [Agree' [E1 [P1 P2]]].
    destruct (IH f2 (sk_step iw Rm Dm facts instruction) following following' L1a L2a m1a m2a v1 m1' v2 m2'
      expected types Rest (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Agree'
      (sk_step_sound iw Rm Dm r d Rrange Drange _ _ _ _ _ _ _ _ _ _ Models P1 I1)
      (kmem_after _ _ _ _ MemAgree E1) Run1 Run2) as [<- E2].
    split; [reflexivity|eapply group_effect_trans; eassumption].
Qed.

End KeepRegion.
