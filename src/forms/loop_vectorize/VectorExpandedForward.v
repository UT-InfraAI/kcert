(** * Original scalar execution constructs actual expanded group steps.
    Fresh macro arithmetic preserves all scalar computation bindings.
    Every expanded memory instruction executes through the existing evaluator. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured NormalizedVector.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence VectorTransport.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission admission.IndexQuotientAdmission admission.IndexRemainderAdmission.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext prefix.PurePrefix prefix.PurePrefixCorrespondence vector.VectorScalarRenaming vector.VectorLaneProjection vector.VectorIndexAliases vector.VectorGroupIndices vector.VectorMacroProjection vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal.
Import ListNotations.
Open Scope Z_scope.

Inductive vector_ordered_expansion bound canonical base_index (divisors:list (nat*Z)) :
    nat -> list (nat*nat*Z) -> list (nat*nat) -> structured_region -> structured_region -> Prop :=
| VectorOrderedEnd : forall cutoff facts aliases,
    vector_ordered_expansion bound canonical base_index divisors cutoff facts aliases (RegionEnd YieldExit []) (RegionEnd YieldExit [])
| VectorOrderedStep : forall cutoff facts aliases instruction expanded erased,
    bounded_elementwise_instruction bound instruction ->
    vector_ordered_expansion bound canonical base_index divisors cutoff (vector_extend_facts divisors canonical instruction facts)
      aliases expanded erased ->
    vector_ordered_expansion bound canonical base_index divisors cutoff facts aliases
      (RegionDo (vector_alias_memory_instruction aliases instruction) expanded) (RegionDo instruction erased)
| VectorOrderedMacro : forall cutoff facts aliases transport offset lanes expanded erased,
    vector_packet_lanes canonical base_index facts offset transport lanes ->
    (offset+4<=List.length canonical)%nat -> (bound<=cutoff<=normalized_vector_fresh_base transport)%nat ->
    vector_ordered_expansion bound canonical base_index divisors (normalized_vector_fresh_base transport+6)%nat facts
      (vector_macro_index_aliases transport lanes) expanded erased ->
    vector_ordered_expansion bound canonical base_index divisors cutoff facts aliases
      (vector_prefix_region (vector_group_index_prefix transport) expanded) erased
| VectorOrderedModularIndex : forall cutoff facts aliases base offset divisor expanded erased,
    (offset+4<=List.length canonical)%nat -> Nat.modulo offset 4=O -> vector_divisor_ok divisor -> (bound<=cutoff<=base)%nat ->
    vector_ordered_expansion bound canonical base_index divisors (base+5)%nat (((base+4)%nat,offset,divisor)::facts) aliases
      expanded erased ->
    vector_ordered_expansion bound canonical base_index divisors cutoff facts aliases
      (vector_prefix_region (vector_modular_index_prefix base (vector_packet_index base_index canonical offset) (divisor/4)) expanded)
      erased.

Lemma vector_quotient_total : forall iw context env result first second x y,
  check_execution_context iw context=Returned tt -> env result=None ->
  env first=Some (ScalarBinding (Bits Index x)) -> env second=Some (ScalarBinding (Bits Index y)) ->
  value_well_formed iw (Bits Index x) -> value_well_formed iw (Bits Index y) -> 0<y ->
  value_well_formed iw (Bits Index (x/y)) ->
  exists after,eval_pure_instruction iw context (ScalarInstruction result index_quotient_operation [first;second]) env=Returned after.
Proof.
  intros iw context env result first second x y Hcontext Hnone Efirst Esecond Hx Hy Hpositive Hq.
  rewrite (vector_scalar_binary_eval iw context result index_quotient_operation first second x y (x/y) env Hcontext Efirst Esecond
    (index_quotient_eval iw x y Hx Hy Hpositive) Hq).
  apply vector_bind_available;exact Hnone.
Qed.
Lemma vector_remainder_total : forall iw context env result first second x y,
  check_execution_context iw context=Returned tt -> env result=None ->
  env first=Some (ScalarBinding (Bits Index x)) -> env second=Some (ScalarBinding (Bits Index y)) ->
  value_well_formed iw (Bits Index x) -> value_well_formed iw (Bits Index y) -> 0<y ->
  value_well_formed iw (Bits Index (x mod y)) ->
  exists after,eval_pure_instruction iw context (ScalarInstruction result index_remainder_operation [first;second]) env=Returned after.
Proof.
  intros iw context env result first second x y Hcontext Hnone Efirst Esecond Hx Hy Hpositive Hr.
  rewrite (vector_scalar_binary_eval iw context result index_remainder_operation first second x y (x mod y) env Hcontext Efirst Esecond
    (index_remainder_eval iw x y Hx Hy Hpositive) Hr).
  apply vector_bind_available;exact Hnone.
Qed.

Theorem vector_modular_index_total : forall iw context base packet divisor value before,
  check_execution_context iw context=Returned tt -> vector_environment_bounded base before ->
  before packet=Some (ScalarBinding (Bits Index value)) -> 0<=value<scalar_half iw Index -> vector_divisor_ok divisor ->
  exists after,eval_pure_prefix iw context (vector_modular_index_prefix base packet (divisor/4)) before=Returned after /\
    vector_environment_bounded (base+5)%nat after.
Proof.
  intros iw context base packet divisor value before Hcontext Hbounded Bpacket Hvalue Hok.
  pose proof (vector_divisor_half iw) as Hhalf;pose proof (index_half_modulus iw) as Hmod.
  pose proof Hok as [Hd _].
  pose (quarter:=divisor/4).
  assert (Hquarter:0<quarter<divisor) by (unfold quarter;destruct Hok as [_ H];apply Z.mod_divide in H as [n ->];[|lia];
    rewrite Z.div_mul by lia;lia).
  assert (Hq4:4*quarter<=divisor) by (unfold quarter;apply Z.mul_div_le;lia).
  assert (W4:value_well_formed iw (Bits Index 4)) by (unfold value_well_formed;lia).
  assert (Wq:value_well_formed iw (Bits Index quarter)) by (unfold value_well_formed;lia).
  assert (Wv:value_well_formed iw (Bits Index value)) by (unfold value_well_formed;lia).
  assert (Hdiv:0<=value/4<=value) by (split;[apply Z.div_pos|apply Z.div_le_upper_bound];lia).
  assert (Wd:value_well_formed iw (Bits Index (value/4))) by (unfold value_well_formed;lia).
  pose proof (Z.mod_pos_bound (value/4) quarter ltac:(lia)) as Hrem.
  assert (Wr:value_well_formed iw (Bits Index ((value/4) mod quarter))) by (unfold value_well_formed;lia).
  assert (Wp:value_well_formed iw (Bits Index (index_arithmetic_value IndexProduct ((value/4) mod quarter) 4)))
    by (cbn [index_arithmetic_value];unfold value_well_formed;nia).
  assert (Mk4:make_bits iw Index 4=Bits Index 4) by (unfold make_bits;rewrite normalize_bits_small;[reflexivity|exact W4]).
  assert (Mkq:make_bits iw Index quarter=Bits Index quarter) by (unfold make_bits;rewrite normalize_bits_small;[reflexivity|exact Wq]).
  assert (Hpacket:(packet<base)%nat) by (destruct (Nat.lt_ge_cases packet base) as [H|H];[exact H|rewrite (Hbounded _ H) in Bpacket;discriminate]).
  destruct (vector_index_constant_total iw context before base 4 Hcontext ltac:(apply Hbounded;lia) W4) as [e1 [E1 C1]].
  rewrite Mk4 in C1.
  assert (H1:vector_environment_bounded (base+1)%nat e1) by
    (eapply vector_pure_bounded_environment with (cutoff:=base);[lia|exact Hbounded|exact E1|cbn;constructor;[lia|constructor]]).
  destruct (vector_index_constant_total iw context e1 (base+1)%nat quarter Hcontext ltac:(apply H1;lia) Wq) as [e2 [E2 C2]].
  rewrite Mkq in C2.
  assert (H2:vector_environment_bounded (base+2)%nat e2) by
    (eapply vector_pure_bounded_environment with (cutoff:=(base+1)%nat);[lia|exact H1|exact E2|cbn;constructor;[lia|constructor]]).
  assert (P2:e2 packet=Some (ScalarBinding (Bits Index value))).
  { eapply pure_instruction_preserves_existing;[exact E2|];eapply pure_instruction_preserves_existing;[exact E1|exact Bpacket]. }
  assert (C12:e2 base=Some (ScalarBinding (Bits Index 4))) by (eapply pure_instruction_preserves_existing;[exact E2|exact C1]).
  destruct (vector_quotient_total iw context e2 (base+2)%nat packet base value 4 Hcontext ltac:(apply H2;lia) P2 C12 Wv W4
    ltac:(lia) Wd) as [e3 E3].
  pose proof E3 as E3';rewrite (vector_scalar_binary_eval iw context (base+2)%nat index_quotient_operation packet base value 4 (value/4) e2
    Hcontext P2 C12 (index_quotient_eval iw value 4 Wv W4 ltac:(lia)) Wd) in E3'.
  pose proof (bind_fresh_lookup _ _ _ _ E3') as Q3.
  assert (H3:vector_environment_bounded (base+3)%nat e3) by
    (eapply vector_pure_bounded_environment with (cutoff:=(base+2)%nat);[lia|exact H2|exact E3|cbn;constructor;[lia|constructor]]).
  assert (C23:e3 (base+1)%nat=Some (ScalarBinding (Bits Index quarter))) by (eapply pure_instruction_preserves_existing;[exact E3|exact C2]).
  destruct (vector_remainder_total iw context e3 (base+3)%nat (base+2)%nat (base+1)%nat (value/4) quarter Hcontext
    ltac:(apply H3;lia) Q3 C23 Wd Wq ltac:(lia) Wr) as [e4 E4].
  pose proof E4 as E4';rewrite (vector_scalar_binary_eval iw context (base+3)%nat index_remainder_operation (base+2)%nat (base+1)%nat
    (value/4) quarter ((value/4) mod quarter) e3 Hcontext Q3 C23 (index_remainder_eval iw (value/4) quarter Wd Wq ltac:(lia)) Wr) in E4'.
  pose proof (bind_fresh_lookup _ _ _ _ E4') as R4.
  assert (H4:vector_environment_bounded (base+4)%nat e4) by
    (eapply vector_pure_bounded_environment with (cutoff:=(base+3)%nat);[lia|exact H3|exact E4|cbn;constructor;[lia|constructor]]).
  assert (C14:e4 base=Some (ScalarBinding (Bits Index 4))).
  { eapply pure_instruction_preserves_existing;[exact E4|];eapply pure_instruction_preserves_existing;[exact E3|exact C12]. }
  destruct (vector_index_binary_total iw context IndexProduct e4 (base+4)%nat (base+3)%nat base ((value/4) mod quarter) 4
    Hcontext ltac:(apply H4;lia) R4 C14 Wr W4) as [e5 [E5 _]].
  exists e5;split.
  - unfold vector_modular_index_prefix;fold quarter;cbn [eval_pure_prefix];rewrite E1;cbn [bind_execution];rewrite E2;cbn [bind_execution];
      rewrite E3;cbn [bind_execution];rewrite E4;cbn [bind_execution];rewrite E5;reflexivity.
  - eapply vector_pure_bounded_environment with (cutoff:=(base+4)%nat);[lia|exact H4|exact E5|cbn;constructor;[lia|constructor]].
Qed.

Theorem vector_bounded_primitive_scope : forall bound cutoff iw cfg context fuel run instruction before memory after final,
  (bound<=cutoff)%nat -> bounded_elementwise_instruction bound instruction -> vector_environment_bounded cutoff before ->
  eval_instruction_in_context iw cfg context fuel run instruction before memory=Returned (after,final) ->
  vector_environment_bounded cutoff after.
Proof.
  intros bound cutoff iw cfg context fuel run instruction before memory after final Hcutoff [ids [Eids Hids]] Hbounded E id Hid.
  rewrite (vector_primitive_execution_scope iw cfg context fuel run instruction before memory after final id (ex_intro _ ids Eids) E).
  - apply Hbounded;exact Hid.
  - destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;
      cbn [instruction_result_ids];try (intros H;contradiction).
    all:intros [Heq|Hbad];[|contradiction];subst id;injection Eids as <-;inversion Hids;subst;lia.
Qed.

Theorem vector_ordered_expansion_execution : forall bound canonical base_index divisors cutoff facts aliases expanded erased,
  vector_ordered_expansion bound canonical base_index divisors cutoff facts aliases expanded erased ->
  forall iw cfg context first actual memory fuel index final continuation,
    (bound<=cutoff)%nat -> check_execution_context iw context=Returned tt -> memory_global_domains memory ->
    environments_agree_below bound first actual -> vector_environment_bounded cutoff actual ->
    vector_present_alias_agreement aliases actual -> vector_group_bindings canonical base_index index actual ->
    vector_modular_invariant divisors facts index actual -> index mod 4=0 ->
    0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
    eval_region_in_context fuel iw cfg context YieldExit [] erased first memory=Returned ([],final) ->
  exists after,thread_execution iw cfg context (ThreadRunning YieldExit [] expanded actual continuation) memory
      (ThreadRunning YieldExit [] (RegionEnd YieldExit []) after continuation) final /\ memory_global_domains final.
Proof.
  intros bound canonical base_index divisors cutoff facts aliases expanded erased Hordered.
  induction Hordered as [cutoff facts aliases|cutoff facts aliases instruction expanded erased Hbounded Htail IH|
    cutoff facts aliases transport offset lanes expanded erased Hpacket Hoffset Hcutoffs Htail IH|
    cutoff facts aliases base offset divisor expanded erased Hoffset Hquad Hok Hcutoffs Htail IH];
    intros iw cfg context first actual memory fuel index final continuation Hcutoff Hcontext Hglobal Hagree Hscope Halias Hbindings
      Hmodular Hfour Hindex Hlast E.
  - destruct fuel;cbn [eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
    cbn in E;inversion E;subst final;exists actual;split;[constructor|exact Hglobal].
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory)
      as [[local middle]|r| |r|r] eqn:Efirst;cbn [bind_execution] in E;try discriminate.
    destruct (bounded_elementwise_instruction_correspondence bound iw cfg context context fuel 0
      (eval_region_in_context fuel iw cfg context) no_nested_runner instruction first actual memory local middle
      Hcontext Hcontext Hglobal Hagree Hbounded Efirst) as [next [Enext [Hnext Hdomains]]].
    assert (Hsupported:exists ids,elementwise_instruction_ids instruction=Some ids) by (destruct Hbounded as [ids [Eids Hids]];eauto).
    pose proof (vector_elementwise_preserves_existing _ _ _ _ _ _ _ _ _ _ Hsupported Enext) as Hpreserve.
    pose proof (vector_present_alias_agreement_preserved _ _ _ Hpreserve Halias) as Haliasnext.
    destruct (IH iw cfg context local next middle fuel index final continuation Hcutoff Hcontext Hdomains Hnext
      (vector_bounded_primitive_scope _ _ _ _ _ _ _ _ _ _ _ _ Hcutoff Hbounded Hscope Enext) Haliasnext
      (vector_group_bindings_preserved _ _ _ _ _ Hpreserve Hbindings)
      (vector_extend_facts_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hbindings Hindex Hlast Hmodular Hpreserve Enext)
      Hfour Hindex Hlast E)
      as [after [Hsteps Hfinal]].
    exists after;split;[|exact Hfinal].
    eapply thread_execution_step;[|exact Hsteps].
    assert (Hprimitive:primitive_instruction (vector_alias_memory_instruction aliases instruction)=true).
    { destruct Hbounded as [ids [Eids Hids]];destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity. }
    rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),
      (vector_alias_memory_instruction_execution aliases iw cfg context 0 no_nested_runner instruction actual memory (vector_present_alias_agreement_values _ _ Halias)),Enext;reflexivity.
  - destruct Hcutoffs as [Hbound Hbase].
    assert (Hmacro:vector_environment_bounded (normalized_vector_fresh_base transport) actual) by (intros id Hid;apply Hscope;lia).
    destruct (vector_packet_lane_values _ _ _ _ _ _ _ _ _ iw Hpacket Hbindings Hmodular Hoffset Hindex Hlast Hfour)
      as [value [Hvalue [Hvalue_last [Bindex _]]]].
    destruct (vector_macro_prefix_total transport iw context actual value Hcontext Hmacro Bindex Hvalue ltac:(lia))
      as [next [Eprefix Hnextscope]].
    assert (Hnextagree:environments_agree_below bound first next).
    { intros id Hid;rewrite (vector_macro_prefix_scope transport iw context actual next id ltac:(lia) Eprefix);apply Hagree;exact Hid. }
    destruct (vector_macro_alias_present _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hpacket Hbindings Hmodular Hoffset Hindex Hlast Hfour Eprefix)
      as [Hnextpresent [Hnextbindings Hnextmodular]].
    destruct (IH iw cfg context first next memory fuel index final continuation ltac:(lia) Hcontext Hglobal Hnextagree Hnextscope
      Hnextpresent Hnextbindings Hnextmodular Hfour Hindex Hlast E) as [after [Hsteps Hfinal]].
    exists after;split;[|exact Hfinal].
    eapply thread_execution_trans;[|exact Hsteps].
    unfold vector_prefix_region;eapply pure_prefix_thread_execution;[exact Hcontext| |exact Eprefix].
    unfold vector_group_index_prefix;reflexivity.
  - destruct Hcutoffs as [Hbound Hbase].
    assert (Hmacro:vector_environment_bounded base actual) by (intros id Hid;apply Hscope;lia).
    destruct (vector_packet_bindings _ _ _ _ offset Hbindings Hoffset) as [Bpacket _].
    destruct (vector_modular_index_total iw context base _ divisor (index+Z.of_nat offset) actual Hcontext Hmacro Bpacket ltac:(lia) Hok)
      as [next [Eprefix Hnextscope]].
    pose proof (pure_prefix_preserves_existing _ _ _ _ _ Eprefix) as Hpreserve.
    assert (Hnextagree:environments_agree_below bound first next).
    { intros id Hid;rewrite (vector_modular_prefix_scope iw context base _ _ actual next id ltac:(lia) Eprefix);apply Hagree;exact Hid. }
    destruct (IH iw cfg context first next memory fuel index final continuation ltac:(lia) Hcontext Hglobal Hnextagree Hnextscope
      (vector_present_alias_agreement_preserved _ _ _ Hpreserve Halias) (vector_group_bindings_preserved _ _ _ _ _ Hpreserve Hbindings)
      (vector_modular_index_fact _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hbindings Hmodular Hoffset Hquad Hok Hindex Hlast Hfour Eprefix)
      Hfour Hindex Hlast E) as [after [Hsteps Hfinal]].
    exists after;split;[|exact Hfinal].
    eapply thread_execution_trans;[|exact Hsteps].
    unfold vector_prefix_region;eapply pure_prefix_thread_execution;[exact Hcontext| |exact Eprefix].
    unfold vector_modular_index_prefix;reflexivity.
Qed.
