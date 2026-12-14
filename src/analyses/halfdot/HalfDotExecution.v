(** * Coupling a checked dot body to its actual scalar floating execution.
    No accuracy, finiteness, or target conformance is assumed by these lemmas. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import halfdot.HalfDotForm prefix.PrefixExecution readonly.ReadonlyRegion.
From Kcert.Analyses Require Export prefix.FloatingPrefixExecution.
Import ListNotations.

Theorem half_dot_tail_execution : forall tail fuel iw cfg context env memory values final,
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_tail_region tail) env memory=Returned (values,final) ->
  exists local value,floating_ssa_sequence iw (half_dot_tail_instructions tail) env local /\
    local (half_dot_next tail)=Some value /\ values=[value] /\ final=memory.
Proof.
  intros tail fuel iw cfg context env memory values final H;unfold half_dot_tail_region in H.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ H) as [remaining [local [state [Ep Et]]]].
  destruct (floating_prefix_sequence (half_dot_tail_instructions tail) _ _ _ _ _ _ _ _ _ ltac:(reflexivity) Ep) as [Hs Es];subst state.
  destruct (yield_one_returned _ _ _ _ _ _ _ _ _ _ Et) as [value [Ev [Evalues Efinal]]].
  exists local,value;auto.
Qed.
Theorem described_half_dot_execution : forall body carry form fuel iw cfg context env memory values final,
  describe_half_dot_body carry body=Some form ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] body env memory=Returned (values,final) ->
  exists remaining operands local value,
    eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) env memory=Returned (remaining,(operands,memory)) /\
    floating_ssa_sequence iw (half_dot_tail_instructions (half_dot_suffix form)) operands local /\
    local (half_dot_next (half_dot_suffix form))=Some value /\ values=[value] /\ final=memory.
Proof.
  intros body carry form fuel iw cfg context env memory values final Hform E.
  destruct (describe_half_dot_body_checked _ _ _ Hform) as [Eb _];rewrite Eb in E;unfold half_dot_form_region in E.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ E) as [remaining [operands [state [Ep Et]]]].
  pose proof (readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ (described_half_dot_prefix_readonly _ _ _ Hform) Ep) as ->.
  destruct (half_dot_tail_execution _ _ _ _ _ _ _ _ _ Et) as [local [value [Hs [Hv [Hvalues Hmemory]]]]].
  exists remaining,operands,local,value;auto.
Qed.

Definition half_dot_binding_pair (ids:list nat) first second (lhs rhs:runtime_binding) args :=
  (ids=[first;second] /\ args=[lhs;rhs]) \/ (ids=[second;first] /\ args=[rhs;lhs]).
Lemma checked_pair_bindings : forall env ids first second lhs rhs args,
  half_dot_pairb first second ids=true -> env first=Some lhs -> env second=Some rhs ->
  lookup_bindings env ids=Returned args -> half_dot_binding_pair ids first second lhs rhs args.
Proof.
  intros env ids first second lhs rhs args Hp Hl Hr E;apply half_dot_pairb_spec in Hp as [-> | ->];
    cbn [lookup_bindings] in E;rewrite Hl,Hr in E;cbn [bind_execution] in E;inversion E;unfold half_dot_binding_pair;auto.
Qed.
Lemma checked_pair_first_binding : forall env ids first second rhs args,
  half_dot_pairb first second ids=true -> env second=Some rhs ->
  lookup_bindings env ids=Returned args ->
  exists lhs,env first=Some lhs /\ half_dot_binding_pair ids first second lhs rhs args.
Proof.
  intros env ids first second rhs args Hp Hr E;apply half_dot_pairb_spec in Hp as [-> | ->];
    cbn [lookup_bindings] in E;rewrite Hr in E;
    destruct (env first) as [lhs|] eqn:Hl;cbn [bind_execution] in E;try discriminate;
    inversion E;exists lhs;split;try reflexivity;unfold half_dot_binding_pair;auto.
Qed.
Definition half_dot_scalar_trace iw tail lhs rhs initial result :=
  exists extended_left extended_right product multiply_args add_args,
    eval_floating iw FloatExtend [lhs]=Returned extended_left /\
    eval_floating iw FloatExtend [rhs]=Returned extended_right /\
    half_dot_binding_pair (half_dot_multiply_operands tail) (half_dot_left_extended tail)
      (half_dot_right_extended tail) extended_left extended_right multiply_args /\
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) multiply_args=Returned product /\
    half_dot_binding_pair (half_dot_add_operands tail) (half_dot_carry tail) (half_dot_product tail)
      initial product add_args /\
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd) add_args=Returned result.

Theorem half_dot_sequence_values : forall iw tail env local result,
  half_dot_tail_check tail=true ->
  floating_ssa_sequence iw (half_dot_tail_instructions tail) env local ->
  local (half_dot_next tail)=Some result ->
  exists lhs rhs initial,env (half_dot_left tail)=Some lhs /\ env (half_dot_right tail)=Some rhs /\
    env (half_dot_carry tail)=Some initial /\ half_dot_scalar_trace iw tail lhs rhs initial result.
Proof.
  intros iw tail env local result Hcheck Hsequence Hresult.
  unfold half_dot_tail_check in Hcheck;repeat rewrite Bool.andb_true_iff in Hcheck.
  destruct Hcheck as [[Hmultiply Hadd] Hseparate].
  inversion Hsequence as [|? ? ? ? ? e1 ? a1 v1 L1 V1 B1 S1];subst.
  inversion S1 as [|? ? ? ? ? e2 ? a2 v2 L2 V2 B2 S2];subst.
  inversion S2 as [|? ? ? ? ? e3 ? a3 v3 L3 V3 B3 S3];subst.
  inversion S3 as [|? ? ? ? ? e4 ? a4 v4 L4 V4 B4 S4];subst.
  inversion S4;subst.
  destruct (lookup_one_binding _ _ _ L1) as [lhs [Hl E1]];subst a1.
  destruct (lookup_one_binding _ _ _ L2) as [rhs [Hr E2]];subst a2.
  assert (Hright:half_dot_right tail<>half_dot_left_extended tail).
  { intro E;apply (half_dot_separated tail (half_dot_left_extended tail) (half_dot_right tail) Hseparate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact E. }
  rewrite (bind_fresh_frame _ _ _ _ _ B1 Hright) in Hr.
  assert (Hleft:e2 (half_dot_left_extended tail)=Some v1).
  { eapply bind_fresh_preserves_known;[exact B2|eapply bind_fresh_lookup;exact B1]. }
  pose proof (bind_fresh_lookup _ _ _ _ B2) as Hright_extended.
  pose proof (checked_pair_bindings _ _ _ _ _ _ _ Hmultiply Hleft Hright_extended L3) as Hproducts.
  destruct (checked_pair_first_binding _ _ _ _ _ _ Hadd (bind_fresh_lookup _ _ _ _ B3) L4)
    as [initial [Hinitial Hsum]].
  assert (Hc1:half_dot_carry tail<>half_dot_left_extended tail).
  { intro E;apply (half_dot_separated tail (half_dot_left_extended tail) (half_dot_carry tail) Hseparate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact E. }
  assert (Hc2:half_dot_carry tail<>half_dot_right_extended tail).
  { intro E;apply (half_dot_separated tail (half_dot_right_extended tail) (half_dot_carry tail) Hseparate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact E. }
  assert (Hc3:half_dot_carry tail<>half_dot_product tail).
  { intro E;apply (half_dot_separated tail (half_dot_product tail) (half_dot_carry tail) Hseparate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact E. }
  rewrite (bind_fresh_frame _ _ _ _ _ B3 Hc3),
    (bind_fresh_frame _ _ _ _ _ B2 Hc2),(bind_fresh_frame _ _ _ _ _ B1 Hc1) in Hinitial.
  rewrite (bind_fresh_lookup _ _ _ _ B4) in Hresult;inversion Hresult;subst result.
  exists lhs,rhs,initial;split;[exact Hl|];split;[exact Hr|];split;[exact Hinitial|].
  exists v1,v2,v3,a3,a4;repeat split;assumption.
Qed.

Theorem described_half_dot_scalar_coupling : forall body carry form fuel iw cfg context env memory values final,
  describe_half_dot_body carry body=Some form ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] body env memory=Returned (values,final) ->
  exists remaining operands lhs rhs initial result,
    eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) env memory=Returned (remaining,(operands,memory)) /\
    operands (half_dot_left (half_dot_suffix form))=Some lhs /\
    operands (half_dot_right (half_dot_suffix form))=Some rhs /\
    operands (half_dot_carry (half_dot_suffix form))=Some initial /\
    half_dot_scalar_trace iw (half_dot_suffix form) lhs rhs initial result /\
    values=[result] /\ final=memory.
Proof.
  intros body carry form fuel iw cfg context env memory values final Hform E.
  destruct (describe_half_dot_body_checked _ _ _ Hform) as [_ [Ht _]].
  destruct (described_half_dot_execution _ _ _ _ _ _ _ _ _ _ _ Hform E)
    as [remaining [operands [local [result [Ep [Hs [Hr [Ev Em]]]]]]]].
  destruct (half_dot_sequence_values _ _ _ _ _ Ht Hs Hr) as [lhs [rhs [initial [Hl [Hb [Hc Htrace]]]]]].
  exists remaining,operands,lhs,rhs,initial,result;repeat split;assumption.
Qed.

Theorem described_half_dot_iteration : forall body carry form fuel iw cfg context env memory initial values final,
  describe_half_dot_body carry body=Some form -> env carry=Some initial ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] body env memory=Returned (values,final) ->
  exists remaining operands lhs rhs result,
    eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) env memory=Returned (remaining,(operands,memory)) /\
    operands (half_dot_left (half_dot_suffix form))=Some lhs /\
    operands (half_dot_right (half_dot_suffix form))=Some rhs /\
    half_dot_scalar_trace iw (half_dot_suffix form) lhs rhs initial result /\ values=[result] /\ final=memory.
Proof.
  intros body carry form fuel iw cfg context env memory initial values final Hform Hi E.
  destruct (describe_half_dot_body_checked _ _ _ Hform) as [_ [_ [Hcarry _]]].
  destruct (described_half_dot_scalar_coupling _ _ _ _ _ _ _ _ _ _ _ Hform E)
    as [remaining [operands [lhs [rhs [seed [result [Ep [Hl [Hr [Hs [Ht [Ev Em]]]]]]]]]]]].
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Ep carry initial Hi) as Hinitial.
  rewrite Hcarry,Hinitial in Hs;inversion Hs;subst seed.
  exists remaining,operands,lhs,rhs,result;repeat split;assumption.
Qed.
