(** Root constants and the row prefix of the TF32 source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourceFacts.
Import ListNotations.
Open Scope Z_scope.


Lemma tc_pure_keeps : forall prefix context env local,
  eval_pure_prefix Index64 context prefix env=Returned local -> tc_keeps env local.
Proof. intros prefix context env local Run id binding Known;exact (pure_prefix_preserves_existing _ _ _ _ _ Run id binding Known). Qed.
Lemma tc_pure_instruction_binding : forall context instruction env local id binding,
  check_execution_context Index64 context=Returned tt ->
  tc_root_binding instruction=Some (id,binding) -> eval_pure_instruction Index64 context instruction env=Returned local ->
  local id=Some binding.
Proof.
  intros context instruction env local id binding Context Root Run;unfold eval_pure_instruction in Run;rewrite Context in Run.
  cbn [bind_execution] in Run.
  destruct instruction as [r o ops| | | | | | | | | |r o ops|];cbn [tc_root_binding] in Root;try discriminate.
  2:destruct o;try discriminate;destruct ops as [|a args];[|discriminate].
  1:destruct ops as [|a args];[|discriminate].
  - destruct (scalar_instruction o) eqn:Op;try discriminate;injection Root as <- <-.
    cbn [lookup_scalars bind_execution] in Run.
    destruct (eval_scalar Index64 o []) as [v|x| |x|x] eqn:V;cbn [bind_execution] in Run;try discriminate.
    destruct (tc_eval_scalar_payload _ _ _ _ V) as [payload [Payload ->]].
    unfold eval_scalar_payload in Payload;rewrite Op in Payload;injection Payload as <-.
    exact (tc_fresh _ _ _ _ Run).
  - injection Root as <- <-.
    cbn [lookup_bindings bind_execution] in Run.
    destruct (eval_floating Index64 (FloatConstant format raw) []) as [v|x| |x|x] eqn:V;cbn [bind_execution] in Run;try discriminate.
    unfold eval_floating in V.
    destruct (_ && _);[|discriminate].
    cbn [eval_floating_payload bind_execution] in V.
    destruct (runtime_binding_check _ _ _);[|discriminate];injection V as <-.
    exact (tc_fresh _ _ _ _ Run).
Qed.
Theorem tc_root_prefix : forall context root env local,
  check_execution_context Index64 context=Returned tt -> tc_root_constantsb root=true ->
  eval_pure_prefix Index64 context root env=Returned local ->
  forall instruction id binding,In instruction root -> tc_root_binding instruction=Some (id,binding) -> local id=Some binding.
Proof.
  intros context root;induction root as [|head rest IH];intros env local Context Constants Run instruction id binding Member Root;
    [destruct Member|].
  cbn [eval_pure_prefix] in Run;cbn [tc_root_constantsb forallb] in Constants;apply Bool.andb_true_iff in Constants as [_ Rest].
  destruct (eval_pure_instruction Index64 context head env) as [middle|x| |x|x] eqn:Head;cbn [bind_execution] in Run;try discriminate.
  destruct Member as [<-|Member].
  - apply (tc_pure_keeps _ _ _ _ Run);exact (tc_pure_instruction_binding _ _ _ _ _ _ Context Root Head).
  - exact (IH middle local Context Rest Run instruction id binding Member Root).
Qed.

Lemma tc_pure_scalar : forall context result operation operands env local,
  check_execution_context Index64 context=Returned tt ->
  eval_pure_instruction Index64 context (ScalarInstruction result operation operands) env=Returned local ->
  exists values value,lookup_scalars env operands=Returned values /\ eval_scalar Index64 operation values=Returned value /\
  bind_fresh env result (ScalarBinding value)=Returned local.
Proof.
  intros context result operation operands env local Context Run;unfold eval_pure_instruction in Run;rewrite Context in Run.
  cbn [bind_execution] in Run.
  destruct (lookup_scalars env operands) as [values|x| |x|x] eqn:L;cbn [bind_execution] in Run;try discriminate.
  destruct (eval_scalar Index64 operation values) as [value|x| |x|x] eqn:V;cbn [bind_execution] in Run;try discriminate.
  exists values,value;repeat split;assumption.
Qed.

(** The five row-prefix values of output row [r]. *)
Theorem tc_row_prefix : forall syntax ids context entered rowenv r oc bstride terms lout,
  check_execution_context Index64 context=Returned tt ->
  map tc_erase (wf_row_prefix syntax)=tc_row_template syntax ids ->
  entered (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  entered (tid_oc ids)=Some (ScalarBinding (Bits Index oc)) -> entered (tid_bstride ids)=Some (ScalarBinding (Bits Index bstride)) ->
  entered (tid_terms ids)=Some (ScalarBinding (Bits Index terms)) -> entered (tid_lout ids)=Some (ScalarBinding (Bits Index lout)) ->
  0<=r -> 0<oc -> 0<=bstride -> 0<=terms -> 0<lout ->
  r*bstride+oc*terms+r*lout<scalar_half Index64 Index ->
  eval_pure_prefix Index64 context (wf_row_prefix syntax) entered=Returned rowenv ->
  tc_keeps entered rowenv /\
  rowenv (tid_base ids)=Some (ScalarBinding (Bits Index (r/oc*bstride))) /\
  rowenv (tid_wbase ids)=Some (ScalarBinding (Bits Index (r mod oc*terms))) /\
  rowenv (tid_obase ids)=Some (ScalarBinding (Bits Index (r*lout))).
Proof.
  intros syntax ids context entered rowenv r oc bstride terms lout Context Row Hr Hoc Hbs Hterms Hlout R0 O0 B0 T0 L0 Bound Run.
  split;[exact (tc_pure_keeps _ _ _ _ Run)|].
  assert (Q:0<=r/oc<=r) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (M:0<=r mod oc<oc) by (apply Z.mod_pos_bound;lia).
  assert (MR:r mod oc<=r) by (apply Z.mod_le;lia).
  assert (RL:r<=r*lout) by nia.
  change (scalar_half Index64 Index) with 9223372036854775808 in Bound.
  assert (QB:r/oc*bstride<=r*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (MT:r mod oc*terms<=oc*terms) by (apply Z.mul_le_mono_nonneg_r;lia).
  unfold tc_row_template in Row.
  destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 rest]]]]]];cbn [map] in Row;try discriminate.
  injection Row as E0 E1 E2 E3 E4.
  destruct (tc_erase_scalar_inv _ _ _ _ E0) as [o0 [-> [O0' R0']]];destruct (tc_erase_scalar_inv _ _ _ _ E1) as [o1 [-> [O1 R1]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E2) as [o2 [-> [O2 R2]]];destruct (tc_erase_scalar_inv _ _ _ _ E3) as [o3 [-> [O3 R3]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E4) as [o4 [-> [O4 R4]]].
  cbn in O0',R0',O1,R1,O2,R2,O3,R3,O4,R4.
  cbn [eval_pure_prefix] in Run.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o0 _) entered) as [e1|x| |x|x] eqn:I0;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I0) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite Hr,Hoc in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ DivU) in V;[|exact O0'|cbn;tauto].
  rewrite R0',tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hbatch;pose proof (tc_keeps_fresh _ _ _ _ B) as K1;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o1 _) e1) as [e2|x| |x|x] eqn:I1;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I1) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K1 _ _ Hr),(K1 _ _ Hoc) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ RemU) in V;[|exact O1|cbn;tauto].
  rewrite R1,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hchannel;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o2 _) e2) as [e3|x| |x|x] eqn:I2;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I2) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K2 _ _ Hbatch),(K2 _ _ (K1 _ _ Hbs)) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O2|cbn;tauto].
  rewrite R2,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hbase;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o3 _) e3) as [e4|x| |x|x] eqn:I3;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I3) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K3 _ _ Hchannel),(K3 _ _ (K2 _ _ (K1 _ _ Hterms))) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O3|cbn;tauto].
  rewrite R3,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hwbase;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o4 _) e4) as [e5|x| |x|x] eqn:I4;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I4) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hr)))),(K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hlout)))) in L;
    cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O4|cbn;tauto].
  rewrite R4,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hobase;pose proof (tc_keeps_fresh _ _ _ _ B) as K5;clear B.
  cbn [eval_pure_prefix] in Run;injection Run as <-.
  split;[exact (K5 _ _ (K4 _ _ Hbase))|split;[exact (K5 _ _ Hwbase)|exact Hobase]].
Qed.

(** The root constant an identity names, found by [tc_root_constant]. *)
Lemma tc_root_constant_member : forall root id ty value,
  tc_root_constantsb root=true -> tc_root_constant root id ty=Some value ->
  exists instruction,In instruction root /\ tc_root_binding instruction=Some (id,ScalarBinding (make_bits Index64 ty value)).
Proof.
  induction root as [|head rest IH];intros id ty value Constants Found;[discriminate|].
  cbn [tc_root_constantsb forallb] in Constants;apply Bool.andb_true_iff in Constants as [Head Rest].
  cbn [tc_root_constant] in Found.
  destruct head as [r o [|a args]| | | | | | | | | | |];
    try (destruct (IH id ty value Rest Found) as [instruction [Member Binding]];exists instruction;split;[right;exact Member|exact Binding]).
  destruct (Nat.eqb_spec r id) as [<-|Other].
  - destruct (scalar_instruction o) eqn:Op;try discriminate.
    exists (ScalarInstruction r o []);split;[left;reflexivity|].
    cbn [tc_root_binding];rewrite Op.
    destruct (scalar_result o) as [[]|],ty as [[]|];try discriminate;injection Found as <-;reflexivity.
  - destruct (IH id ty value Rest Found) as [instruction [Member Binding]];exists instruction;split;[right;exact Member|exact Binding].
Qed.
Lemma tc_root_float_zero_member : forall root id,tc_root_float_zero root id=true ->
  In (FloatingInstruction id (FloatConstant Binary32 0) []) root.
Proof.
  induction root as [|head rest IH];intros id Found;[discriminate|].
  cbn [tc_root_float_zero] in Found.
  destruct head as [| | | | | | | | | |r o ops|];try (right;apply IH;exact Found).
  destruct o;try (right;apply IH;exact Found).
  destruct format;try (right;apply IH;exact Found).
  destruct raw;try (right;apply IH;exact Found).
  destruct ops;try (right;apply IH;exact Found).
  apply Bool.orb_true_iff in Found as [Here|There];[apply Nat.eqb_eq in Here;subst;left;reflexivity|right;apply IH;exact There].
Qed.
