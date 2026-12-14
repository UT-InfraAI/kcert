(** The grouped row prefix of the strict phase-convolution source (#453): for row [r] it binds the
    input base [(r/OC)*(IC*PLANE) + ((r mod OC)/OCg)*(ICg*PLANE)], the weight base
    [((r mod OC)/OCg)*(ICg*OCg*TAPS) + ((r mod OC) mod OCg)*TAPS] and the output base [r*OP]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourceFacts Tf32SourcePrefix.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseTemplate.
Import ListNotations.
Open Scope Z_scope.

(** One index operation of a pure prefix whose value does not wrap. *)
Lemma xq_pure_index_op : forall context i rest env local result opc a b va vb,
  check_execution_context Index64 context=Returned tt ->
  tc_erase i=ScalarInstruction result (tc_index_op opc) [a;b] -> In opc [Add;Mul;DivU;RemU] ->
  env a=Some (ScalarBinding (Bits Index va)) -> env b=Some (ScalarBinding (Bits Index vb)) ->
  0<=tc_binary_value opc va vb<scalar_half Index64 Index ->
  eval_pure_prefix Index64 context (i::rest) env=Returned local ->
  exists mid,tc_keeps env mid /\ mid result=Some (ScalarBinding (Bits Index (tc_binary_value opc va vb))) /\
    eval_pure_prefix Index64 context rest mid=Returned local.
Proof.
  intros context i rest env local result opc a b va vb Context E Allowed Ha Hb Range Run.
  destruct (tc_erase_scalar_inv _ _ _ _ E) as [o [-> [O Rs]]];cbn in O,Rs.
  cbn [eval_pure_prefix] in Run.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction result o [a;b]) env) as [mid|x| |x|x] eqn:I;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite Ha,Hb in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ opc) in V;[|exact O|cbn in Allowed|-*;tauto].
  rewrite Rs,tc_make_index_small in V by exact Range;subst v.
  exists mid;split;[exact (tc_keeps_fresh _ _ _ _ B)|split;[exact (tc_fresh _ _ _ _ B)|exact Run]].
Qed.

(** The values of the grouped row prefix. *)
Definition xq_row_base r oc ocg bstride gstride := (r/oc)*bstride+((r mod oc)/ocg)*gstride.
Definition xq_row_wbase r oc ocg gweights taps := ((r mod oc)/ocg)*gweights+((r mod oc) mod ocg)*taps.

Local Ltac bnd := cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia.
Theorem xq_row_prefix : forall syntax ids context entered rowenv r oc ocg bstride gstride gweights taps lout,
  check_execution_context Index64 context=Returned tt ->
  map tc_erase (wf_row_prefix syntax)=xq_row_template syntax ids ->
  entered (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  entered (tid_oc (xqi_base ids))=Some (ScalarBinding (Bits Index oc)) ->
  entered (xqi_group_channels ids)=Some (ScalarBinding (Bits Index ocg)) ->
  entered (tid_bstride (xqi_base ids))=Some (ScalarBinding (Bits Index bstride)) ->
  entered (xqi_group_stride ids)=Some (ScalarBinding (Bits Index gstride)) ->
  entered (xqi_group_weights ids)=Some (ScalarBinding (Bits Index gweights)) ->
  entered (tid_kw (xqi_base ids))=Some (ScalarBinding (Bits Index taps)) ->
  entered (tid_lout (xqi_base ids))=Some (ScalarBinding (Bits Index lout)) ->
  0<=r -> r<scalar_half Index64 Index -> 0<oc -> 0<ocg -> 0<=bstride -> 0<=gstride -> 0<=gweights -> 0<=taps -> 0<=lout ->
  xq_row_base r oc ocg bstride gstride<scalar_half Index64 Index ->
  xq_row_wbase r oc ocg gweights taps<scalar_half Index64 Index ->
  r*lout<scalar_half Index64 Index ->
  eval_pure_prefix Index64 context (wf_row_prefix syntax) entered=Returned rowenv ->
  tc_keeps entered rowenv /\
  rowenv (tid_base (xqi_base ids))=Some (ScalarBinding (Bits Index (xq_row_base r oc ocg bstride gstride))) /\
  rowenv (tid_wbase (xqi_base ids))=Some (ScalarBinding (Bits Index (xq_row_wbase r oc ocg gweights taps))) /\
  rowenv (tid_obase (xqi_base ids))=Some (ScalarBinding (Bits Index (r*lout))).
Proof.
  intros syntax ids context entered rowenv r oc ocg bstride gstride gweights taps lout Context Row Hr Hoc Hocg Hbs Hgs Hgw
    Htaps Hlout R0 RowBound O0 G0 B0 S0 W0 T0 L0 BaseBound WbaseBound OutBound Run.
  split;[exact (tc_pure_keeps _ _ _ _ Run)|].
  unfold xq_row_base,xq_row_wbase in *.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  assert (Q:0<=r/oc<=r) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (M:0<=r mod oc<oc) by (apply Z.mod_pos_bound;lia).
  assert (MR:r mod oc<=r) by (apply Z.mod_le;lia).
  assert (GQ:0<=(r mod oc)/ocg<=r mod oc) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (GM:0<=(r mod oc) mod ocg<ocg) by (apply Z.mod_pos_bound;lia).
  assert (GMR:(r mod oc) mod ocg<=r mod oc) by (apply Z.mod_le;lia).
  assert (P1:0<=r/oc*bstride) by nia.
  assert (P2:0<=(r mod oc)/ocg*gstride) by nia.
  assert (P3:0<=(r mod oc)/ocg*gweights) by nia.
  assert (P4:0<=(r mod oc) mod ocg*taps) by nia.
  assert (P5:0<=r*lout) by nia.
  unfold xq_row_template in Row;cbv zeta in Row.
  destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 rest]]]]]]]]]]]];
    cbn [map] in Row;try discriminate.
  injection Row as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E0 ltac:(cbn;tauto) Hr Hoc ltac:(bnd) Run)
    as [e1 [K1 [Hbatch Run1]]];cbn [tc_binary_value] in Hbatch.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E1 ltac:(cbn;tauto) (K1 _ _ Hr) (K1 _ _ Hoc) ltac:(bnd) Run1)
    as [e2 [K2 [Hchannel Run2]]];cbn [tc_binary_value] in Hchannel.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E2 ltac:(cbn;tauto) Hchannel (K2 _ _ (K1 _ _ Hocg))
    ltac:(bnd) Run2) as [e3 [K3 [Hgroup Run3]]];cbn [tc_binary_value] in Hgroup.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E3 ltac:(cbn;tauto) (K3 _ _ Hchannel) (K3 _ _ (K2 _ _ (K1 _ _ Hocg)))
    ltac:(bnd) Run3) as [e4 [K4 [Hlocal Run4]]];cbn [tc_binary_value] in Hlocal.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E4 ltac:(cbn;tauto) (K4 _ _ (K3 _ _ (K2 _ _ Hbatch)))
    (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hbs)))) ltac:(bnd) Run4) as [e5 [K5 [Hbb Run5]]];
    cbn [tc_binary_value] in Hbb.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E5 ltac:(cbn;tauto) (K5 _ _ (K4 _ _ Hgroup))
    (K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hgs))))) ltac:(bnd) Run5) as [e6 [K6 [Hgb Run6]]];
    cbn [tc_binary_value] in Hgb.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E6 ltac:(cbn;tauto) (K6 _ _ Hbb) Hgb
    ltac:(bnd) Run6) as [e7 [K7 [Hbase Run7]]];cbn [tc_binary_value] in Hbase.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E7 ltac:(cbn;tauto) (K7 _ _ (K6 _ _ (K5 _ _ (K4 _ _ Hgroup))))
    (K7 _ _ (K6 _ _ (K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hgw))))))) ltac:(bnd) Run7)
    as [e8 [K8 [Hgw' Run8]]];cbn [tc_binary_value] in Hgw'.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E8 ltac:(cbn;tauto) (K8 _ _ (K7 _ _ (K6 _ _ (K5 _ _ Hlocal))))
    (K8 _ _ (K7 _ _ (K6 _ _ (K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Htaps)))))))) ltac:(bnd) Run8)
    as [e9 [K9 [Hlw Run9]]];cbn [tc_binary_value] in Hlw.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E9 ltac:(cbn;tauto) (K9 _ _ Hgw') Hlw
    ltac:(bnd) Run9) as [e10 [K10 [Hwbase Run10]]];cbn [tc_binary_value] in Hwbase.
  destruct (xq_pure_index_op _ _ _ _ _ _ _ _ _ _ _ Context E10 ltac:(cbn;tauto)
    (K10 _ _ (K9 _ _ (K8 _ _ (K7 _ _ (K6 _ _ (K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hr))))))))))
    (K10 _ _ (K9 _ _ (K8 _ _ (K7 _ _ (K6 _ _ (K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hlout))))))))))
    ltac:(bnd) Run10) as [e11 [K11 [Hobase Run11]]];cbn [tc_binary_value] in Hobase.
  cbn [eval_pure_prefix] in Run11;injection Run11 as <-.
  split;[exact (K11 _ _ (K10 _ _ (K9 _ _ (K8 _ _ Hbase))))|split;[exact (K11 _ _ Hwbase)|exact Hobase]].
Qed.
