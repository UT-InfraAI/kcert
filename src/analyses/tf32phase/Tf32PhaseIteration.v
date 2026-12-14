(** One phased axis and the flag conjunction of the TF32 phase-convolution fold body (#442): a
    successful run of an axis binds its column, inside flag and aligned flag to their integer
    semantics; the conjunction of the flags binds their left-to-right conjunction. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref TypedMemory TypedStorage TypedMemref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.correspondence Require Import SourceLoadedBits.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.software Require Import SoftwareApproxSteps.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvIteration.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
Import ListNotations.
Open Scope Z_scope.

(** ** The integer semantics of one phased axis
    Output coordinate [o], tap [k], dilation [dl], padding [pad], step [st], input extent [ext]
    (zero-inserted extent [st*ext]) and the wrap shift. *)
Record tq_zaxis := {qz_o:Z;qz_k:Z;qz_dl:Z;qz_pad:Z;qz_step:Z;qz_ext:Z;qz_shift:Z}.
Definition qz_sum z := qz_o z+qz_k z*qz_dl z.
Definition qz_inside z := (qz_pad z<=?qz_sum z)&&(qz_sum z<=?qz_pad z+qz_step z*(qz_ext z-1)).
Definition qz_dilated z := (qz_sum z+qz_shift z) mod (qz_step z*qz_ext z).
Definition qz_aligned z := qz_dilated z mod qz_step z=?0.
Definition qz_column z := qz_dilated z/qz_step z.

(** The axis' identities are bound to its values. *)
Record tq_axis_ready (env:runtime_environment) (a:tq_axis_ids) (zero o k:nat) (z:tq_zaxis) : Prop := {
  qar_o:env o=Some (ScalarBinding (Bits Index (qz_o z)));
  qar_k:env k=Some (ScalarBinding (Bits Index (qz_k z)));
  qar_zero:env zero=Some (ScalarBinding (Bits Index 0));
  qar_dil:if tqa_dilated a then env (tqa_dil a)=Some (ScalarBinding (Bits Index (qz_dl z))) else qz_dl z=1;
  qar_pad:env (tqa_pad a)=Some (ScalarBinding (Bits Index (qz_pad z)));
  qar_limit:env (tqa_limit a)=Some (ScalarBinding (Bits Index (qz_pad z+qz_step z*(qz_ext z-1))));
  qar_extent:env (tqa_extent a)=Some (ScalarBinding (Bits Index (qz_step z*qz_ext z)));
  qar_shift:env (tqa_shift a)=Some (ScalarBinding (Bits Index (qz_shift z)));
  qar_step:env (tqa_step a)=Some (ScalarBinding (Bits Index (qz_step z)));
  qar_range:0<=qz_o z /\ 0<=qz_k z /\ 0<qz_dl z /\ 0<=qz_pad z /\ 0<qz_step z /\ 0<qz_ext z /\ 0<=qz_shift z /\
    qz_sum z+qz_shift z<9223372036854775808 /\ qz_pad z+qz_step z*qz_ext z<9223372036854775808}.
Lemma tq_axis_ready_keep : forall env env' a zero o k z,tq_axis_ready env a zero o k z -> tc_keeps env env' ->
  tq_axis_ready env' a zero o k z.
Proof.
  intros env env' a zero o k z [O K Z D P L E S St R] Keep;constructor;try (apply Keep;assumption);try assumption.
  destruct (tqa_dilated a);[apply Keep;exact D|exact D].
Qed.
(** The axis' results after it ran. *)
Definition tq_axis_done (env:runtime_environment) (a:tq_axis_ids) (z:tq_zaxis) : Prop :=
  env (tqa_column a)=Some (ScalarBinding (Bits Index (qz_column z))) /\
  env (tqa_inside a)=Some (ScalarBinding (Bits (Integer W1) (tg_flag (qz_inside z)))) /\
  env (tqa_aligned a)=Some (ScalarBinding (Bits (Integer W1) (tg_flag (qz_aligned z)))).
Lemma tq_axis_done_keep : forall env env' a z,tq_axis_done env a z -> tc_keeps env env' -> tq_axis_done env' a z.
Proof. intros env env' a z [C [I A]] Keep;split;[apply Keep,C|split;[apply Keep,I|apply Keep,A]]. Qed.

Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Ltac tq_step E Run Run' H := tg_step_in Context E Run Run' H.

(** ** One phased axis *)
Theorem tq_axis_exec : forall a zero o k z instructions rest fuel env memory types returned final,
  map tc_erase instructions=tq_axis_template a zero o k -> tq_axis_ready env a zero o k z ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ tq_axis_done env' a z /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  intros a zero o k z instructions rest fuel env memory types returned final Template Ready Run.
  destruct Ready as [Ho Hk Hz Dil Hp Hl He Hs Hst [O0 [K0 [Dl0 [P0 [St0 [E0 [Sh0 [Bound PE]]]]]]]]].
  unfold qz_sum in Bound.
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  assert (Sp:0<=qz_k z*qz_dl z<=qz_o z+qz_k z*qz_dl z) by nia.
  assert (Ex:0<qz_step z*qz_ext z) by nia.
  assert (Mod:0<=(qz_o z+qz_k z*qz_dl z+qz_shift z) mod (qz_step z*qz_ext z)<qz_step z*qz_ext z) by (apply Z.mod_pos_bound;lia).
  assert (Ph:0<=((qz_o z+qz_k z*qz_dl z+qz_shift z) mod (qz_step z*qz_ext z)) mod qz_step z<qz_step z)
    by (apply Z.mod_pos_bound;lia).
  assert (Dv:0<=((qz_o z+qz_k z*qz_dl z+qz_shift z) mod (qz_step z*qz_ext z))/qz_step z<=
    (qz_o z+qz_k z*qz_dl z+qz_shift z) mod (qz_step z*qz_ext z)) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (Lim:0<=qz_pad z+qz_step z*(qz_ext z-1)<9223372036854775808) by nia.
  unfold tq_axis_done,qz_column,qz_aligned,qz_dilated,qz_inside,qz_sum;unfold tq_axis_template in Template.
  destruct (tqa_dilated a) eqn:Dilated;cbn [app] in Template;
    (match type of Dil with qz_dl z=1=>rewrite Dil in * | _=>idtac end);
    rewrite ?Z.mul_1_r in *;
    (destruct instructions as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 rest']]]]]]]]]]];cbn [map] in Template;
     try discriminate;
     injection Template as;
     repeat match goal with Hn:map tc_erase ?r=[] |- _=>apply map_eq_nil in Hn;subst r end;cbn [fold_right] in Run);
    repeat match goal with E:tc_erase ?i=ScalarInstruction _ _ _,R:eval_region_in_context _ _ _ _ _ _ (RegionDo ?i _) _ _=_ |- _=>
      let R':=fresh "Run" in let Hn:=fresh "Hv" in tq_step E R R' Hn end;
    unfold tg_flag;cbn iota beta;
    do 2 eexists;(split;[eassumption|]);(split;[split;[eassumption|split;eassumption]|eassumption]).
Qed.

(** ** All axes, outer first *)
Theorem tq_axes_exec : forall zero (axes:list (tq_axis_ids*nat*nat)) zs instructions rest fuel env memory types returned final,
  map tc_erase instructions=flat_map (fun '(a,o,k)=>tq_axis_template a zero o k) axes ->
  Forall2 (fun '(a,o,k) z=>tq_axis_ready env a zero o k z) axes zs ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ Forall2 (fun '(a,_,_) z=>tq_axis_done env' a z) axes zs /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  intros zero;induction axes as [|[[a o] k] axes IH];intros zs instructions rest fuel env memory types returned final Template Ready Run.
  - inversion Ready;subst;destruct instructions;[|discriminate].
    exists fuel,env;split;[intros ? ? X;exact X|split;[constructor|exact Run]].
  - inversion Ready as [|? z ? zs' Here Later];subst.
    cbn [flat_map] in Template.
    destruct (map_eq_app _ _ _ _ Template) as [first [second [-> [First Second]]]].
    rewrite fold_right_app in Run.
    destruct (tq_axis_exec a zero o k z first _ fuel env memory types returned final First Here Run) as [f1 [e1 [K1 [Done1 Run1]]]].
    assert (Later1:Forall2 (fun '(a,o,k) z=>tq_axis_ready e1 a zero o k z) axes zs').
    { eapply Forall2_impl;[|exact Later];intros [[a' o'] k'] z' R;exact (tq_axis_ready_keep _ _ _ _ _ _ _ R K1). }
    destruct (IH zs' second rest f1 e1 memory types returned final Second Later1 Run1) as [f2 [e2 [K2 [Done2 Run2]]]].
    exists f2,e2;split;[exact (tc_keeps_trans _ _ _ K1 K2)|split;[constructor;[exact (tq_axis_done_keep _ _ _ _ Done1 K2)|exact Done2]|exact Run2]].
Qed.

(** ** The left-to-right conjunction of the flags *)
Lemma tq_last_default : forall (l:list nat) x d d',last (x::l) d=last (x::l) d'.
Proof. induction l as [|y l IH];intros x d d';[reflexivity|];change (last (y::l) d=last (y::l) d');apply IH. Qed.
Theorem tq_and_exec : forall flags values acc b0 ands instructions rest fuel env memory types returned final,
  map tc_erase instructions=tq_and_chain acc flags ands -> List.length ands=List.length flags ->
  env acc=Some (ScalarBinding (Bits (Integer W1) (tg_flag b0))) ->
  Forall2 (fun id b=>env id=Some (ScalarBinding (Bits (Integer W1) (tg_flag b)))) flags values ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\
  env' (last ands acc)=Some (ScalarBinding (Bits (Integer W1) (tg_flag (fold_left andb values b0)))) /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  induction flags as [|fl flags IH];intros values acc b0 ands instructions rest fuel env memory types returned final Template Length
    Hacc Flags Run.
  - inversion Flags;subst;destruct ands;[|discriminate].
    cbn in Template;destruct instructions;[|discriminate].
    exists fuel,env;split;[intros ? ? X;exact X|split;[exact Hacc|exact Run]].
  - inversion Flags as [|? b ? bs Hf Rest];subst.
    destruct ands as [|a ands];[discriminate|];cbn in Length.
    destruct instructions as [|i0 rest0];cbn [tq_and_chain map] in Template;[discriminate|].
    injection Template as E0 Template.
    cbn [fold_right] in Run.
    assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
    unfold tg_flag in Hacc,Hf.
    tq_step E0 Run Run1 Ha.
    assert (Ha':forall env1,env1 a=Some (ScalarBinding (Bits (Integer W1) (if b0&&b then 1 else 0))) ->
      env1 a=Some (ScalarBinding (Bits (Integer W1) (tg_flag (b0&&b))))) by (intros;unfold tg_flag;assumption).
    match goal with R:eval_region_in_context ?f1 _ _ _ _ _ (fold_right RegionDo rest rest0) ?e1 memory=_,
      K:tc_keeps env ?e1 |- _=>
      assert (Rest1:Forall2 (fun id b=>e1 id=Some (ScalarBinding (Bits (Integer W1) (tg_flag b)))) flags bs)
        by (eapply Forall2_impl;[|exact Rest];intros id v Known;apply K;exact Known);
      destruct (IH bs a (b0&&b) ands rest0 rest f1 e1 memory types returned final Template ltac:(lia) (Ha' _ Ha) Rest1 R)
        as [f2 [e2 [K2 [Last Run2]]]];
      exists f2,e2;split;[exact (tc_keeps_trans _ _ _ K K2)|split;[|exact Run2]]
    end.
    cbn [fold_left];destruct ands as [|a' ands];[exact Last|].
    change (last (a::a'::ands) acc) with (last (a'::ands) acc);rewrite (tq_last_default ands a' acc a);exact Last.
Qed.
End Graph.
