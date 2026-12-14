(** One iteration of the TF32 convolution fold body. A successful iteration returns
    [fma(rna(w[wbase+t]), rna(x[base + local]), acc)] for an inside term and [acc] for an
    outside one, where [local] is the in-batch input offset the window decomposition computes
    ([tg_zlocal]) and the words are the source's own loads, and leaves memory unchanged. *)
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
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
Import ListNotations.
Open Scope Z_scope.

(** ** The integer semantics of one axis
    Output coordinate [o], tap [k], stride [st], dilation [dl], padding [pad] and extent [ext]. *)
Record tg_zaxis := {tz_o:Z;tz_k:Z;tz_st:Z;tz_dl:Z;tz_pad:Z;tz_ext:Z}.
Definition tz_sum z := tz_o z*tz_st z+tz_k z*tz_dl z.
Definition tg_zin pad ext v := (pad<=?v)&&(v<=?ext+pad-1).
Definition tg_zcoord (padded:bool) pad ext v := if padded then (v+(ext-pad)) mod ext else v.
Definition tz_coord a z := tg_zcoord (tax_padded a) (tz_pad z) (tz_ext z) (tz_sum z).
Definition tz_inside a z := if tax_padded a then tg_zin (tz_pad z) (tz_ext z) (tz_sum z) else true.
Definition tg_flag (b:bool) : Z := if b then 1 else 0.

(** The axis' identities are bound to its values. *)
Record tg_axis_ready (env:runtime_environment) (a:tg_axis_ids) (o k:nat) (z:tg_zaxis) : Prop := {
  tar_o:env o=Some (ScalarBinding (Bits Index (tz_o z)));
  tar_k:env k=Some (ScalarBinding (Bits Index (tz_k z)));
  tar_step:if tax_strided a then env (tax_step a)=Some (ScalarBinding (Bits Index (tz_st z))) else tz_st z=1;
  tar_dil:if tax_dilated a then env (tax_dil a)=Some (ScalarBinding (Bits Index (tz_dl z))) else tz_dl z=1;
  tar_pad:if tax_padded a then
    env (tax_pad a)=Some (ScalarBinding (Bits Index (tz_pad z))) /\
    env (tax_limit a)=Some (ScalarBinding (Bits Index (tz_ext z+tz_pad z-1))) /\
    env (tax_extent a)=Some (ScalarBinding (Bits Index (tz_ext z))) /\
    env (tax_shift a)=Some (ScalarBinding (Bits Index (tz_ext z-tz_pad z)))
   else True;
  tar_range:0<=tz_o z /\ 0<=tz_k z /\ 0<tz_st z /\ 0<tz_dl z /\ 0<=tz_pad z<tz_ext z /\
    tz_sum z+tz_ext z<9223372036854775808}.
Lemma tg_axis_ready_keep : forall env env' a o k z,tg_axis_ready env a o k z -> tc_keeps env env' -> tg_axis_ready env' a o k z.
Proof.
  intros env env' a o k z [O K S D P R] Keep;constructor;try (apply Keep;assumption);try assumption.
  - destruct (tax_strided a);[apply Keep;exact S|exact S].
  - destruct (tax_dilated a);[apply Keep;exact D|exact D].
  - destruct (tax_padded a);[destruct P as [P1 [P2 [P3 P4]]];repeat split;apply Keep;assumption|exact I].
Qed.
(** The axis' results after it ran. *)
Definition tg_axis_done (env:runtime_environment) (a:tg_axis_ids) (z:tg_zaxis) : Prop :=
  env (tg_axis_coord a)=Some (ScalarBinding (Bits Index (tz_coord a z))) /\
  (tax_padded a=true -> env (tax_inside a)=Some (ScalarBinding (Bits (Integer W1) (tg_flag (tz_inside a z))))).
Lemma tg_axis_done_keep : forall env env' a z,tg_axis_done env a z -> tc_keeps env env' -> tg_axis_done env' a z.
Proof. intros env env' a z [C I] Keep;split;[apply Keep,C|intros P;apply Keep,I,P]. Qed.

Lemma tg_flag_bits : forall b:bool,make_bits Index64 (Integer W1) (if b then 1 else 0)=Bits (Integer W1) (if b then 1 else 0).
Proof. intros [|];reflexivity. Qed.
Lemma tg_land_flags : forall a b:bool,
  make_bits Index64 (Integer W1) (Z.land (if a then 1 else 0) (if b then 1 else 0))=Bits (Integer W1) (if a&&b then 1 else 0).
Proof. intros [|] [|];reflexivity. Qed.

Ltac tg_transport B :=
  match type of B with bind_fresh ?env _ _=Returned ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>apply (tc_fresh_keep _ _ _ _ _ _ B) in H end;
    repeat match goal with H:tc_word_constants ?i env |- _=>apply (fun C=>tc_word_constants_keep _ _ _ C (tc_keeps_fresh _ _ _ _ B)) in H end;
    repeat match goal with H:tg_axis_ready env _ _ _ _ |- _=>apply (fun R=>tg_axis_ready_keep _ _ _ _ _ _ R (tc_keeps_fresh _ _ _ _ B)) in H end;
    repeat match goal with H:tg_axis_done env _ _ |- _=>apply (fun R=>tg_axis_done_keep _ _ _ _ R (tc_keeps_fresh _ _ _ _ B)) in H end;
    repeat match goal with H:tc_keeps ?first env |- _=>apply (fun K=>tc_keeps_trans _ _ _ K (tc_keeps_fresh _ _ _ _ B)) in H end
  end.
(** One scalar instruction: an index operation below [2^63], an index comparison or a flag conjunction.
    [Context] is the hypothesis that the execution context checks. *)
Ltac tg_step_in Context E Run Run' H :=
  let o:=fresh "o" in let O:=fresh "O" in let Rs:=fresh "Rs" in
  destruct (tc_erase_scalar_inv _ _ _ _ E) as [o [-> [O Rs]]];
  cbn [tc_index_op tg_uge tg_ule tg_flag_and tc_op scalar_instruction scalar_result] in O,Rs;
  let f:=fresh "f" in let e:=fresh "e" in let m:=fresh "m" in let I:=fresh "I" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]];clear Run;
  let vs:=fresh "vs" in let v:=fresh "v" in let L:=fresh "L" in let V:=fresh "V" in let B:=fresh "B" in
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;
  cbn [lookup_scalars] in L;
  repeat match goal with Hb:?env ?x=Some (ScalarBinding _) |- _=>
    match type of L with context[?env x] =>rewrite Hb in L end end;
  cbn [bind_execution] in L;injection L as <-;
  first [apply (tc_eval_compare _ _ _ _ _ _ _ O) in V;rewrite Rs in V;cbn [compare_bits] in V;rewrite tg_flag_bits in V
        |apply (tc_eval_binary _ _ And) in V;[rewrite Rs in V;cbn [tc_binary_value] in V;rewrite tg_land_flags in V|exact O|cbn;tauto]
        |apply (tc_eval_binary _ _ (match scalar_instruction o with Binary c=>c | _=>Add end)) in V;
          [rewrite O,Rs in V;cbn [tc_binary_value] in V;rewrite tc_index_value in V by
            (change (scalar_half Index64 Index) with 9223372036854775808;lia)|rewrite O;reflexivity|rewrite O;cbn;tauto]];
  subst v;pose proof (tc_fresh _ _ _ _ B) as H;tg_transport B;clear B.
(** Every scalar instruction at the head of a known run. *)
Ltac tg_steps_in Context :=
  repeat match goal with E:tc_erase ?i=ScalarInstruction _ _ _,R:eval_region_in_context _ _ _ _ _ _ (RegionDo ?i _) _ _=_ |- _=>
    let R':=fresh "Run" in let Hn:=fresh "Hv" in tg_step_in Context E R R' Hn end.

Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Ltac tg_step E Run Run' H := tg_step_in Context E Run Run' H.

(** ** One axis *)
Theorem tg_axis_exec : forall a o k z instructions rest fuel env memory types returned final,
  map tc_erase instructions=tg_axis_template a o k -> tg_axis_ready env a o k z ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ tg_axis_done env' a z /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  intros a o k z instructions rest fuel env memory types returned final Template Ready Run.
  destruct Ready as [Ho Hk Step Dil Pad [O0 [K0 [St0 [Dl0 [Pd Bound]]]]]].
  unfold tz_sum in Bound.
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  assert (Sc:0<=tz_o z*tz_st z<=tz_o z*tz_st z+tz_k z*tz_dl z) by nia.
  assert (Sp:0<=tz_k z*tz_dl z<=tz_o z*tz_st z+tz_k z*tz_dl z) by nia.
  assert (Mod:0<=(tz_o z*tz_st z+tz_k z*tz_dl z+(tz_ext z-tz_pad z)) mod tz_ext z<tz_ext z) by (apply Z.mod_pos_bound;lia).
  unfold tg_axis_done,tz_coord,tz_inside,tg_axis_coord,tz_sum;unfold tg_axis_template in Template.
  destruct (tax_strided a) eqn:Strided;destruct (tax_dilated a) eqn:Dilated;destruct (tax_padded a) eqn:Padded;
    cbn [app] in Template;
    (match type of Pad with _ /\ _=>destruct Pad as [Hp [Hl [He Hs]]] | _=>clear Pad end);
    (match type of Step with tz_st z=1=>rewrite Step in * | _=>idtac end);
    (match type of Dil with tz_dl z=1=>rewrite Dil in * | _=>idtac end);
    rewrite ?Z.mul_1_r in *;
    (destruct instructions as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 rest']]]]]]]];cbn [map] in Template;try discriminate;
     injection Template as;
     repeat match goal with Hn:map tc_erase ?r=[] |- _=>apply map_eq_nil in Hn;subst r end;cbn [fold_right] in Run);
    repeat match goal with E:tc_erase ?i=ScalarInstruction _ _ _,R:eval_region_in_context _ _ _ _ _ _ (RegionDo ?i _) _ _=_ |- _=>
      let R':=fresh "Run" in let Hn:=fresh "Hv" in tg_step E R R' Hn end;
    unfold tg_zcoord,tg_flag,tg_zin;cbn iota beta;
    do 2 eexists;(split;[eassumption|]);
    (split;[split;[eassumption|first [intros X;discriminate X|intros _;eassumption]]|eassumption]).
Qed.

(** ** All axes, outer first *)
Theorem tg_axes_exec : forall (axes:list (tg_axis_ids*nat*nat)) zs instructions rest fuel env memory types returned final,
  map tc_erase instructions=flat_map (fun '(a,o,k)=>tg_axis_template a o k) axes ->
  Forall2 (fun '(a,o,k) z=>tg_axis_ready env a o k z) axes zs ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ Forall2 (fun '(a,_,_) z=>tg_axis_done env' a z) axes zs /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  induction axes as [|[[a o] k] axes IH];intros zs instructions rest fuel env memory types returned final Template Ready Run.
  - inversion Ready;subst;destruct instructions;[|discriminate].
    exists fuel,env;split;[intros ? ? X;exact X|split;[constructor|exact Run]].
  - inversion Ready as [|? z ? zs' Here Later];subst.
    cbn [flat_map] in Template.
    destruct (map_eq_app _ _ _ _ Template) as [first [second [-> [First Second]]]].
    rewrite fold_right_app in Run.
    destruct (tg_axis_exec a o k z first _ fuel env memory types returned final First Here Run) as [f1 [e1 [K1 [Done1 Run1]]]].
    assert (Later1:Forall2 (fun '(a,o,k) z=>tg_axis_ready e1 a o k z) axes zs').
    { eapply Forall2_impl;[|exact Later];intros [[a' o'] k'] z' R;exact (tg_axis_ready_keep _ _ _ _ _ _ R K1). }
    destruct (IH zs' second rest f1 e1 memory types returned final Second Later1 Run1) as [f2 [e2 [K2 [Done2 Run2]]]].
    exists f2,e2;split;[exact (tc_keeps_trans _ _ _ K1 K2)|split;[constructor;[exact (tg_axis_done_keep _ _ _ _ Done1 K2)|exact Done2]|exact Run2]].
Qed.

(** ** The conjunction of the inside flags *)
Definition tg_and_list (flags:list nat) and1 and2 :=
  match flags with
  | i0::i1::rest=>ScalarInstruction and1 tg_flag_and [i0;i1]::
    match rest with i2::_=>[ScalarInstruction and2 tg_flag_and [and1;i2]] | []=>[] end
  | _=>[] end.
Definition tg_and_id (flags:list nat) and1 and2 :=
  match flags with [i]=>i | [_;_]=>and1 | []=>0%nat | _=>and2 end.
Theorem tg_and_exec : forall flags values and1 and2 instructions rest fuel env memory types returned final,
  map tc_erase instructions=tg_and_list flags and1 and2 -> (List.length flags<=3)%nat ->
  Forall2 (fun id b=>env id=Some (ScalarBinding (Bits (Integer W1) (tg_flag b)))) flags values ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\
  (flags<>[] -> env' (tg_and_id flags and1 and2)=Some (ScalarBinding (Bits (Integer W1) (tg_flag (forallb (fun b=>b) values))))) /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  intros flags values and1 and2 instructions rest fuel env memory types returned final Template Length Flags Run.
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  inversion Flags as [|i0 b0 flags0 values0 F0 Rest0];subst.
  - destruct instructions;[|discriminate];exists fuel,env;split;[exact Keep0|split;[intros X;congruence|exact Run]].
  - inversion Rest0 as [|i1 b1 flags1 values1 F1 Rest1];subst.
    + destruct instructions;[|discriminate];exists fuel,env;split;[exact Keep0|split;[|exact Run]].
      intros _;cbn;rewrite F0;unfold tg_flag;destruct b0;reflexivity.
    + inversion Rest1 as [|i2 b2 flags2 values2 F2 Rest2];subst.
      * destruct instructions as [|j0 [|j1 rest']];cbn [tg_and_list map] in Template;try discriminate.
        injection Template as E0;cbn [fold_right] in Run.
        unfold tg_flag in F0,F1.
        tg_step E0 Run Run1 H1.
        exists f,e;split;[exact Keep0|split;[|exact Run1]].
        intros _;cbn;rewrite H1;destruct b0,b1;reflexivity.
      * inversion Rest2 as [|i3 b3 flags3 values3 F3 Rest3];subst;[|cbn in Length;lia].
        destruct instructions as [|j0 [|j1 [|j2 rest']]];cbn [tg_and_list map] in Template;try discriminate.
        injection Template as E0 E1;cbn [fold_right] in Run.
        unfold tg_flag in F0,F1,F2.
        tg_step E0 Run Run1 H1;tg_step E1 Run1 Run2 H2.
        exists f0,e0;split;[exact Keep0|split;[|exact Run2]].
        intros _;cbn;rewrite H2;destruct b0,b1,b2;reflexivity.
Qed.

End Graph.

(** ** The weight address
    [woff] is the offset the address adds to [wbase]: the induction [t], or with the flipped
    layout [ic*(OC*TAPS) + ((tap+1)*(TAPS-1)) mod TAPS] (#431). *)
Record tg_weight_ready syntax ids (env:runtime_environment) (t wbase woff:Z) : Prop := {
  twr_t:env (wf_induction syntax)=Some (ScalarBinding (Bits Index t));
  twr_wbase:env (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase));
  twr_range:0<=t /\ 0<=wbase /\ wbase+woff<9223372036854775808;
  twr_layout:if tgi_flipped ids then exists ic tap taps ws,
    env (tid_ic (tgi_base ids))=Some (ScalarBinding (Bits Index ic)) /\
    env (tid_tap (tgi_base ids))=Some (ScalarBinding (Bits Index tap)) /\
    env (tid_kw (tgi_base ids))=Some (ScalarBinding (Bits Index taps)) /\
    env (tgi_wstride ids)=Some (ScalarBinding (Bits Index ws)) /\
    env (tgi_last_tap ids)=Some (ScalarBinding (Bits Index (taps-1))) /\
    env (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) /\
    0<=ic /\ 0<=tap<taps /\ 0<=ws /\ taps*taps<9223372036854775808 /\
    woff=ic*ws+((tap+1)*(taps-1)) mod taps
   else woff=t}.
Lemma tg_weight_ready_keep : forall syntax ids env env' t wbase woff,
  tg_weight_ready syntax ids env t wbase woff -> tc_keeps env env' -> tg_weight_ready syntax ids env' t wbase woff.
Proof.
  intros syntax ids env env' t wbase woff [T W R L] Keep;constructor;try (apply Keep;assumption);try assumption.
  destruct (tgi_flipped ids);[|exact L].
  destruct L as [ic [tap [taps [ws [H1 [H2 [H3 [H4 [H5 [H6 Rest]]]]]]]]]].
  exists ic,tap,taps,ws;repeat split;try (apply Keep;assumption);tauto.
Qed.

Section Graph2.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Ltac tg_step E Run Run' H := tg_step_in Context E Run Run' H.

Theorem tg_weight_exec : forall syntax ids t wbase woff instructions rest fuel env memory types returned final,
  map tc_erase instructions=tg_weight_template syntax ids -> tg_weight_ready syntax ids env t wbase woff ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ env' (tid_widx (tgi_base ids))=Some (ScalarBinding (Bits Index (wbase+woff))) /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  intros syntax ids t wbase woff instructions rest fuel env memory types returned final Template [Ht Hw [T0 [W0 Bound]] Layout] Run.
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  unfold tg_weight_template in Template.
  destruct (tgi_flipped ids).
  - destruct Layout as [ic [tap [taps [ws [Hic [Htap [Htaps [Hws [Hlast [Hone [Ic0 [Tap0 [Ws0 [Sq Woff]]]]]]]]]]]]]].
    subst woff.
    assert (P:0<=(tap+1)*(taps-1)<=taps*taps) by nia.
    assert (M:0<=((tap+1)*(taps-1)) mod taps<taps) by (apply Z.mod_pos_bound;lia).
    assert (R0:0<=ic*ws) by nia.
    assert (Tb:taps<=taps*taps) by nia.
    destruct instructions as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 rest']]]]]];cbn [map] in Template;try discriminate.
    injection Template as E0 E1 E2 E3 E4 E5 Nil;apply map_eq_nil in Nil;subst rest'.
    cbn [fold_right] in Run.
    tg_step E0 Run Run1 Hrow1.
    tg_step E1 Run1 Run2 Hnext.
    tg_step E2 Run2 Run3 Hprod.
    tg_step E3 Run3 Run4 Hflip.
    tg_step E4 Run4 Run5 Hlocal.
    tg_step E5 Run5 Run6 Hidx.
    do 2 eexists;split;[eassumption|split;[exact Hidx|exact Run6]].
  - subst woff.
    destruct instructions as [|i0 rest'];cbn [map] in Template;try discriminate.
    injection Template as E0 Nil;apply map_eq_nil in Nil;subst rest'.
    cbn [fold_right] in Run.
    tg_step E0 Run Run1 Hidx.
    do 2 eexists;split;[eassumption|split;[exact Hidx|exact Run1]].
Qed.

(** ** The loads, roundings and fused multiply-add after the address *)
Theorem tg_load_exec : forall syntax ids (padded:bool) flag inside fuel env memory types returned final instructions
  col t woff acc base wbase xview wview row,
  map tc_erase instructions=tg_load_template syntax ids -> tg_paddedb syntax ids=padded ->
  tc_word_constants (tgi_base ids) env ->
  tg_weight_ready syntax ids env t wbase woff ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_rowv (tgi_base ids))=Some (ScalarBinding (Bits Index row)) ->
  env (tid_col (tgi_base ids))=Some (ScalarBinding (Bits Index col)) ->
  env (tid_base (tgi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  (padded=true -> env (tg_inside_id syntax ids)=Some (ScalarBinding (Bits (Integer W1) (tg_flag flag)))) ->
  inside=(if padded then flag else true) ->
  0<=row -> 0<=col -> 0<=base ->
  base+(row+col)<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [tid_next (tgi_base ids)]) instructions) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (if inside then fp32_fma_word
    (tf32_rna_word (tc_load_word cfg context memory wview (wbase+woff)))
    (tf32_rna_word (tc_load_word cfg context memory xview (base+(row+col)))) acc else acc))] /\ final=memory.
Proof.
  intros syntax ids padded flag inside fuel env memory types returned final instructions col t woff acc base wbase xview wview row
    Body Padded Constants Weight Hacc Vacc Hrow Hcol Hbase Hx Hw Hflag Inside R0 C0 B0 AddressBound Run.
  unfold tg_load_template in Body;cbv zeta in Body.
  destruct instructions as [|i0 [|i1 [|i2 rest]]];cbn [map app] in Body;try discriminate.
  injection Body as E0 E1 E2 Rest.
  destruct (map_eq_app _ _ _ _ Rest) as [wis [rest2 [-> [Wis Rest2]]]];clear Rest.
  cbn [fold_right] in Run;rewrite fold_right_app in Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  (* the input address and load *)
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  tg_step E0 Run Run1 Hlocal.
  tg_step E1 Run1 Run2 Haddr.
  apply tc_erase_load_inv in E2;subst i2.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run2) as [f3 [e3 [m3 [_ [I Run3]]]]];clear Run2.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hx in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Haddr in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidX];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hxv;tg_transport B;clear B.
  (* the weight address *)
  destruct (tg_weight_exec syntax ids t wbase woff wis _ _ _ memory types returned final Wis
    (tg_weight_ready_keep _ _ _ _ _ _ _ Weight Keep0) Run3) as [f4 [e4 [K4 [Hwidx Run4]]]];clear Run3.
  (* the weight load and the two roundings *)
  assert (Common:forall rest' fuel' returned' final' j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14,
    map tc_erase [j0;j1;j2;j3;j4;j5;j6;j7;j8;j9;j10;j11;j12;j13;j14]=
      [LoadInstruction (tid_w (tgi_base ids)) (tid_weight (tgi_base ids)) [tid_widx (tgi_base ids)]]++
      tc_rna_template (tgi_base ids) (tid_w (tgi_base ids)) (tid_wb (tgi_base ids)) (tid_wm (tgi_base ids)) (tid_wn (tgi_base ids))
        (tid_wa (tgi_base ids)) (tid_wk (tgi_base ids)) (tid_ws (tgi_base ids)) (tid_wr (tgi_base ids))++
      tc_rna_template (tgi_base ids) (tid_x (tgi_base ids)) (tid_xb (tgi_base ids)) (tid_xm (tgi_base ids)) (tid_xn (tgi_base ids))
        (tid_xa (tgi_base ids)) (tid_xk (tgi_base ids)) (tid_xs (tgi_base ids)) (tid_xr (tgi_base ids)) ->
    eval_region_in_context fuel' Index64 cfg context YieldExit types
      (fold_right RegionDo rest' [j0;j1;j2;j3;j4;j5;j6;j7;j8;j9;j10;j11;j12;j13;j14]) e4 memory=Returned (returned',final') ->
    exists fuel'' env'',tc_keeps e4 env'' /\
      env'' (tid_wr (tgi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word (tc_load_word cfg context memory wview (wbase+woff))))) /\
      env'' (tid_xr (tgi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word (tc_load_word cfg context memory xview (base+(row+col)))))) /\
      floating_raw_valid Binary32 (tc_load_word cfg context memory wview (wbase+woff)) /\
      floating_raw_valid Binary32 (tc_load_word cfg context memory xview (base+(row+col))) /\
      eval_region_in_context fuel'' Index64 cfg context YieldExit types rest' env'' memory=Returned (returned',final')).
  { intros rest' fuel' returned' final' j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 E Run'.
    unfold tc_rna_template in E;cbn [map app] in E.
    injection E as F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14.
    cbn [fold_right] in Run'.
    apply tc_erase_load_inv in F0;subst j0.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run') as [f5 [e5 [m5 [_ [I Run5]]]]];clear Run'.
    destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
    unfold lookup_runtime_view in Lv;rewrite (K4 _ _ Hw) in Lv;injection Lv as <-.
    cbn [lookup_scalars] in Li;rewrite Hwidx in Li;cbn [bind_execution] in Li;injection Li as <-.
    destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidW];clear Ld.
    pose proof (tc_fresh _ _ _ _ B) as Hwv;pose proof (tc_keeps_fresh _ _ _ _ B) as K5;clear B.
    pose proof (tc_word_constants_keep _ _ _ Constants (tc_keeps_trans _ _ _ K4 K5)) as C5.
    destruct (tc_rna_steps _ _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 F2 F3 F4 F5 F6 F7 C5 Hwv ValidW Run5)
      as [f12 [e12 [K12 [Hwr Run12]]]];clear Run5.
    destruct (tc_rna_steps _ _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F8 F9 F10 F11 F12 F13 F14
      (tc_word_constants_keep _ _ _ C5 K12) (K12 _ _ (K5 _ _ (K4 _ _ Hxv))) ValidX Run12) as [f19 [e19 [K19 [Hxr Run19]]]];clear Run12.
    exists f19,e19;split;[exact (tc_keeps_trans _ _ _ K5 (tc_keeps_trans _ _ _ K12 K19))|].
    split;[exact (K19 _ _ Hwr)|split;[exact Hxr|split;[exact ValidW|split;[exact ValidX|exact Run19]]]]. }
  assert (Fma:forall wr xr,floating_raw_valid Binary32 (tf32_rna_word wr) -> floating_raw_valid Binary32 (tf32_rna_word xr) ->
    forall i env' fuel' returned' final' rest' result,
    tc_erase i=FloatingInstruction result (FloatFMA Binary32 NearestEven) [tid_wr (tgi_base ids);tid_xr (tgi_base ids);nth 0 (wf_arguments syntax) 0%nat] ->
    env' (tid_wr (tgi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word wr))) ->
    env' (tid_xr (tgi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word xr))) ->
    env' (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) ->
    eval_region_in_context fuel' Index64 cfg context YieldExit types (RegionDo i rest') env' memory=Returned (returned',final') ->
    exists fuel'' env'',tc_keeps env' env'' /\
      env'' result=Some (FloatingBinding (FloatBits Binary32 (fp32_fma_word (tf32_rna_word wr) (tf32_rna_word xr) acc))) /\
      eval_region_in_context fuel'' Index64 cfg context YieldExit types rest' env'' memory=Returned (returned',final')).
  { intros wr xr VW VX i env' fuel' returned' final' rest' result E Hwr Hxr Ha Run'.
    apply tc_erase_floating_inv in E;subst i.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run') as [f20 [e20 [m20 [_ [I Run20]]]]];clear Run'.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
    cbn [lookup_bindings] in L;rewrite Hwr,Hxr,Ha in L;cbn [bind_execution] in L;injection L as <-.
    destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ VW VX Vacc) as [r Computed].
    rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ r VW VX Vacc Computed) in V;injection V as <-.
    exists f20,e20;split;[exact (tc_keeps_fresh _ _ _ _ B)|split;[|exact Run20]].
    rewrite (tc_fresh _ _ _ _ B);unfold fp32_fma_word;rewrite Computed;reflexivity. }
  assert (Finish:forall fuel' env' v,env' (tid_next (tgi_base ids))=Some (FloatingBinding (FloatBits Binary32 v)) ->
    eval_region_in_context fuel' Index64 cfg context YieldExit types (RegionEnd YieldExit [tid_next (tgi_base ids)]) env' memory=
      Returned (returned,final) -> returned=[FloatingBinding (FloatBits Binary32 v)] /\ final=memory).
  { intros fuel' env' v Hv Run'.
    destruct fuel' as [|f21];cbn [eval_region_in_context] in Run';rewrite Context in Run';cbn [bind_execution exit_eqb] in Run';
      [discriminate|].
    cbn [lookup_bindings] in Run';rewrite Hv in Run';cbn [bind_execution] in Run'.
    unfold check_runtime_region_result,check_typed_region_result in Run';cbn [bind_execution] in Run'.
    destruct (runtime_arguments_check _ _ _);[|discriminate].
    injection Run' as <- <-;split;reflexivity. }
  pose proof (K4 _ _ Hacc) as Hacc4.
  rewrite Padded in Rest2.
  destruct padded.
  - destruct rest2 as [|j0 [|j1 [|j2 [|j3 [|j4 [|j5 [|j6 [|j7 [|j8 [|j9 [|j10 [|j11 [|j12 [|j13 [|j14 [|j15
      [|j16 rest3]]]]]]]]]]]]]]]]];unfold tc_rna_template in Rest2;cbn [map app] in Rest2;try discriminate.
    injection Rest2 as E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 Nil.
    apply map_eq_nil in Nil;subst rest3.
    cbn [fold_right] in Run4.
    destruct (Common _ _ _ _ j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
      ltac:(unfold tc_rna_template;cbn [map app];rewrite E3,E4,E5,E6,E7,E8,E9,E10,E11,E12,E13,E14,E15,E16,E17;reflexivity) Run4)
      as [f19 [e19 [K19 [Hwr [Hxr [VW [VX Run19]]]]]]].
    destruct (Fma _ _ (tf32_rna_word_valid _ VW) (tf32_rna_word_valid _ VX) j15 e19 f19 _ _ _ _ E18 Hwr Hxr (K19 _ _ Hacc4) Run19)
      as [f20 [e20 [K20 [Hp Run20]]]].
    apply tc_erase_floating_inv in E19;subst j16.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run20) as [f21 [e21 [m21 [_ [I Run21]]]]];clear Run20.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
    cbn [lookup_bindings] in L;rewrite (K20 _ _ (K19 _ _ (K4 _ _ (Keep0 _ _ (Hflag eq_refl))))),Hp,(K20 _ _ (K19 _ _ Hacc4)) in L.
    cbn [bind_execution] in L;injection L as <-.
    unfold eval_floating in V;cbn [floating_operation_check floating_operation_operands] in V.
    destruct (runtime_arguments_check _ _ _);[|discriminate].
    cbn [andb eval_floating_payload bind_execution] in V.
    destruct (runtime_binding_check _ _ _);[|discriminate].
    injection V as <-.
    assert (Hv:e21 (tid_next (tgi_base ids))=Some (FloatingBinding (FloatBits Binary32 (if flag then fp32_fma_word
      (tf32_rna_word (tc_load_word cfg context memory wview (wbase+woff)))
      (tf32_rna_word (tc_load_word cfg context memory xview (base+(row+col)))) acc else acc)))).
    { rewrite (tc_fresh _ _ _ _ B);unfold tg_flag;destruct flag;reflexivity. }
    destruct (Finish _ _ _ Hv Run21) as [Returned Same];split;[|exact Same].
    rewrite Returned,Inside;reflexivity.
  - destruct rest2 as [|j0 [|j1 [|j2 [|j3 [|j4 [|j5 [|j6 [|j7 [|j8 [|j9 [|j10 [|j11 [|j12 [|j13 [|j14 [|j15
      rest3]]]]]]]]]]]]]]]];unfold tc_rna_template in Rest2;cbn [map app] in Rest2;try discriminate.
    injection Rest2 as E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 Nil.
    apply map_eq_nil in Nil;subst rest3.
    cbn [fold_right] in Run4.
    destruct (Common _ _ _ _ j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
      ltac:(unfold tc_rna_template;cbn [map app];rewrite E3,E4,E5,E6,E7,E8,E9,E10,E11,E12,E13,E14,E15,E16,E17;reflexivity) Run4)
      as [f19 [e19 [K19 [Hwr [Hxr [VW [VX Run19]]]]]]].
    destruct (Fma _ _ (tf32_rna_word_valid _ VW) (tf32_rna_word_valid _ VX) j15 e19 f19 _ _ _ _ E18 Hwr Hxr (K19 _ _ Hacc4) Run19)
      as [f20 [e20 [K20 [Hp Run20]]]].
    destruct (Finish _ _ _ Hp Run20) as [Returned Same];split;[|exact Same].
    rewrite Returned,Inside;reflexivity.
Qed.
End Graph2.
