(** One iteration of the TF32 source fold body. A successful iteration returns
    [fma(rna(w[wbase+t]), rna(x[base+(t/KW)*L+(j+t mod KW)]), acc)], where the
    words are the source's own loads, and leaves memory unchanged. *)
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
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold.
Import ListNotations.
Open Scope Z_scope.

(** The word a source load of [view] at element [index] returns. *)
Definition tc_load_word cfg context memory view (index:Z) :=
  match eval_runtime_memref_load Index64 cfg (execution_access_context context) memory
    (FloatingMemrefBinding Binary32 view) [Bits Index index] with
  | Returned (FloatingBinding (FloatBits Binary32 raw))=>raw | _=>0 end.

Lemma tc_fresh : forall env id value next,bind_fresh env id value=Returned next -> next id=Some value.
Proof. intros env id value next B;unfold bind_fresh in B;destruct (env id);[discriminate|];injection B as <-;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma tc_fresh_keep : forall env id value next other binding,bind_fresh env id value=Returned next ->
  env other=Some binding -> next other=Some binding.
Proof.
  intros env id value next other binding B Known;unfold bind_fresh in B;destruct (env id) eqn:E;[discriminate|].
  injection B as <-;destruct (Nat.eqb_spec other id);[subst;congruence|exact Known].
Qed.
Lemma tc_scalar_instruction : forall cfg context fuel run result operation operands env memory local final,
  check_execution_context Index64 context=Returned tt ->
  eval_instruction_in_context Index64 cfg context fuel run (ScalarInstruction result operation operands) env memory=Returned (local,final) ->
  exists values value,lookup_scalars env operands=Returned values /\ eval_scalar Index64 operation values=Returned value /\
  bind_fresh env result (ScalarBinding value)=Returned local /\ final=memory.
Proof.
  intros cfg context fuel run result operation operands env memory local final Context Run.
  unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  destruct (lookup_scalars env operands) as [values|r| |r|r] eqn:L1;cbn [bind_execution] in Run;try discriminate.
  destruct (eval_scalar Index64 operation values) as [value|r| |r|r] eqn:L2;cbn [bind_execution] in Run;try discriminate.
  destruct (bind_fresh env result (ScalarBinding value)) as [next|r| |r|r] eqn:B;cbn [bind_execution] in Run;try discriminate.
  injection Run as <- <-;exists values,value;repeat split;try assumption;reflexivity.
Qed.
Lemma tc_floating_instruction : forall cfg context fuel run result operation operands env memory local final,
  check_execution_context Index64 context=Returned tt ->
  eval_instruction_in_context Index64 cfg context fuel run (FloatingInstruction result operation operands) env memory=Returned (local,final) ->
  exists values value,lookup_bindings env operands=Returned values /\
  eval_floating_in (config_hardware cfg) Index64 operation values=Returned value /\
  bind_fresh env result value=Returned local /\ final=memory.
Proof.
  intros cfg context fuel run result operation operands env memory local final Context Run.
  unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  destruct (lookup_bindings env operands) as [values|r| |r|r] eqn:L1;cbn [bind_execution] in Run;try discriminate.
  destruct (eval_floating_in _ Index64 operation values) as [value|r| |r|r] eqn:L2;cbn [bind_execution] in Run;try discriminate.
  destruct (bind_fresh env result value) as [next|r| |r|r] eqn:B;cbn [bind_execution] in Run;try discriminate.
  injection Run as <- <-;exists values,value;repeat split;try assumption;reflexivity.
Qed.
Lemma tc_load_instruction : forall cfg context fuel run result view indices env memory local final,
  check_execution_context Index64 context=Returned tt ->
  eval_instruction_in_context Index64 cfg context fuel run (LoadInstruction result view indices) env memory=Returned (local,final) ->
  exists descriptor values value,lookup_runtime_view env view=Returned descriptor /\ lookup_scalars env indices=Returned values /\
  eval_runtime_memref_load Index64 cfg (execution_access_context context) memory descriptor values=Returned value /\
  bind_fresh env result value=Returned local /\ final=memory.
Proof.
  intros cfg context fuel run result view indices env memory local final Context Run.
  unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  destruct (lookup_runtime_view env view) as [descriptor|r| |r|r] eqn:L0;cbn [bind_execution] in Run;try discriminate.
  destruct (lookup_scalars env indices) as [values|r| |r|r] eqn:L1;cbn [bind_execution] in Run;try discriminate.
  destruct (eval_runtime_memref_load _ _ _ memory descriptor values) as [value|r| |r|r] eqn:L;cbn [bind_execution] in Run;try discriminate.
  destruct (bind_fresh env result value) as [next|r| |r|r] eqn:B;cbn [bind_execution] in Run;try discriminate.
  injection Run as <- <-;exists descriptor,values,value;repeat split;try assumption;reflexivity.
Qed.
Lemma tc_floating_load_word : forall cfg context memory view index value,
  eval_runtime_memref_load Index64 cfg (execution_access_context context) memory
    (FloatingMemrefBinding Binary32 view) [Bits Index index]=Returned value ->
  value=FloatingBinding (FloatBits Binary32 (tc_load_word cfg context memory view index)) /\
  floating_raw_valid Binary32 (tc_load_word cfg context memory view index).
Proof.
  intros cfg context memory view index value Load.
  unfold tc_load_word;rewrite Load.
  rewrite runtime_load_erasure_equation in Load.
  destruct (runtime_view_check (FloatingMemrefBinding Binary32 view)) eqn:Check;[|discriminate].
  cbn [runtime_view_layout] in Load.
  destruct (eval_memref_load Index64 cfg (execution_access_context context) memory view [Bits Index index]) as [loaded|r| |r|r] eqn:M;
    cbn [bind_execution] in Load;try discriminate.
  destruct (successful_memref_load_bits _ _ _ _ _ _ _ M) as [bits [Bits Valid]];subst loaded.
  cbn [runtime_load_value storage_from_container bind_execution typed_storage_bits] in Load;injection Load as <-.
  split;[reflexivity|].
  unfold runtime_view_check,typed_view_check in Check;cbn [typed_view_kind typed_view_layout storage_representation] in Check.
  destruct (view_element view) eqn:Element;cbn in Check;try discriminate.
  unfold floating_raw_valid;cbn;exact Valid.
Qed.

Lemma tc_erase_scalar_inv : forall instruction result operation operands,
  tc_erase instruction=ScalarInstruction result operation operands ->
  exists actual,instruction=ScalarInstruction result actual operands /\
  scalar_instruction actual=scalar_instruction operation /\ scalar_result actual=scalar_result operation.
Proof.
  intros instruction result operation operands E;destruct instruction;cbn in E;try discriminate.
  injection E as Er Eo Ea;subst;eexists;split;[reflexivity|split;reflexivity].
Qed.
Lemma tc_erase_floating_inv : forall instruction result operation operands,
  tc_erase instruction=FloatingInstruction result operation operands -> instruction=FloatingInstruction result operation operands.
Proof. intros instruction result operation operands E;destruct instruction;cbn in E;congruence. Qed.
Lemma tc_erase_load_inv : forall instruction result view indices,
  tc_erase instruction=LoadInstruction result view indices -> instruction=LoadInstruction result view indices.
Proof. intros instruction result view indices E;destruct instruction;cbn in E;congruence. Qed.

Definition tc_keeps (first second:runtime_environment) := forall id binding,first id=Some binding -> second id=Some binding.
Lemma tc_keeps_fresh : forall env id value next,bind_fresh env id value=Returned next -> tc_keeps env next.
Proof. intros env id value next B other binding Known;exact (tc_fresh_keep _ _ _ _ _ _ B Known). Qed.
Lemma tc_keeps_trans : forall a b c,tc_keeps a b -> tc_keeps b c -> tc_keeps a c.
Proof. intros a b c Ab Bc id binding Known;apply Bc,Ab,Known. Qed.

Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable ids:tc_ids.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Record tc_word_constants (env:runtime_environment) : Prop := {
  twc_mag:env (tid_mag ids)=Some (ScalarBinding (Bits (Integer W32) 2147483647));
  twc_inf:env (tid_inf ids)=Some (ScalarBinding (Bits (Integer W32) 2139095040));
  twc_half:env (tid_half ids)=Some (ScalarBinding (Bits (Integer W32) 4096));
  twc_keep:env (tid_keep ids)=Some (ScalarBinding (Bits (Integer W32) 4294959104));
  twc_nan:env (tid_nan ids)=Some (ScalarBinding (Bits (Integer W32) 2143289344))}.
Lemma tc_word_constants_keep : forall first second,tc_word_constants first -> tc_keeps first second -> tc_word_constants second.
Proof. intros first second [M I H K N] Keep;constructor;apply Keep;assumption. Qed.

(** The seven-instruction [tf32-rna/v1] graph on the loaded word [raw]. *)
Theorem tc_rna_steps : forall fuel env memory expected types rest values final loaded b m n a k sl r i0 i1 i2 i3 i4 i5 i6 raw,
  tc_erase i0=FloatingInstruction b (FloatBitcast false Binary32) [loaded] ->
  tc_erase i1=ScalarInstruction m (tc_word_op And) [b;tid_mag ids] ->
  tc_erase i2=ScalarInstruction n tc_ugt [m;tid_inf ids] ->
  tc_erase i3=ScalarInstruction a (tc_word_op Add) [b;tid_half ids] ->
  tc_erase i4=ScalarInstruction k (tc_word_op And) [a;tid_keep ids] ->
  tc_erase i5=ScalarInstruction sl tc_select [n;tid_nan ids;k] ->
  tc_erase i6=FloatingInstruction r (FloatBitcast true Binary32) [sl] ->
  tc_word_constants env -> env loaded=Some (FloatingBinding (FloatBits Binary32 raw)) -> floating_raw_valid Binary32 raw ->
  eval_region_in_context fuel Index64 cfg context expected types
    (RegionDo i0 (RegionDo i1 (RegionDo i2 (RegionDo i3 (RegionDo i4 (RegionDo i5 (RegionDo i6 rest))))))) env memory=
    Returned (values,final) ->
  exists fuel' env',tc_keeps env env' /\ env' r=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word raw))) /\
  eval_region_in_context fuel' Index64 cfg context expected types rest env' memory=Returned (values,final).
Proof.
  intros fuel env memory expected types rest values final loaded b m n a k sl r i0 i1 i2 i3 i4 i5 i6 raw
    E0 E1 E2 E3 E4 E5 E6 Constants Loaded Valid Run.
  pose proof (proj2 (floating_raw_validb_spec Binary32 raw) Valid) as Vb;unfold floating_raw_valid in Valid;cbn in Valid.
  apply tc_erase_floating_inv in E0,E6;subst i0 i6.
  destruct (tc_erase_scalar_inv _ _ _ _ E1) as [o1 [-> [O1 R1]]];destruct (tc_erase_scalar_inv _ _ _ _ E2) as [o2 [-> [O2 R2]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E3) as [o3 [-> [O3 R3]]];destruct (tc_erase_scalar_inv _ _ _ _ E4) as [o4 [-> [O4 R4]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E5) as [o5 [-> [O5 R5]]].
  cbn [tc_word_op tc_ugt tc_select tc_op scalar_instruction scalar_result] in O1,R1,O2,R2,O3,R3,O4,R4,O5,R5.
  (* i0: bitcast to a word *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f0 [e0 [m0 [_ [I Run0]]]]].
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V.
  cbn [lookup_bindings] in L;rewrite Loaded in L;cbn [bind_execution] in L;injection L as <-.
  rewrite (eval_software_to_word Index64 raw ltac:(unfold floating_raw_valid;cbn;lia)) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hb;pose proof (tc_keeps_fresh _ _ _ _ B) as K0;clear B I.
  pose proof (tc_word_constants_keep _ _ Constants K0) as C0.
  (* i1: magnitude *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run0) as [f1 [e1 [m1 [_ [I Run1]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hb,(twc_mag _ C0) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ And) in V;[|exact O1|cbn;tauto].
  rewrite R1,tc_make_word_small in V by (cbn [tc_binary_value];pose proof (Z.land_nonneg raw 2147483647);
    rewrite tf32_land_magnitude;pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia));lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hm;pose proof (tc_keeps_fresh _ _ _ _ B) as K1;clear B I.
  pose proof (tc_word_constants_keep _ _ C0 K1) as C1;pose proof (K1 _ _ Hb) as Hb1.
  set (mag:=Z.land raw 2147483647) in *.
  assert (Mag:0<=mag<4294967296).
  { unfold mag;rewrite tf32_land_magnitude;pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia));lia. }
  (* i2: NaN test *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run1) as [f2 [e2 [m2 [_ [I Run2]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hm,(twc_inf _ C1) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_compare _ _ UGt) in V;[|exact O2].
  rewrite R2 in V;cbn [compare_bits] in V.
  set (flag:=if 2139095040<?mag then 1 else 0) in V.
  assert (Flag:make_bits Index64 (Integer W1) flag=Bits (Integer W1) flag).
  { unfold make_bits;f_equal;apply normalize_bits_small;unfold flag;destruct (2139095040<?mag);cbn;lia. }
  rewrite Flag in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hn;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B I.
  pose proof (tc_word_constants_keep _ _ C1 K2) as C2;pose proof (K2 _ _ Hb1) as Hb2.
  (* i3: add half a unit *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run2) as [f3 [e3 [m3 [_ [I Run3]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hb2,(twc_half _ C2) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O3|cbn;tauto].
  rewrite R3 in V;cbn [tc_binary_value] in V.
  set (added:=(raw+4096) mod 4294967296).
  assert (Added:make_bits Index64 (Integer W32) (raw+4096)=Bits (Integer W32) added) by reflexivity.
  rewrite Added in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Ha;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B I.
  pose proof (tc_word_constants_keep _ _ C2 K3) as C3;pose proof (K3 _ _ Hn) as Hn3.
  assert (AddedRange:0<=added<4294967296) by (unfold added;apply Z.mod_pos_bound;lia).
  (* i4: keep the TF32 bits *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run3) as [f4 [e4 [m4 [_ [I Run4]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Ha,(twc_keep _ C3) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ And) in V;[|exact O4|cbn;tauto].
  rewrite R4 in V;cbn [tc_binary_value] in V.
  set (kept:=Z.land added 4294959104).
  assert (KeptRange:0<=kept<4294967296).
  { unfold kept;change 4294959104 with tf32_keep_mask;rewrite tf32_land_keep by (change (2^32) with 4294967296;lia).
    pose proof (Z.mod_pos_bound added 8192 ltac:(lia));pose proof (Z.mod_le added 8192 ltac:(lia) ltac:(lia));lia. }
  rewrite tc_make_word_small in V by exact KeptRange;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hk;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B I.
  pose proof (tc_word_constants_keep _ _ C3 K4) as C4;pose proof (K4 _ _ Hn3) as Hn4.
  (* i5: select the canonical NaN *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run4) as [f5 [e5 [m5 [_ [I Run5]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hn4,(twc_nan _ C4),Hk in L;cbn [bind_execution] in L;injection L as <-.
  apply tc_eval_select in V;[|exact O5].
  rewrite R5 in V.
  assert (Selected:(if flag=?0 then kept else 2143289344)=tf32_rna_word raw).
  { unfold tf32_rna_word,flag,tf32_nan_wordb.
    change tf32_infinity_bits with 2139095040;change tf32_magnitude_mask with 2147483647;fold mag.
    destruct (2139095040<?mag) eqn:Nan;cbn [Z.eqb];[reflexivity|].
    unfold kept,added;change tf32_half_unit with 4096;change 4294959104 with tf32_keep_mask.
    pose proof (tf32_non_nan_bound raw ltac:(unfold floating_raw_valid;cbn;lia)
      ltac:(unfold tf32_nan_wordb;change tf32_infinity_bits with 2139095040;change tf32_magnitude_mask with 2147483647;
        fold mag;exact Nan)) as Bound.
    unfold tf32_half_unit in Bound;rewrite Z.mod_small by lia;reflexivity. }
  fold kept in V;rewrite Selected,tc_make_word_small in V by (pose proof (tf32_rna_word_valid raw ltac:(unfold floating_raw_valid;cbn;lia)) as W;
    unfold floating_raw_valid in W;cbn in W;lia).
  subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hs;pose proof (tc_keeps_fresh _ _ _ _ B) as K5;clear B I.
  (* i6: back to FP32 *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run5) as [f6 [e6 [m6 [_ [I Run6]]]]].
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V.
  cbn [lookup_bindings] in L;rewrite Hs in L;cbn [bind_execution] in L;injection L as <-.
  rewrite (eval_software_from_word Index64 _ (tf32_rna_word_valid raw ltac:(unfold floating_raw_valid;cbn;lia))) in V.
  injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hr;pose proof (tc_keeps_fresh _ _ _ _ B) as K6;clear B I.
  exists f6,e6;split;[|split;[exact Hr|exact Run6]].
  exact (tc_keeps_trans _ _ _ K0 (tc_keeps_trans _ _ _ K1 (tc_keeps_trans _ _ _ K2 (tc_keeps_trans _ _ _ K3
    (tc_keeps_trans _ _ _ K4 (tc_keeps_trans _ _ _ K5 K6)))))).

Qed.

Lemma tc_index_value : forall z,0<=z<scalar_half Index64 Index -> make_bits Index64 Index z=Bits Index z.
Proof. exact tc_make_index_small. Qed.

(** Peel one instruction and keep every known binding of the environment. *)
Ltac tc_transport B :=
  match type of B with bind_fresh ?env _ _=Returned ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>apply (tc_fresh_keep _ _ _ _ _ _ B) in H end;
    repeat match goal with H:tc_word_constants env |- _=>apply (fun C=>tc_word_constants_keep _ _ C (tc_keeps_fresh _ _ _ _ B)) in H end
  end.
Ltac tc_scalar_head E Run Run' V B :=
  let o:=fresh "o" in let O:=fresh "O" in let Rs:=fresh "Rs" in
  destruct (tc_erase_scalar_inv _ _ _ _ E) as [o [-> [O Rs]]];cbn in O,Rs;
  let f:=fresh "f" in let e:=fresh "e" in let m:=fresh "m" in let I:=fresh "I" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]];clear Run;
  let vs:=fresh "vs" in let v:=fresh "v" in let L:=fresh "L" in
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;
  cbn [lookup_scalars] in L;
  repeat match goal with H:?env ?x=Some (ScalarBinding _) |- _=>
    match type of L with context[?env x] =>rewrite H in L end end;
  cbn [bind_execution] in L;injection L as <-;
  first [apply (tc_eval_binary _ _ (match scalar_instruction o with Binary c=>c | _=>Add end)) in V;
    [|rewrite O;reflexivity|rewrite O;cbn;tauto]|idtac];
  try rewrite O in V;rewrite Rs in V;cbn [tc_binary_value] in V.
Ltac tc_finish_scalar V B H :=
  subst;pose proof (tc_fresh _ _ _ _ B) as H;tc_transport B;clear B.

(** One complete iteration of the fold body. *)
Theorem tc_iteration : forall syntax fuel env memory types returned final t acc kw len base wbase j xview wview,
  map tc_erase (wf_body syntax)=tc_body_template syntax ids -> wf_yields syntax=[tid_next ids] ->
  tc_word_constants env ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_kw ids)=Some (ScalarBinding (Bits Index kw)) -> env (tid_len ids)=Some (ScalarBinding (Bits Index len)) ->
  env (tid_base ids)=Some (ScalarBinding (Bits Index base)) -> env (tid_wbase ids)=Some (ScalarBinding (Bits Index wbase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) -> env (tid_weight ids)=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=t -> 0<kw -> 0<=len -> 0<=base -> 0<=wbase -> 0<=j ->
  base+(t/kw)*len+(j+t mod kw)<scalar_half Index64 Index -> wbase+t<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (fp32_fma_word
    (tf32_rna_word (tc_load_word cfg context memory wview (wbase+t)))
    (tf32_rna_word (tc_load_word cfg context memory xview (base+(t/kw)*len+(j+t mod kw)))) acc))] /\ final=memory.
Proof.
  intros syntax fuel env memory types returned final t acc kw len base wbase j xview wview Body Yields Constants
    Ht Hacc Vacc Hkw Hlen Hbase Hwbase Hj Hx Hw T0 Kw0 L0 B0 W0 J0 AddressBound WeightBound Run.
  unfold wf_fold_region in Run;rewrite Yields in Run.
  unfold tc_body_template in Body.
  destruct (wf_body syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 [|i15
    [|i16 [|i17 [|i18 [|i19 [|i20 [|i21 [|i22 [|i23 [|i24 rest]]]]]]]]]]]]]]]]]]]]]]]]];cbn [map tc_rna_template app] in Body;
    try discriminate.
  injection Body as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23.
  cbn [fold_right] in Run.
  assert (Q:0<=t/kw<=t) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (R:0<=t mod kw<kw) by (apply Z.mod_pos_bound;lia).
  assert (QL:0<=t/kw*len) by nia.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  (* address arithmetic *)
  tc_scalar_head E0 Run Run1 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);tc_finish_scalar V B Hic.
  tc_scalar_head E1 Run1 Run2 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);tc_finish_scalar V B Htap.
  tc_scalar_head E2 Run2 Run3 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);tc_finish_scalar V B Hrow.
  tc_scalar_head E3 Run3 Run4 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);tc_finish_scalar V B Hcol.
  tc_scalar_head E4 Run4 Run5 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);tc_finish_scalar V B Hlocal.
  tc_scalar_head E5 Run5 Run6 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);tc_finish_scalar V B Haddr.
  (* the input load *)
  apply tc_erase_load_inv in E6;subst i6.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run6) as [f7 [e7 [m7 [_ [I Run7]]]]];clear Run6.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hx in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Haddr in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidX];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hxv;tc_transport B;clear B.
  tc_scalar_head E7 Run7 Run8 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);tc_finish_scalar V B Hwidx.
  (* the weight load *)
  apply tc_erase_load_inv in E8;subst i8.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run8) as [f9 [e9 [m9 [_ [I Run9]]]]];clear Run8.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hw in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Hwidx in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidW];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hwv;tc_transport B;clear B.
  (* both roundings *)
  destruct (tc_rna_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E9 E10 E11 E12 E13 E14 E15 Constants Hwv ValidW Run9)
    as [f16 [e16 [K16 [Hwr Run16]]]];clear Run9.
  destruct (tc_rna_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E16 E17 E18 E19 E20 E21 E22
    (tc_word_constants_keep _ _ Constants K16) (K16 _ _ Hxv) ValidX Run16) as [f23 [e23 [K23 [Hxr Run23]]]];clear Run16.
  (* the fused multiply-add *)
  apply tc_erase_floating_inv in E23;subst i23.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run23) as [f24 [e24 [m24 [_ [I Run24]]]]];clear Run23.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
  cbn [lookup_bindings] in L;rewrite (K23 _ _ Hwr),Hxr,(K23 _ _ (K16 _ _ Hacc)) in L;cbn [bind_execution] in L;injection L as <-.
  pose proof (tf32_rna_word_valid _ ValidW) as VW;pose proof (tf32_rna_word_valid _ ValidX) as VX.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ VW VX Vacc) as [result Computed].
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result VW VX Vacc Computed) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hnext;clear B.
  (* the yield *)
  destruct f24 as [|f25];cbn [eval_region_in_context] in Run24;rewrite Context in Run24;cbn [bind_execution exit_eqb] in Run24;
    [discriminate|].
  cbn [lookup_bindings] in Run24;rewrite Hnext in Run24;cbn [bind_execution] in Run24.
  unfold check_runtime_region_result,check_typed_region_result in Run24;cbn [bind_execution] in Run24.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  injection Run24 as <- <-;split;[|reflexivity].
  replace (base+t/kw*len+(j+t mod kw)) with (base+(t/kw*len+(j+t mod kw))) by ring.
  unfold fp32_fma_word;rewrite Computed;reflexivity.
Qed.
End Graph.
