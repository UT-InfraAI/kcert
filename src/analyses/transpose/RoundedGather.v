(** * Exact gathers that write rounded caller words or +0 (issue #1092)

    A recognizer for the serial elementwise gather loops of the pair, stacked, folded and bias stages. It decides
    only what a word written by the loop can be, not which word it reads, so the address arithmetic is free. The
    loop runs [0 <= i < n] (root constants) and its body is a sequence of chunks, each made of
    - any scalar instructions (index arithmetic, comparisons and selects: their values are not used);
    - one load of an input view at any one index;
    - a store at [i] into an output view of the loaded word (a copy), or of its tf32-rna/v1 rounding (the
      seven-instruction graph of the rounded transpose, [tc_rna_template]) stored as is, or selected against +0:
      an FP32 select with a root [+0.0] constant (after any scalar instructions), or an i32 select of the rounded
      bits with a root i32 [0] constant followed by a bitcast.

    [rg_source_words]: after a successful run every output word below [n] is a copy of some input word, or
    tf32-rna/v1 of some input word or [+0] ([rg_word]), all read in the memory before the stage, and every other
    allocation is unchanged. [rg_contract_words] instantiates it with the input contract. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR
  FloatingBits FloatingValue FloatingCompute FloatingOps FloatingBitcast RuntimeTypes RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory LaunchContext Memref CompactParticipants AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.base Require Import NativeArgumentSeparation ContractArguments.
From Kcert.Analyses.integer Require Import I32SubgroupMemory I32SubgroupEpilogue SubgroupSourceExecution SubgroupCallerViews.
From Kcert.Analyses.prefix Require Import PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.software Require Import SoftwareApproxSteps.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourcePrefix Tf32SourceKernel
  Tf32SourceValues.
From Kcert.Analyses.transpose Require Import TransposeSource PhaseGatherIndex PhaseGatherSource PhaseGatherExecution
  PhaseGatherKernel PhaseGatherContract.
Import ListNotations.
Open Scope Z_scope.

(** ** The recognizer *)
Record rg_chunk := { rg_input:nat; rg_output:nat; rg_rounded:bool }.

Fixpoint rg_skip (body:structured_region) : structured_region :=
  match body with RegionDo (ScalarInstruction _ _ _) rest=>rg_skip rest | _=>body end.

Definition rg_store_at iv value body : option (nat*structured_region) :=
  match body with
  | RegionDo (StoreInstruction output stored [index]) rest=>
    if Nat.eqb stored value && Nat.eqb index iv then Some (output,rest) else None
  | _=>None end.

Definition rg_take7 body : option (list structured_instruction*structured_region) :=
  match body with
  | RegionDo i0 (RegionDo i1 (RegionDo i2 (RegionDo i3 (RegionDo i4 (RegionDo i5 (RegionDo i6 tail))))))=>
    Some ([i0;i1;i2;i3;i4;i5;i6],tail)
  | _=>None end.

(** The rounding graph on the loaded word [r], with its constants in the root. *)
Definition rg_rna_ids r seven := pg_rna_ids (LoadInstruction r 0%nat []::seven).
Definition rg_rna_okb root r seven :=
  let ids:=rg_rna_ids r seven in
  tt_rna_constantsb root ids &&
  tc_instructions_equalb (map tc_erase seven)
    (tc_rna_template ids r (tc_result (nth 0 seven (UnsupportedInstruction EmptyString)))
      (tc_result (nth 1 seven (UnsupportedInstruction EmptyString))) (tc_result (nth 2 seven (UnsupportedInstruction EmptyString)))
      (tc_result (nth 3 seven (UnsupportedInstruction EmptyString))) (tc_result (nth 4 seven (UnsupportedInstruction EmptyString)))
      (tc_result (nth 5 seven (UnsupportedInstruction EmptyString))) (tc_result (nth 6 seven (UnsupportedInstruction EmptyString)))).

Definition rg_select_opb (op:scalar_operation) :=
  match scalar_instruction op,scalar_result op with Select,Integer W32=>true | _,_=>false end.

(** An i32 select of the rounded bits [sl] against a root i32 [0], a bitcast, and its store. *)
Definition rg_int_tail root iv sl tail : option (nat*structured_region) :=
  match tail with
  | RegionDo (ScalarInstruction z op ops) (RegionDo (FloatingInstruction f fop ops') rest)=>
    match ops,fop,ops' with
    | [_;x;y],FloatBitcast true Binary32,[z']=>
      if rg_select_opb op && Nat.eqb z' z &&
         ((Nat.eqb x sl && tc_constant_is root y (Integer W32) 0) || (tc_constant_is root x (Integer W32) 0 && Nat.eqb y sl))
      then rg_store_at iv f rest else None
    | _,_,_=>None end
  | _=>None end.
(** Any scalar instructions, an FP32 select of the rounded word [rr] against a root [+0.0], and its store. *)
Definition rg_float_tail root iv rr tail : option (nat*structured_region) :=
  match rg_skip tail with
  | RegionDo (FloatingInstruction z fop ops) rest=>
    match fop,ops with
    | FloatSelect Binary32,[_;x;y]=>
      if (tc_root_float_zero root x && Nat.eqb y rr) || (Nat.eqb x rr && tc_root_float_zero root y)
      then rg_store_at iv z rest else None
    | _,_=>None end
  | _=>None end.
(** The store of a rounded word [rr] (its bits [sl]), as is or selected against +0. *)
Definition rg_round_tail root iv sl rr tail : option (nat*structured_region) :=
  match rg_store_at iv rr tail with
  | Some found=>Some found
  | None=>match rg_int_tail root iv sl tail with
    | Some found=>Some found
    | None=>rg_float_tail root iv rr tail end end.

Definition rg_chunk_of root iv body : option (rg_chunk*structured_region) :=
  match rg_skip body with
  | RegionDo (LoadInstruction r input [_]) rest=>
    match rg_store_at iv r rest with
    | Some (output,rest')=>Some (Build_rg_chunk input output false,rest')
    | None=>match rg_take7 rest with
      | Some (seven,tail)=>if rg_rna_okb root r seven then
          match rg_round_tail root iv (tc_result (nth 5 seven (UnsupportedInstruction EmptyString)))
            (tc_result (nth 6 seven (UnsupportedInstruction EmptyString))) tail with
          | Some (output,rest')=>Some (Build_rg_chunk input output true,rest')
          | None=>None end
        else None
      | None=>None end end
  | _=>None end.

Fixpoint rg_chunks root iv (fuel:nat) body : option (list rg_chunk) :=
  match fuel with
  | O=>None
  | S remaining=>match body with
    | RegionEnd YieldExit []=>Some []
    | _=>match rg_chunk_of root iv body with
      | Some (c,rest)=>option_map (cons c) (rg_chunks root iv remaining rest)
      | None=>None end end end.

(** A loop [0 <= i < n] with root constant bounds and at least one chunk. *)
Definition rg_recipe (kernel:structured_region) : option (Z*list rg_chunk) :=
  match describe_serial_elementwise kernel with
  | Some d=>let root:=elementwise_prefix d in
    match tc_root_constant root (elementwise_upper d) Index with
    | Some n=>if (0<?n) && (n<?scalar_half Index64 Index) && tc_root_constantsb root &&
        tc_constant_is root (elementwise_lower d) Index 0 && tc_constant_is root (elementwise_step d) Index 1 then
        match rg_chunks root (elementwise_induction d) 16 (elementwise_body d) with
        | Some ((_::_) as chunks)=>Some (n,chunks) | _=>None end
      else None
    | None=>None end
  | None=>None end.

(** What a written word can be: a copy of an input word, or tf32-rna/v1 of one, or +0. *)
Definition rg_word cfg context (m:byte_memory) v (rounded:bool) word : Prop :=
  if rounded then word=0 \/ exists j,word=tf32_rna_word (tc_load_word cfg context m v j)
  else exists j,word=tc_load_word cfg context m v j.

(** ** Steps *)
Section Run.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Lemma rg_skip_run : forall body fuel expected types env m values final,
  eval_region_in_context fuel Index64 cfg context expected types body env m=Returned (values,final) ->
  exists f local,tc_keeps env local /\
    eval_region_in_context f Index64 cfg context expected types (rg_skip body) local m=Returned (values,final).
Proof.
  induction body as [kind ids|ins rest IH];intros fuel expected types env m values final Run.
  - exists fuel,env;split;[intros ? ? H;exact H|exact Run].
  - destruct ins;try (exists fuel,env;split;[intros ? ? H;exact H|exact Run]).
    cbn [rg_skip].
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [local [m' [_ [Step Tail]]]]].
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [vs [v [_ [_ [B ->]]]]].
    destruct (IH _ _ _ _ _ _ _ Tail) as [f' [local' [K R]]].
    exists f',local';split;[exact (tc_keeps_trans _ _ _ (tc_keeps_fresh _ _ _ _ B) K)|exact R].
Qed.

Lemma rg_load_args : forall iw cfg' ctx m view x v,
  eval_memref_load iw cfg' ctx m view [x]=Returned v -> exists z,x=Bits Index z.
Proof.
  intros iw cfg' ctx m view x v Load;unfold eval_memref_load in Load.
  destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r];cbn [bind_execution] in Load;try discriminate.
  unfold resolve_memref_access in Load;cbn [decode_indices] in Load.
  destruct x as [[w|] z|t];[discriminate|exists z;reflexivity|discriminate].
Qed.

Lemma rg_load_run : forall fuel run r input addr env m local after w,
  eval_instruction_in_context Index64 cfg context fuel run (LoadInstruction r input [addr]) env m=Returned (local,after) ->
  env input=Some (FloatingMemrefBinding Binary32 w) ->
  exists index,local r=Some (FloatingBinding (FloatBits Binary32 (tc_load_word cfg context m w index))) /\
    floating_raw_valid Binary32 (tc_load_word cfg context m w index) /\ tc_keeps env local /\ after=m.
Proof.
  intros fuel run r input addr env m local after w Step Input.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [desc [vs [val [D [L [Read [Bind ->]]]]]]].
  unfold lookup_runtime_view in D;rewrite Input in D;injection D as <-.
  cbn [lookup_scalars] in L.
  destruct (env addr) as [[s| | |]|];try discriminate;cbn [bind_execution] in L;injection L as <-.
  destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ Read) as [raw [_ [_ Typed]]].
  destruct (rg_load_args _ _ _ _ _ _ _ Typed) as [index ->].
  destruct (tc_floating_load_word _ _ _ _ _ _ Read) as [-> Valid].
  exists index;split;[exact (tc_fresh _ _ _ _ Bind)|split;[exact Valid|split;[exact (tc_keeps_fresh _ _ _ _ Bind)|reflexivity]]].
Qed.
End Run.

(** The rounding graph of [Tf32SourceIteration.tc_rna_steps], also giving the rounded bits [sl] (which the pair
    gather selects against an i32 zero). *)
Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable ids:tc_ids.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Theorem rg_rna_steps : forall fuel env memory expected types rest values final loaded b m n a k sl r i0 i1 i2 i3 i4 i5 i6 raw,
  tc_erase i0=FloatingInstruction b (FloatBitcast false Binary32) [loaded] ->
  tc_erase i1=ScalarInstruction m (tc_word_op And) [b;tid_mag ids] ->
  tc_erase i2=ScalarInstruction n tc_ugt [m;tid_inf ids] ->
  tc_erase i3=ScalarInstruction a (tc_word_op Add) [b;tid_half ids] ->
  tc_erase i4=ScalarInstruction k (tc_word_op And) [a;tid_keep ids] ->
  tc_erase i5=ScalarInstruction sl tc_select [n;tid_nan ids;k] ->
  tc_erase i6=FloatingInstruction r (FloatBitcast true Binary32) [sl] ->
  tc_word_constants ids env -> env loaded=Some (FloatingBinding (FloatBits Binary32 raw)) -> floating_raw_valid Binary32 raw ->
  eval_region_in_context fuel Index64 cfg context expected types
    (RegionDo i0 (RegionDo i1 (RegionDo i2 (RegionDo i3 (RegionDo i4 (RegionDo i5 (RegionDo i6 rest))))))) env memory=
    Returned (values,final) ->
  exists fuel' env',tc_keeps env env' /\ env' r=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word raw))) /\
  env' sl=Some (ScalarBinding (Bits (Integer W32) (tf32_rna_word raw))) /\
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
  pose proof (tc_word_constants_keep _ _ _ Constants K0) as C0.
  (* i1: magnitude *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run0) as [f1 [e1 [m1 [_ [I Run1]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hb,(twc_mag _ _ C0) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ And) in V;[|exact O1|cbn;tauto].
  rewrite R1,tc_make_word_small in V by (cbn [tc_binary_value];pose proof (Z.land_nonneg raw 2147483647);
    rewrite tf32_land_magnitude;pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia));lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hm;pose proof (tc_keeps_fresh _ _ _ _ B) as K1;clear B I.
  pose proof (tc_word_constants_keep _ _ _ C0 K1) as C1;pose proof (K1 _ _ Hb) as Hb1.
  set (mag:=Z.land raw 2147483647) in *.
  assert (Mag:0<=mag<4294967296).
  { unfold mag;rewrite tf32_land_magnitude;pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia));lia. }
  (* i2: NaN test *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run1) as [f2 [e2 [m2 [_ [I Run2]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hm,(twc_inf _ _ C1) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_compare _ _ UGt) in V;[|exact O2].
  rewrite R2 in V;cbn [compare_bits] in V.
  set (flag:=if 2139095040<?mag then 1 else 0) in V.
  assert (Flag:make_bits Index64 (Integer W1) flag=Bits (Integer W1) flag).
  { unfold make_bits;f_equal;apply normalize_bits_small;unfold flag;destruct (2139095040<?mag);cbn;lia. }
  rewrite Flag in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hn;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B I.
  pose proof (tc_word_constants_keep _ _ _ C1 K2) as C2;pose proof (K2 _ _ Hb1) as Hb2.
  (* i3: add half a unit *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run2) as [f3 [e3 [m3 [_ [I Run3]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hb2,(twc_half _ _ C2) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O3|cbn;tauto].
  rewrite R3 in V;cbn [tc_binary_value] in V.
  set (added:=(raw+4096) mod 4294967296).
  assert (Added:make_bits Index64 (Integer W32) (raw+4096)=Bits (Integer W32) added) by reflexivity.
  rewrite Added in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Ha;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B I.
  pose proof (tc_word_constants_keep _ _ _ C2 K3) as C3;pose proof (K3 _ _ Hn) as Hn3.
  assert (AddedRange:0<=added<4294967296) by (unfold added;apply Z.mod_pos_bound;lia).
  (* i4: keep the TF32 bits *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run3) as [f4 [e4 [m4 [_ [I Run4]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Ha,(twc_keep _ _ C3) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ And) in V;[|exact O4|cbn;tauto].
  rewrite R4 in V;cbn [tc_binary_value] in V.
  set (kept:=Z.land added 4294959104).
  assert (KeptRange:0<=kept<4294967296).
  { unfold kept;change 4294959104 with tf32_keep_mask;rewrite tf32_land_keep by (change (2^32) with 4294967296;lia).
    pose proof (Z.mod_pos_bound added 8192 ltac:(lia));pose proof (Z.mod_le added 8192 ltac:(lia) ltac:(lia));lia. }
  rewrite tc_make_word_small in V by exact KeptRange;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hk;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B I.
  pose proof (tc_word_constants_keep _ _ _ C3 K4) as C4;pose proof (K4 _ _ Hn3) as Hn4.
  (* i5: select the canonical NaN *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run4) as [f5 [e5 [m5 [_ [I Run5]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Hn4,(twc_nan _ _ C4),Hk in L;cbn [bind_execution] in L;injection L as <-.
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
  exists f6,e6;split;[|split;[exact Hr|split;[exact (K6 _ _ Hs)|exact Run6]]].
  exact (tc_keeps_trans _ _ _ K0 (tc_keeps_trans _ _ _ K1 (tc_keeps_trans _ _ _ K2 (tc_keeps_trans _ _ _ K3
    (tc_keeps_trans _ _ _ K4 (tc_keeps_trans _ _ _ K5 K6)))))).
Qed.
End Graph.

Section Steps.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Lemma rg_store_at_sound : forall iv value body output rest,rg_store_at iv value body=Some (output,rest) ->
  body=RegionDo (StoreInstruction output value [iv]) rest.
Proof.
  intros iv value body output rest Found;unfold rg_store_at in Found.
  destruct body as [|[] rest'];try discriminate.
  destruct indices as [|index [|]];try discriminate.
  destruct (Nat.eqb_spec value0 value),(Nat.eqb_spec index iv);try discriminate;subst.
  injection Found as <- <-;reflexivity.
Qed.

(** A store of an FP32 word at the loop index. *)
Lemma rg_store_run : forall fuel output value iv rest env m values final v i binding,
  env output=Some (FloatingMemrefBinding Binary32 v) -> view_element v=Store32 -> view_offset v=0 -> view_strides v=[1] ->
  env iv=Some (ScalarBinding (Bits Index i)) -> env value=Some binding ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (RegionDo (StoreInstruction output value [iv]) rest) env m=
    Returned (values,final) ->
  exists f raw a,binding=FloatingBinding (FloatBits Binary32 raw) /\ m (view_allocation v)=Some a /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest env (pg_written cfg m (view_allocation v) a i raw)=
      Returned (values,final).
Proof.
  intros fuel output value iv rest env m values final v i binding Output Width Offset Strides Iv Value Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [local [next [_ [Write R]]]]].
  unfold eval_instruction_in_context in Write;rewrite Context in Write;cbn [bind_execution] in Write.
  unfold lookup_runtime_view,lookup_binding in Write;cbn [lookup_scalars] in Write.
  rewrite Output,Iv,Value in Write;cbn [bind_execution] in Write.
  assert (Stored:exists written,eval_runtime_memref_store Index64 cfg (execution_access_context context) m
      (FloatingMemrefBinding Binary32 v) [Bits Index i] binding=Returned written /\ next=written /\ local=env).
  { destruct binding;cbn [bind_execution] in Write;try discriminate.
    all:match type of Write with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g] =>
      destruct (eval_runtime_memref_store a b c d e f g) eqn:S end;try discriminate.
    all:injection Write;intros;subst;eexists;split;[reflexivity|split;reflexivity]. }
  destruct Stored as [written [S [-> ->]]].
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides S) as [raw [a [B [_ [P Written]]]]].
  exists f,raw,a;split;[exact B|split;[exact P|rewrite Written in R;exact R]].
Qed.

(** An FP32 select returns one of its operands (or poison). *)
Lemma rg_float_select_run : forall fuel run z c x y env m local after a b,
  eval_instruction_in_context Index64 cfg context fuel run (FloatingInstruction z (FloatSelect Binary32) [c;x;y]) env m=
    Returned (local,after) ->
  env x=Some (FloatingBinding (FloatBits Binary32 a)) -> env y=Some (FloatingBinding (FloatBits Binary32 b)) ->
  tc_keeps env local /\ after=m /\ exists vz,local z=Some vz /\
    forall raw,vz=FloatingBinding (FloatBits Binary32 raw) -> raw=a \/ raw=b.
Proof.
  intros fuel run z c x y env m local after a b Step X Y.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V.
  split;[exact (tc_keeps_fresh _ _ _ _ B)|split;[reflexivity|exists v;split;[exact (tc_fresh _ _ _ _ B)|]]].
  cbn [lookup_bindings] in L.
  destruct (env c) as [vc|];[|discriminate].
  rewrite X,Y in L;cbn [bind_execution] in L;injection L as <-.
  unfold eval_floating in V.
  destruct (_ && _);[|discriminate].
  intros raw Same;subst v.
  destruct vc as [[t cond|t]|d|fv|fmt d];
    cbn [eval_floating_payload bind_execution floating_operation_poison floating_operation_result] in V;
    try destruct (cond =? 0);
    destruct (runtime_binding_check _ _ _);try discriminate;
    first [discriminate|injection V as ->;auto].
Qed.

(** An i32 select of two words returns one of them (or poison). *)
Lemma rg_int_select_run : forall fuel run z op c x y env m local after a b,
  rg_select_opb op=true ->
  eval_instruction_in_context Index64 cfg context fuel run (ScalarInstruction z op [c;x;y]) env m=Returned (local,after) ->
  env x=Some (ScalarBinding (Bits (Integer W32) a)) -> env y=Some (ScalarBinding (Bits (Integer W32) b)) ->
  0<=a<4294967296 -> 0<=b<4294967296 ->
  tc_keeps env local /\ after=m /\ exists vz,local z=Some (ScalarBinding vz) /\
    (vz=Bits (Integer W32) a \/ vz=Bits (Integer W32) b \/ vz=Poison (Integer W32)).
Proof.
  intros fuel run z op c x y env m local after a b Op Step X Y A B.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [vs [v [L [V [Bind ->]]]]].
  split;[exact (tc_keeps_fresh _ _ _ _ Bind)|split;[reflexivity|exists v;split;[exact (tc_fresh _ _ _ _ Bind)|]]].
  cbn [lookup_scalars] in L.
  destruct (env c) as [[vc| | |]|];try discriminate;rewrite X,Y in L;cbn [bind_execution] in L;injection L as <-.
  unfold rg_select_opb in Op.
  destruct (scalar_instruction op) eqn:Opcode;try discriminate.
  destruct (scalar_result op) as [[]|] eqn:Result;try discriminate.
  destruct (tc_eval_scalar_payload _ _ _ _ V) as [payload [Payload ->]].
  unfold eval_scalar_payload in Payload;rewrite Opcode in Payload;cbn [payload_of eval_select_payload] in Payload.
  rewrite Result.
  destruct vc as [t p|t];cbn [payload_of eval_select_payload] in Payload;injection Payload as <-.
  - destruct (p=?0);cbn [pack_scalar];rewrite tc_make_word_small by assumption;auto.
  - cbn [pack_scalar];auto.
Qed.

(** A bitcast to FP32 of a word [w] gives [w]; of poison, no FP32 word. *)
Lemma rg_bitcast_run : forall fuel run f z env m local after vz,
  eval_instruction_in_context Index64 cfg context fuel run (FloatingInstruction f (FloatBitcast true Binary32) [z]) env m=
    Returned (local,after) ->
  env z=Some (ScalarBinding vz) ->
  tc_keeps env local /\ after=m /\ exists vf,local f=Some vf /\
    forall raw,vf=FloatingBinding (FloatBits Binary32 raw) -> exists t,vz=Bits t raw.
Proof.
  intros fuel run f z env m local after vz Step Z.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V.
  split;[exact (tc_keeps_fresh _ _ _ _ B)|split;[reflexivity|exists v;split;[exact (tc_fresh _ _ _ _ B)|]]].
  cbn [lookup_bindings] in L;unfold lookup_binding in L;rewrite Z in L;cbn [bind_execution] in L;injection L as <-.
  intros raw Same;subst v.
  unfold eval_floating in V;destruct (_ && _);[|discriminate].
  destruct vz as [t w|t];
    cbn [eval_floating_payload bind_execution floating_bitcast_from_integer floating_operation_poison floating_operation_result] in V;
    destruct (runtime_binding_check _ _ _);try discriminate;
    first [discriminate|injection V as ->;exists t;reflexivity].
Qed.

(** The root's [+0.0] constants are bound to [+0]. *)
Definition rg_zeros root (env:runtime_environment) :=
  forall id,tc_root_float_zero root id=true -> env id=Some (FloatingBinding (FloatBits Binary32 0)).
Lemma rg_zeros_keep : forall root env next,rg_zeros root env -> tc_keeps env next -> rg_zeros root next.
Proof. intros root env next Z K id Found;apply K,Z,Found. Qed.
Lemma rg_int_zero : forall root env id,pg_constants root env -> tc_constant_is root id (Integer W32) 0=true ->
  env id=Some (ScalarBinding (Bits (Integer W32) 0)).
Proof.
  intros root env id C Is;unfold tc_constant_is in Is.
  destruct (tc_root_constant root id (Integer W32)) as [z|] eqn:E;[|discriminate].
  apply Z.eqb_eq in Is;subst z;rewrite (C _ _ _ E);reflexivity.
Qed.

(** The three stores of a rounded word [s] (bits [sl], word [rr]): each writes [s] or [+0]. *)
Lemma rg_store_at_run : forall iv value tail output rest fuel env m values final v i binding,
  rg_store_at iv value tail=Some (output,rest) ->
  env output=Some (FloatingMemrefBinding Binary32 v) -> view_element v=Store32 -> view_offset v=0 -> view_strides v=[1] ->
  env iv=Some (ScalarBinding (Bits Index i)) -> env value=Some binding ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] tail env m=Returned (values,final) ->
  exists f raw a,binding=FloatingBinding (FloatBits Binary32 raw) /\ m (view_allocation v)=Some a /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest env (pg_written cfg m (view_allocation v) a i raw)=
      Returned (values,final).
Proof.
  intros iv value tail output rest fuel env m values final v i binding Found Output W O S Iv Value Run.
  rewrite (rg_store_at_sound _ _ _ _ _ Found) in Run;exact (rg_store_run _ _ _ _ _ _ _ _ _ _ _ _ Output W O S Iv Value Run).
Qed.

Lemma rg_int_tail_run : forall root iv sl tail output rest fuel env m values final v i s,
  rg_int_tail root iv sl tail=Some (output,rest) -> pg_constants root env ->
  env sl=Some (ScalarBinding (Bits (Integer W32) s)) -> 0<=s<4294967296 ->
  env output=Some (FloatingMemrefBinding Binary32 v) -> view_element v=Store32 -> view_offset v=0 -> view_strides v=[1] ->
  env iv=Some (ScalarBinding (Bits Index i)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] tail env m=Returned (values,final) ->
  exists f local raw a,tc_keeps env local /\ (raw=s \/ raw=0) /\ m (view_allocation v)=Some a /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest local (pg_written cfg m (view_allocation v) a i raw)=
      Returned (values,final).
Proof.
  intros root iv sl tail output rest fuel env m values final v i s Tail C Sl Small Output W O S Iv Run.
  unfold rg_int_tail in Tail.
  destruct tail as [|head1 next];[discriminate|].
  destruct head1 as [z op ops| | | | | | | | | | |];try discriminate.
  destruct next as [|head2 rest'];[discriminate|].
  destruct head2 as [| | | | | | | | | | f fop ops'|];try discriminate.
  destruct ops as [|c [|x [|y [|]]]];try discriminate.
  destruct fop;try discriminate;destruct to_floating;try discriminate;destruct format;try discriminate.
  destruct ops' as [|z' [|]];try discriminate.
  destruct (rg_select_opb op && _ && _) eqn:Checks;try discriminate.
  repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as [[Op Z'] Operands].
  apply Nat.eqb_eq in Z';subst z'.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [_ [Step1 Run1]]]]].
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run1) as [f2 [e2 [m2 [_ [Step2 Run2]]]]].
  assert (Words:exists a b,env x=Some (ScalarBinding (Bits (Integer W32) a)) /\ env y=Some (ScalarBinding (Bits (Integer W32) b)) /\
    0<=a<4294967296 /\ 0<=b<4294967296 /\ (a=s \/ a=0) /\ (b=s \/ b=0)).
  { apply Bool.orb_true_iff in Operands as [Operands|Operands];apply Bool.andb_true_iff in Operands as [L R].
    - apply Nat.eqb_eq in L;subst x;exists s,0;repeat split;auto;try lia;exact (rg_int_zero _ _ _ C R).
    - apply Nat.eqb_eq in R;subst y;exists 0,s;repeat split;auto;try lia;exact (rg_int_zero _ _ _ C L). }
  destruct Words as [a [b [X [Y [A [B [As Bs]]]]]]].
  destruct (rg_int_select_run _ _ _ _ _ _ _ _ _ _ _ _ _ Op Step1 X Y A B) as [K1 [-> [vz [Z Vz]]]].
  destruct (rg_bitcast_run _ _ _ _ _ _ _ _ _ Step2 Z) as [K2 [-> [vf [F Vf]]]].
  pose proof (tc_keeps_trans _ _ _ K1 K2) as K.
  destruct (rg_store_at_run _ _ _ _ _ _ _ _ _ _ _ _ _ Tail (K _ _ Output) W O S (K _ _ Iv) F Run2) as [f3 [raw [al [Raw [P R]]]]].
  destruct (Vf _ Raw) as [t Same].
  exists f3,e2,raw,al;split;[exact K|split;[|split;[exact P|exact R]]].
  destruct Vz as [-> | [-> | ->]];[injection Same as E1 E2|injection Same as E1 E2|discriminate];subst raw;tauto.
Qed.

Lemma rg_float_tail_run : forall root iv rr tail output rest fuel env m values final v i s,
  rg_float_tail root iv rr tail=Some (output,rest) -> rg_zeros root env ->
  env rr=Some (FloatingBinding (FloatBits Binary32 s)) ->
  env output=Some (FloatingMemrefBinding Binary32 v) -> view_element v=Store32 -> view_offset v=0 -> view_strides v=[1] ->
  env iv=Some (ScalarBinding (Bits Index i)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] tail env m=Returned (values,final) ->
  exists f local raw a,tc_keeps env local /\ (raw=s \/ raw=0) /\ m (view_allocation v)=Some a /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest local (pg_written cfg m (view_allocation v) a i raw)=
      Returned (values,final).
Proof.
  intros root iv rr tail output rest fuel env m values final v i s Tail Zeros Rr Output W O S Iv Run.
  unfold rg_float_tail in Tail.
  destruct (rg_skip_run _ _ Context _ _ _ _ _ _ _ _ Run) as [f0 [e0 [K0 Run0]]].
  destruct (rg_skip tail) as [|head1 rest'];try discriminate.
  destruct head1 as [| | | | | | | | | | z fop ops|];try discriminate.
  destruct fop;try discriminate;destruct format;try discriminate.
  destruct ops as [|c [|x [|y [|]]]];try discriminate.
  destruct (_ || _) eqn:Operands;try discriminate.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run0) as [f1 [e1 [m1 [_ [Step1 Run1]]]]].
  assert (Words:exists a b,e0 x=Some (FloatingBinding (FloatBits Binary32 a)) /\ e0 y=Some (FloatingBinding (FloatBits Binary32 b)) /\
    (a=s \/ a=0) /\ (b=s \/ b=0)).
  { apply Bool.orb_true_iff in Operands as [Operands|Operands];apply Bool.andb_true_iff in Operands as [L R].
    - apply Nat.eqb_eq in R;subst y;exists 0,s.
      split;[exact (rg_zeros_keep _ _ _ Zeros K0 _ L)|split;[exact (K0 _ _ Rr)|split;[right;reflexivity|left;reflexivity]]].
    - apply Nat.eqb_eq in L;subst x;exists s,0.
      split;[exact (K0 _ _ Rr)|split;[exact (rg_zeros_keep _ _ _ Zeros K0 _ R)|split;[left;reflexivity|right;reflexivity]]]. }
  destruct Words as [a [b [X [Y [As Bs]]]]].
  destruct (rg_float_select_run _ _ _ _ _ _ _ _ _ _ _ _ Step1 X Y) as [K1 [-> [vz [Z Vz]]]].
  pose proof (tc_keeps_trans _ _ _ K0 K1) as K.
  destruct (rg_store_at_run _ _ _ _ _ _ _ _ _ _ _ _ _ Tail (K _ _ Output) W O S (K _ _ Iv) Z Run1) as [f3 [raw [al [Raw [P R]]]]].
  exists f3,e1,raw,al;split;[exact K|split;[|split;[exact P|exact R]]].
  destruct (Vz _ Raw) as [-> | ->];tauto.
Qed.

(** One chunk: it writes, at the loop index of its output, a word [rg_word] of its input. *)
Lemma rg_chunk_run : forall root iv body c rest fuel env m values final i w v,
  rg_chunk_of root iv body=Some (c,rest) -> pg_constants root env -> rg_zeros root env ->
  env iv=Some (ScalarBinding (Bits Index i)) ->
  env (rg_input c)=Some (FloatingMemrefBinding Binary32 w) ->
  env (rg_output c)=Some (FloatingMemrefBinding Binary32 v) -> view_element v=Store32 -> view_offset v=0 -> view_strides v=[1] ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] body env m=Returned (values,final) ->
  exists f local a word,tc_keeps env local /\ m (view_allocation v)=Some a /\ rg_word cfg context m w (rg_rounded c) word /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest local (pg_written cfg m (view_allocation v) a i word)=
      Returned (values,final).
Proof.
  intros root iv body c rest fuel env m values final i w v Chunk Constants Zeros Iv Input Output W O S Run.
  unfold rg_chunk_of in Chunk.
  destruct (rg_skip_run _ _ Context _ _ _ _ _ _ _ _ Run) as [f0 [e0 [K0 Run0]]].
  destruct (rg_skip body) as [|head1 rest0];[discriminate|].
  destruct head1 as [| r input indices| | | | | | | | | |];try discriminate.
  destruct indices as [|addr [|]];try discriminate.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run0) as [f1 [e1 [m1 [_ [Step1 Run1]]]]].
  destruct (rg_store_at iv r rest0) as [[out rest']|] eqn:Store.
  - injection Chunk as <- <-;cbn [rg_input rg_output rg_rounded] in *.
    destruct (rg_load_run _ _ Context _ _ _ _ _ _ _ _ _ _ Step1 (K0 _ _ Input)) as [index [Hr [Valid [K1 ->]]]].
    pose proof (tc_keeps_trans _ _ _ K0 K1) as K.
    destruct (rg_store_at_run _ _ _ _ _ _ _ _ _ _ _ _ _ Store (K _ _ Output) W O S (K _ _ Iv) Hr Run1)
      as [f2 [raw [a [Raw [P R]]]]].
    injection Raw as <-.
    exists f2,e1,a,(tc_load_word cfg context m w index);split;[exact K|split;[exact P|split;[exists index;reflexivity|exact R]]].
  - destruct (rg_take7 rest0) as [[seven tail]|] eqn:T7;[|discriminate].
    destruct (rg_rna_okb root r seven) eqn:Ok;[|discriminate].
    destruct (rg_round_tail _ _ _ _ tail) as [[out rest']|] eqn:Tail;[|discriminate].
    injection Chunk as <- <-;cbn [rg_input rg_output rg_rounded] in *.
    unfold rg_take7 in T7.
    destruct rest0 as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 tail']]]]]]];try discriminate.
    injection T7 as <- <-.
    unfold rg_rna_okb in Ok;apply Bool.andb_true_iff in Ok as [Consts Template].
    apply tc_instructions_equalb_spec in Template.
    cbn [map nth tc_rna_template app] in Template,Tail.
    injection Template as E0 E1 E2 E3 E4 E5 E6.
    destruct (rg_load_run _ _ Context _ _ _ _ _ _ _ _ _ _ Step1 (K0 _ _ Input)) as [index [Hr [Valid [K1 ->]]]].
    pose proof (tc_keeps_trans _ _ _ K0 K1) as K.
    set (ids:=rg_rna_ids r [i0;i1;i2;i3;i4;i5;i6]) in *.
    pose proof (pg_rna_constants _ _ _ (pg_constants_keep _ _ _ Constants K) Consts) as Words.
    destruct (rg_rna_steps cfg context ids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      E0 E1 E2 E3 E4 E5 E6 Words Hr Valid Run1) as [f3 [e3 [K3 [Hrr [Hsl Run3]]]]].
    pose proof (tc_keeps_trans _ _ _ K K3) as K'.
    set (s:=tf32_rna_word (tc_load_word cfg context m w index)) in *.
    assert (Small:0<=s<4294967296).
    { pose proof (tf32_rna_word_valid _ Valid) as V';unfold floating_raw_valid in V';cbn in V';exact V'. }
    assert (Written:exists f local raw a,tc_keeps e3 local /\ (raw=s \/ raw=0) /\ m (view_allocation v)=Some a /\
      eval_region_in_context f Index64 cfg context YieldExit [] rest' local (pg_written cfg m (view_allocation v) a i raw)=
        Returned (values,final)).
    { unfold rg_round_tail in Tail.
      destruct (rg_store_at iv _ tail') as [found|] eqn:Direct.
      - injection Tail as ->.
        destruct (rg_store_at_run _ _ _ _ _ _ _ _ _ _ _ _ _ Direct (K' _ _ Output) W O S (K' _ _ Iv) Hrr Run3)
          as [f4 [raw [a [Raw [P R]]]]].
        injection Raw as <-.
        exists f4,e3,s,a;split;[intros ? ? H;exact H|split;[left;reflexivity|split;[exact P|exact R]]].
      - destruct (rg_int_tail root iv _ tail') as [found|] eqn:Int.
        + injection Tail as ->.
          exact (rg_int_tail_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ Int (pg_constants_keep _ _ _ Constants K') Hsl Small
            (K' _ _ Output) W O S (K' _ _ Iv) Run3).
        + exact (rg_float_tail_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail (rg_zeros_keep _ _ _ Zeros K') Hrr
            (K' _ _ Output) W O S (K' _ _ Iv) Run3). }
    destruct Written as [f4 [local [raw [a [K4 [Raw [P R]]]]]]].
    exists f4,local,a,raw;split;[exact (tc_keeps_trans _ _ _ K' K4)|split;[exact P|split;[|exact R]]].
    destruct Raw as [-> | ->];[right;exists index;reflexivity|left;reflexivity].
Qed.
End Steps.

(** A load at a negative index fails: [tc_load_word] reads [+0] there. *)
Lemma rg_load_negative : forall cfg context m v j,j<0 -> tc_load_word cfg context m v j=0.
Proof.
  intros cfg context m v j Negative;unfold tc_load_word;rewrite runtime_load_erasure_equation.
  destruct (runtime_view_check _);[|reflexivity].
  cbn [runtime_view_layout];unfold eval_memref_load.
  destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r];cbn [bind_execution];try reflexivity.
  unfold resolve_memref_access;cbn [decode_indices].
  destruct (value_wfb _ _);cbn [bind_execution];[|reflexivity].
  all:destruct (view_extents v) as [|e [|]];cbn [indices_check];try reflexivity.
  all:rewrite (proj2 (Z.leb_gt 0 j) Negative);reflexivity.
Qed.

Lemma rg_word_frame : forall cfg context (first second:byte_memory) v rounded word,
  first (view_allocation v)=second (view_allocation v) ->
  rg_word cfg context first v rounded word -> rg_word cfg context second v rounded word.
Proof.
  intros cfg context first second v rounded word Same Word;unfold rg_word in *.
  destruct rounded;[destruct Word as [Z|[j ->]];[left;exact Z|right;exists j]|destruct Word as [j ->];exists j];
    rewrite (tc_load_word_frame _ _ _ _ _ _ Same);reflexivity.
Qed.

(** ** The loop *)
Section Kernel.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable views:nat->memref_descriptor.
Variable snapshot:byte_memory.

Definition rg_output_allocation (c:rg_chunk) := view_allocation (views (rg_output c)).
Definition rg_input_allocation (c:rg_chunk) := view_allocation (views (rg_input c)).
Definition rg_bound (env:runtime_environment) (chunks:list rg_chunk) := forall c,In c chunks ->
  env (rg_input c)=Some (FloatingMemrefBinding Binary32 (views (rg_input c))) /\
  env (rg_output c)=Some (FloatingMemrefBinding Binary32 (views (rg_output c))) /\
  view_element (views (rg_output c))=Store32 /\ view_offset (views (rg_output c))=0 /\ view_strides (views (rg_output c))=[1].
Lemma rg_bound_keep : forall env next chunks,rg_bound env chunks -> tc_keeps env next -> rg_bound next chunks.
Proof. intros env next chunks B K c Member;destruct (B c Member) as [I [O L]];split;[apply K,I|split;[apply K,O|exact L]]. Qed.

Inductive rg_writes (i:Z) : list rg_chunk -> byte_memory -> byte_memory -> Prop :=
| RgWritesEnd : forall m,rg_writes i [] m m
| RgWritesOne : forall c tail m a word final,
    m (rg_output_allocation c)=Some a ->
    rg_word cfg context snapshot (views (rg_input c)) (rg_rounded c) word ->
    rg_writes i tail (pg_written cfg m (rg_output_allocation c) a i word) final ->
    rg_writes i (c::tail) m final.

(** The inputs are read in the caller's snapshot: no chunk writes an input allocation. *)
Definition rg_apart (chunks:list rg_chunk) := forall c c',In c chunks -> In c' chunks -> rg_input_allocation c<>rg_output_allocation c'.

Lemma rg_group_run : forall fuel' chunks root iv body i env m fuel values final,
  check_execution_context Index64 context=Returned tt ->
  rg_chunks root iv fuel' body=Some chunks ->
  pg_constants root env -> rg_zeros root env -> env iv=Some (ScalarBinding (Bits Index i)) ->
  rg_bound env chunks -> rg_apart chunks ->
  (forall c,In c chunks -> m (rg_input_allocation c)=snapshot (rg_input_allocation c)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] body env m=Returned (values,final) ->
  values=[] /\ rg_writes i chunks m final.
Proof.
  induction fuel' as [|fuel' IH];intros chunks root iv body i env m fuel values final C Chunks Constants Zeros Iv Bound Apart Snap Run;
    [discriminate|].
  cbn [rg_chunks] in Chunks.
  assert (Shape:(body=RegionEnd YieldExit [] /\ chunks=[]) \/
    exists c rest tail,rg_chunk_of root iv body=Some (c,rest) /\ rg_chunks root iv fuel' rest=Some tail /\ chunks=c::tail).
  { destruct body as [[] [|]|ins following];
      try (injection Chunks as <-;left;split;reflexivity);
      destruct (rg_chunk_of root iv _) as [[c rest]|] eqn:Chunk;try discriminate;
      destruct (rg_chunks root iv fuel' rest) as [tail|] eqn:Tail;try discriminate;
      injection Chunks as <-;right;exists c,rest,tail;auto. }
  destruct Shape as [[-> ->]|[c [rest [tail [Chunk [Tail ->]]]]]].
  - destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Run) as [-> ->];split;constructor.
  - destruct (Bound c (or_introl eq_refl)) as [Input [Output [W [O S]]]].
    destruct (rg_chunk_run cfg context C _ _ _ _ _ _ _ _ _ _ _ _ _ Chunk Constants Zeros Iv Input Output W O S Run)
      as [f [local [a [word [K [Present [Word R]]]]]]].
    assert (Word':rg_word cfg context snapshot (views (rg_input c)) (rg_rounded c) word)
      by exact (rg_word_frame _ _ _ _ _ _ _ (Snap c (or_introl eq_refl)) Word).
    destruct (IH tail root iv rest i local _ f values final C Tail (pg_constants_keep _ _ _ Constants K)
      (rg_zeros_keep _ _ _ Zeros K) (K _ _ Iv)
      ltac:(intros c' Member;exact (rg_bound_keep _ _ _ Bound K c' (or_intror Member)))
      ltac:(intros c1 c2 M1 M2;exact (Apart c1 c2 (or_intror M1) (or_intror M2)))
      ltac:(intros c' Member;unfold pg_written,subgroup_output_memory;rewrite replace_allocation_other;
        [exact (Snap c' (or_intror Member))|exact (Apart c' c (or_intror Member) (or_introl eq_refl))])
      R) as [-> Writes].
    split;[reflexivity|econstructor;[exact Present|exact Word'|exact Writes]].
Qed.

Lemma rg_writes_frame : forall i chunks m final,rg_writes i chunks m final ->
  forall alloc,~In alloc (map rg_output_allocation chunks) -> final alloc=m alloc.
Proof.
  intros * W;induction W;intros alloc Outside;[reflexivity|].
  cbn [map In] in Outside. rewrite IHW by tauto.
  unfold pg_written,subgroup_output_memory;apply replace_allocation_other;intro Eql;apply Outside;left;symmetry;exact Eql.
Qed.

Lemma rg_writes_previous : forall i chunks m final,rg_writes i chunks m final ->
  forall alloc j word,j<i -> pg_at_word cfg m alloc j word -> pg_at_word cfg final alloc j word.
Proof.
  intros * W;induction W;intros alloc j w Earlier Known;[exact Known|].
  apply IHW;[assumption|]. destruct Known as [b [Present Bytes]].
  unfold pg_written,subgroup_output_memory,pg_at_word.
  destruct (Nat.eq_dec alloc (rg_output_allocation c)) as [->|Different].
  - rewrite H in Present;injection Present as <-. eexists;split;[apply replace_allocation_same|].
    cbn [with_cells allocation_cells]. rewrite read_bytes_write_disjoint;[assumption|left;change (4*j+4<=4*i);lia].
  - exists b;rewrite replace_allocation_other by assumption;auto.
Qed.

Lemma rg_writes_current : forall i chunks m final,rg_writes i chunks m final ->
  NoDup (map rg_output_allocation chunks) ->
  forall c,In c chunks -> exists word,pg_at_word cfg final (rg_output_allocation c) i word /\
    rg_word cfg context snapshot (views (rg_input c)) (rg_rounded c) word.
Proof.
  intros * W;induction W;intros Unique c' Member;[contradiction|].
  inversion Unique as [|? ? Apart Tail];subst. destruct Member as [Same|Later].
  - subst c'. exists word;split;[|exact H0].
    unfold pg_at_word. rewrite (rg_writes_frame _ _ _ _ W (rg_output_allocation c) Apart).
    unfold pg_written,subgroup_output_memory;rewrite replace_allocation_same. eexists;split;[reflexivity|].
    cbn [allocation_cells with_cells]. change 4%nat with (storage_bytes Store32).
    rewrite <- (encode_integer_length (config_byte_order cfg) Store32 word).
    apply read_bytes_write_same,encode_integer_valid.
  - apply IHW;assumption.
Qed.

Definition rg_state chunks i (m:byte_memory) :=
  (forall alloc,~In alloc (map rg_output_allocation chunks) -> m alloc=snapshot alloc) /\
  (forall c,In c chunks -> forall j,0<=j<i -> exists word,pg_at_word cfg m (rg_output_allocation c) j word /\
    rg_word cfg context snapshot (views (rg_input c)) (rg_rounded c) word).

Lemma rg_state_step : forall chunks i m final,NoDup (map rg_output_allocation chunks) ->
  rg_writes i chunks m final -> rg_state chunks i m -> rg_state chunks (i+1) final.
Proof.
  intros * Unique W [Frame Words];split.
  - intros alloc Outside;rewrite (rg_writes_frame _ _ _ _ W _ Outside);auto.
  - intros c Member j Range;destruct (Z.eq_dec j i) as [->|Earlier].
    + eapply rg_writes_current;eassumption.
    + destruct (Words c Member j ltac:(lia)) as [word [At Word]].
      exists word;split;[eapply rg_writes_previous;[exact W|lia|exact At]|exact Word].
Qed.
End Kernel.

(** ** The source run
    The descriptor hypotheses are the stage's caller ABI (dense, separated outputs; inputs outside them); the
    recognizer gives the rest. Outputs may be uninitialized before the stage. *)
Theorem rg_source_words : forall cfg context views kernel n chunks env snapshot fuel returned final,
  rg_recipe kernel=Some (n,chunks) ->
  check_execution_context Index64 context=Returned tt ->
  rg_bound views env chunks -> rg_apart views chunks -> NoDup (map (rg_output_allocation views) chunks) ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env snapshot=Returned (returned,final) ->
  returned=[] /\
  (forall c,In c chunks -> forall i,0<=i<n -> exists word,pg_at_word cfg final (rg_output_allocation views c) i word /\
    rg_word cfg context snapshot (views (rg_input c)) (rg_rounded c) word) /\
  (forall alloc,~In alloc (map (rg_output_allocation views) chunks) -> final alloc=snapshot alloc).
Proof.
  intros cfg context views kernel n chunks env snapshot fuel returned final Recipe C Bound Apart Unique Run.
  unfold rg_recipe in Recipe;destruct (describe_serial_elementwise kernel) as [d|] eqn:Desc;[|discriminate].
  destruct (tc_root_constant (elementwise_prefix d) (elementwise_upper d) Index) as [upper|] eqn:Upper;[|discriminate].
  destruct ((0<?upper) && _ && _ && _ && _) eqn:Checks;[|discriminate].
  destruct (rg_chunks _ _ _ _) as [[|c0 rest]|] eqn:Chunks;try discriminate.
  injection Recipe as -> Same;rewrite Same in Chunks;clear Same c0 rest.
  repeat rewrite andb_true_iff in Checks. destruct Checks as [[[[N Small] Roots] Zero] One].
  apply Z.ltb_lt in N,Small.
  rewrite (describe_serial_elementwise_sound _ _ Desc) in Run.
  unfold described_elementwise_region,iteration_prefix_region in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ C (tc_root_constants_pure _ Roots) Run)
    as [remaining [root [Prefix Loop]]].
  assert (Constants:pg_constants (elementwise_prefix d) root).
  { intros id ty z E. destruct (tc_root_constant_member _ _ _ _ Roots E) as [ins [Member Bind]].
    exact (tc_root_prefix _ _ _ _ C Roots Prefix _ _ _ Member Bind). }
  assert (Zeros:rg_zeros (elementwise_prefix d) root).
  { intros id Found;exact (tc_root_prefix _ _ _ _ C Roots Prefix _ _ _ (tc_root_float_zero_member _ _ Found) eq_refl). }
  assert (Index:forall id z,tc_constant_is (elementwise_prefix d) id Index z=true ->
    0<=z<scalar_half Index64 Index -> root id=Some (ScalarBinding (Bits Index z))).
  { intros id z Is Range;unfold tc_constant_is in Is.
    destruct (tc_root_constant (elementwise_prefix d) id Scalar.Index) eqn:E;[|discriminate].
    apply Z.eqb_eq in Is;subst. rewrite (Constants _ _ _ E),tc_make_index_small by assumption;reflexivity. }
  assert (UpperValue:root (elementwise_upper d)=Some (ScalarBinding (Bits Scalar.Index n))).
  { apply Index;[unfold tc_constant_is;rewrite Upper;apply Z.eqb_refl|lia]. }
  assert (Controls:subgroup_source_bounds Index64 root (elementwise_lower d) (elementwise_upper d)
    (elementwise_step d)=Returned(0,n)).
  { apply subgroup_source_bounds_known;try exact UpperValue;try (apply Index;[assumption|]);
      change (scalar_half Index64 Scalar.Index) with 9223372036854775808 in *;lia. }
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Loop) as [f [local [m [_ [For End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [-> Same];subst m.
  destruct (subgroup_source_unit_for_run Index64 cfg context f root snapshot (elementwise_lower d) (elementwise_upper d)
    (elementwise_step d) (elementwise_induction d) [] [] [] [] [] (elementwise_body d) 0 n local final Controls eq_refl For)
    as [out [Runtime Bind]].
  destruct (collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime) as [_ [entries Collected]].
  destruct (collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected) as [_ [Trace _]].
  set (P:=rg_state cfg context views snapshot chunks).
  assert (Init:P 0 snapshot).
  { split;[reflexivity|intros c Member j Range;lia]. }
  assert (Done:P n final).
  { eapply (pg_loop_induction P _ _ _ _ _ _ _ Trace);[lia|exact Init|].
    intros i before after Range Inv Body.
    change (empty_source_region_body f Index64 cfg context root (elementwise_induction d) (elementwise_body d)
      i [] before=Returned([],after)) in Body.
    unfold empty_source_region_body in Body;cbn [bind_runtime_values] in Body.
    destruct (bind_fresh root (elementwise_induction d) (ScalarBinding (make_bits Index64 Scalar.Index i)))
      as [entered| | | |] eqn:B;cbn [bind_execution bind_runtime_values] in Body;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ B) as KeepRoot.
    pose proof (tc_keeps_trans _ _ _ (tc_pure_keeps _ _ _ _ Prefix) KeepRoot) as Kept.
    pose proof (tc_fresh _ _ _ _ B) as Iv;rewrite tc_make_index_small in Iv by lia.
    destruct (rg_group_run cfg context views snapshot 16 chunks _ _ _ i entered before f [] after
      C Chunks (pg_constants_keep _ _ _ Constants KeepRoot) (rg_zeros_keep _ _ _ Zeros KeepRoot) Iv
      (rg_bound_keep _ _ _ _ Bound Kept) Apart
      ltac:(intros c Member;apply (proj1 Inv);intros Out;apply in_map_iff in Out as [c' [Eq Member']];
        exact (Apart c c' Member Member' (eq_sym Eq)))
      Body) as [_ Writes].
    exact (rg_state_step cfg context views snapshot chunks i before after Unique Writes Inv). }
  destruct Done as [Frame Words];auto.
Qed.

(** ** The input contract
    Every input and output is a separated FP32 caller view, each output of extent [n]; the inputs (without
    repetition) and outputs are distinct identities. *)
Definition rg_input_check parameters schema id :=
  match find_iteration_view parameters id with
  | Some (position,_,_)=>subgroup_caller_fp32_viewb parameters id && native_argument_noaliasb (map snd parameters) schema position
  | None=>false end.
Definition rg_inputs chunks := nodup Nat.eq_dec (map rg_input chunks).
Definition rg_stage_check parameters schema kernel : option (Z*list rg_chunk) :=
  match rg_recipe kernel with
  | Some (n,chunks)=>
    if mapping_ids_distinctb (rg_inputs chunks++map rg_output chunks) &&
       forallb (rg_input_check parameters schema) (rg_inputs chunks) &&
       forallb (fun c=>pg_view_check parameters schema (rg_output c,n)) chunks
    then Some (n,chunks) else None
  | None=>None end.

Lemma rg_stage_check_recipe : forall parameters schema kernel n chunks,
  rg_stage_check parameters schema kernel=Some (n,chunks) -> rg_recipe kernel=Some (n,chunks).
Proof.
  intros parameters schema kernel n chunks Check;unfold rg_stage_check in Check.
  destruct (rg_recipe kernel) as [[n' chunks']|];[|discriminate].
  destruct (_ && _ && _);[exact Check|discriminate].
Qed.

Lemma rg_app_apart : forall (l1 l2:list nat) a,NoDup (l1++l2) -> In a l1 -> In a l2 -> False.
Proof.
  induction l1 as [|x l1 IH];intros l2 a Unique In1 In2;[contradiction|].
  inversion Unique as [|? ? Fresh Rest];subst.
  destruct In1 as [<-|In1];[apply Fresh,in_or_app;right;exact In2|exact (IH _ _ Rest In1 In2)].
Qed.

Theorem rg_contract_words : forall cfg context parameters schema kernel n chunks values entries env fuel returned final,
  let m:=listed_memory entries in
  rg_stage_check parameters schema kernel=Some (n,chunks) ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env ->
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env m=Returned (returned,final) ->
  exists views,rg_bound views env chunks /\ (forall c,In c chunks -> view_extents (views (rg_output c))=[n]) /\
    returned=[] /\
    (forall c,In c chunks -> forall i,0<=i<n -> exists word,pg_at_word cfg final (rg_output_allocation views c) i word /\
      rg_word cfg context m (views (rg_input c)) (rg_rounded c) word) /\
    (forall alloc,~In alloc (map (rg_output_allocation views) chunks) -> final alloc=m alloc).
Proof.
  intros cfg context parameters schema kernel n chunks values entries env fuel returned final m Checked Contract Parameters C Run.
  pose proof (rg_stage_check_recipe _ _ _ _ _ Checked) as Recipe.
  unfold rg_stage_check in Checked;rewrite Recipe in Checked.
  destruct (_ && _ && _) eqn:Checks;[|discriminate].
  repeat rewrite andb_true_iff in Checks;destruct Checks as [[Distinct Inputs] Outputs].
  apply mapping_ids_distinctb_spec in Distinct as Unique.
  set (ids:=rg_inputs chunks++map rg_output chunks) in *.
  (* every identity is a separated FP32 caller view *)
  assert (Fact:forall id pos width extent,find_iteration_view parameters id=Some (pos,width,extent) ->
    subgroup_caller_fp32_viewb parameters id=true -> native_argument_noaliasb (map snd parameters) schema pos=true ->
    exists v ty,env id=Some (FloatingMemrefBinding Binary32 v) /\ view_element v=Store32 /\ view_offset v=0 /\
      view_strides v=[1] /\ nth_error parameters pos=Some (id,ty) /\ argument_view values pos=Some v /\
      native_noalias_argument values pos).
  { intros id pos width extent E Fp Mark.
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Parameters Fp) as [v [V [W [O S]]]].
    destruct (find_iteration_view_sound _ _ _ _ _ E) as [ty [At _]].
    destruct (Parameters _ _ _ At) as [val [Val Bound]].
    rewrite V in Bound;injection Bound as <-.
    exists v,ty;repeat split;try assumption.
    - unfold argument_view;rewrite Val;reflexivity.
    - exact (proj1 (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Mark)).
    - exact (proj2 (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Mark)). }
  assert (View:forall id,In id ids -> exists v pos ty,
    env id=Some (FloatingMemrefBinding Binary32 v) /\ view_element v=Store32 /\ view_offset v=0 /\ view_strides v=[1] /\
    nth_error parameters pos=Some (id,ty) /\ argument_view values pos=Some v /\ native_noalias_argument values pos).
  { intros id Member;apply in_app_or in Member as [Input|Output].
    - apply forallb_forall with (x:=id) in Inputs;[|exact Input].
      unfold rg_input_check in Inputs.
      destruct (find_iteration_view parameters id) as [[[pos width] extent]|] eqn:E;[|discriminate].
      apply andb_true_iff in Inputs as [Fp Mark].
      destruct (Fact _ _ _ _ E Fp Mark) as [v [ty Facts]];exists v,pos,ty;exact Facts.
    - apply in_map_iff in Output as [c [<- Member]].
      apply forallb_forall with (x:=c) in Outputs;[|exact Member].
      unfold pg_view_check in Outputs.
      destruct (find_iteration_view parameters (rg_output c)) as [[[pos width] extent]|] eqn:E;[|discriminate].
      repeat rewrite andb_true_iff in Outputs;destruct Outputs as [[_ Fp] Mark].
      destruct (Fact _ _ _ _ E Fp Mark) as [v [ty Facts]];exists v,pos,ty;exact Facts. }
  assert (Default:exists w0:memref_descriptor,True).
  { destruct chunks as [|c0 rest].
    - unfold rg_recipe in Recipe.
      destruct (describe_serial_elementwise kernel);[|discriminate].
      destruct (tc_root_constant _ _ _);[|discriminate].
      destruct (_ && _ && _ && _ && _);[|discriminate].
      destruct (rg_chunks _ _ _ _) as [[|]|];discriminate.
    - assert (Member0:In (rg_output c0) ids) by (apply in_or_app;right;left;reflexivity).
      destruct (View _ Member0) as [w0 _];exists w0;exact I. }
  destruct Default as [w0 _].
  set (views:=fun id=>match env id with Some (FloatingMemrefBinding Binary32 v)=>v | _=>w0 end).
  assert (ViewsAt:forall id,In id ids -> env id=Some (FloatingMemrefBinding Binary32 (views id))).
  { intros id Member;destruct (View _ Member) as [v [? [? [V _]]]];unfold views;rewrite V;reflexivity. }
  assert (DistinctViews:NoDup (map (fun id=>view_allocation (views id)) ids)).
  { apply nodup_map_on;[exact Unique|]. intros a b A B Same.
    destruct (View _ A) as [va [pa [ta [Va [_ [_ [_ [At [Av Na]]]]]]]]].
    destruct (View _ B) as [vb [pb [tb [Vb [_ [_ [_ [Bt [Bv Nb]]]]]]]]].
    destruct (Nat.eq_dec pa pb) as [->|Different];[congruence|].
    unfold views in Same;rewrite Va,Vb in Same;exfalso;exact (proj2 Na _ _ _ Different Av Bv Same). }
  unfold ids in DistinctViews;rewrite map_app,map_map in DistinctViews.
  assert (InputIds:forall c,In c chunks -> In (rg_input c) ids)
    by (intros c Member;apply in_or_app;left;apply nodup_In,in_map,Member).
  assert (OutputIds:forall c,In c chunks -> In (rg_output c) ids)
    by (intros c Member;apply in_or_app;right;apply in_map,Member).
  assert (Bound:rg_bound views env chunks).
  { intros c Member;split;[exact (ViewsAt _ (InputIds _ Member))|split;[exact (ViewsAt _ (OutputIds _ Member))|]].
    destruct (View _ (OutputIds _ Member)) as [v [? [? [V [W [O [S _]]]]]]].
    rewrite (ViewsAt _ (OutputIds _ Member)) in V;injection V as ->;auto. }
  assert (Apart:rg_apart views chunks).
  { intros c c' Member Member' Same;unfold rg_input_allocation,rg_output_allocation in Same.
    apply (rg_app_apart _ _ (view_allocation (views (rg_input c))) DistinctViews).
    - apply in_map_iff;exists (rg_input c);split;[reflexivity|apply nodup_In,in_map,Member].
    - rewrite Same;apply in_map_iff;exists c';split;[reflexivity|exact Member']. }
  assert (UniqueOut:NoDup (map (rg_output_allocation views) chunks)).
  { apply NoDup_app_remove_r with (l':=[]);rewrite app_nil_r.
    apply NoDup_app_remove_l in DistinctViews;exact DistinctViews. }
  destruct (rg_source_words cfg context views kernel n chunks env m fuel returned final Recipe C Bound Apart UniqueOut Run)
    as [Ret [Words Frame]].
  exists views;split;[exact Bound|split;[|split;[exact Ret|split;[exact Words|exact Frame]]]].
  intros c Member;eapply pg_view_extent;[|exact Contract|exact Parameters|exact (ViewsAt _ (OutputIds _ Member))].
  apply forallb_forall with (x:=c) in Outputs;[exact Outputs|exact Member].
Qed.

