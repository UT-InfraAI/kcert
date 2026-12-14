(** * The serial run of the two-nest source of the TF32 GEMM epilogue with GroupNorm moment partials (#1343).

    The source checked by [tmp_source_recipe] (Tf32MmaGemmPartialsRecipe.v) is the GEMM epilogue root followed by
    nest 2. This file states what a successful serial run of it does:

    - [tmp_two_nest_run]: the run is the GEMM-epilogue run of the root without nest 2 ([tmp_split]'s gemm region),
      ending in some memory [mid], followed by a run of nest 2 from [mid] in the environment of the root prefix
      (the GEMM loop binds no results);
    - [tmp_nest_run]: from any memory, nest 2 stores, at every word [j < 2*rows*G] of P, the partials word
      [tgp_partials_word W N cw j] over the C words [cw] of that memory, and leaves every other allocation unchanged.
      C is only read, and P is a different allocation, so the words nest 2 reads are those of the memory it starts in.

    The nest's own instructions are matched by the erased template ([rs_erase_run]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext OrderedTileGemm.
From Kcert.Spec.machine Require Import Tf32MmaGemmPartials.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourceFold
 Tf32SourceValues Tf32SourceKernel.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
From Kcert.Analyses.grid Require Import GridCountedLoop RnnStep RnnSourceRun.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPartialsRecipe.
Import ListNotations.
Open Scope Z_scope.

(** ** The root split *)

(** A pure prefix runs the same way whatever region follows it. *)
Lemma tmp_pure_prefix_run : forall prefix fuel iw cfg context expected types following first memory result,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction prefix=true ->
  eval_region_in_context fuel iw cfg context expected types (fold_right RegionDo following prefix) first memory=Returned result ->
  exists remaining local,eval_pure_prefix iw context prefix first=Returned local /\
    forall other,eval_region_in_context fuel iw cfg context expected types (fold_right RegionDo other prefix) first memory=
      eval_region_in_context remaining iw cfg context expected types other local memory.
Proof.
  induction prefix as [|instruction rest IH];intros fuel iw cfg context expected types following first memory result Hcontext Hpure E.
  - exists fuel,first;split;[reflexivity|intros other;reflexivity].
  - cbn [forallb] in Hpure;apply Bool.andb_true_iff in Hpure as [Hhead Htail].
    destruct fuel as [|fuel];cbn [fold_right eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
    rewrite (pure_instruction_memory_independent iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory Hhead) in E.
    destruct (eval_pure_instruction iw context instruction first) as [middle|r| |r|r] eqn:Emiddle;
      cbn [bind_execution] in E;try discriminate.
    destruct (IH fuel iw cfg context expected types following middle memory result Hcontext Htail E)
      as [remaining [local [Elocal Same]]].
    exists remaining,local;split;[cbn [eval_pure_prefix];rewrite Emiddle;cbn [bind_execution];exact Elocal|].
    intros other;cbn [fold_right eval_region_in_context];rewrite Hcontext;cbn [bind_execution].
    rewrite (pure_instruction_memory_independent iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction first memory Hhead).
    rewrite Emiddle;cbn [bind_execution];apply Same.
Qed.

(** A loop without results leaves the environment it ran in. *)
Lemma tmp_for_no_results : forall iw cfg context fuel run lo hi st induction body env memory local final,
  eval_instruction_in_context iw cfg context fuel run (ForInstruction lo hi st induction [] [] [] [] body) env memory=
    Returned (local,final) -> local=env.
Proof.
  intros iw cfg context fuel run lo hi st induction body env memory local final I.
  unfold eval_instruction_in_context in I.
  destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in I;try discriminate.
  destruct (lookup_scalar env lo) as [lov|r| |r|r];cbn [bind_execution] in I;try discriminate.
  destruct (lookup_scalar env hi) as [hiv|r| |r|r];cbn [bind_execution] in I;try discriminate.
  destruct (lookup_scalar env st) as [stv|r| |r|r];cbn [bind_execution] in I;try discriminate.
  cbn [lookup_bindings bind_execution length Nat.eqb andb] in I;unfold bind_instruction_results in I.
  match type of I with bind_execution ?o _=Returned _=>destruct o as [[values m]|r| |r|r];cbn [bind_execution] in I;try discriminate end.
  destruct values;cbn [bind_runtime_values bind_execution] in I;[injection I as <- _;reflexivity|discriminate].
Qed.

Lemma tmp_region_end : forall fuel iw cfg context env memory values final,
  eval_region_in_context fuel iw cfg context ReturnExit [] (RegionEnd ReturnExit []) env memory=Returned (values,final) ->
  values=[] /\ final=memory.
Proof.
  intros fuel iw cfg context env memory values final Run.
  destruct fuel;cbn [eval_region_in_context] in Run;
    destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in Run;try discriminate.
  cbn [exit_eqb lookup_bindings bind_execution] in Run;unfold check_runtime_region_result,check_typed_region_result in Run.
  cbn [bind_execution runtime_arguments_check] in Run;injection Run as <- <-;split;reflexivity.
Qed.

(** The two-nest root: a pure root prefix, the GEMM loop [first] (no results) and nest 2. Its run is the run of the
    root with nest 2 removed, ending in [mid], then nest 2 from [mid] in the environment of the root prefix. *)
Theorem tmp_two_nest_run : forall root first nest fuel iw cfg context env memory values final,
  check_execution_context iw context=Returned tt -> forallb pure_prefix_instruction root=true ->
  (exists lo hi st induction body,first=ForInstruction lo hi st induction [] [] [] [] body) ->
  eval_region_in_context fuel iw cfg context ReturnExit []
    (fold_right RegionDo (RegionDo first (RegionDo nest (RegionEnd ReturnExit []))) root) env memory=Returned (values,final) ->
  exists renv mid nest_fuel,eval_pure_prefix iw context root env=Returned renv /\
    eval_region_in_context fuel iw cfg context ReturnExit [] (fold_right RegionDo (RegionDo first (RegionEnd ReturnExit [])) root)
      env memory=Returned ([],mid) /\
    eval_region_in_context nest_fuel iw cfg context ReturnExit [] (RegionDo nest (RegionEnd ReturnExit [])) renv mid=
      Returned (values,final).
Proof.
  intros root first nest fuel iw cfg context env memory values final Context Pure [lo [hi [st [induction [body ->]]]]] Run.
  destruct (tmp_pure_prefix_run _ _ _ _ _ _ _ _ _ _ _ Context Pure Run) as [remaining [renv [Prefix Same]]].
  rewrite (Same _) in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [r1 [e2 [mid [-> [I Run']]]]].
  pose proof (tmp_for_no_results _ _ _ _ _ _ _ _ _ _ _ _ _ _ I) as ->.
  exists renv,mid,r1;split;[exact Prefix|split;[|exact Run']].
  rewrite (Same _);cbn [eval_region_in_context];rewrite Context;cbn [bind_execution];rewrite I;cbn [bind_execution].
  destruct r1 as [|r2];[cbn [eval_region_in_context] in Run';rewrite Context in Run';discriminate|].
  cbn [eval_region_in_context];rewrite Context;cbn [bind_execution exit_eqb lookup_bindings].
  reflexivity.
Qed.

(** The instructions of a region and its end. *)
Fixpoint tmp_region_list (region:structured_region) : list structured_instruction*structured_region :=
  match region with
  | RegionEnd _ _=>([],region)
  | RegionDo instruction rest=>let '(l,e):=tmp_region_list rest in (instruction::l,e) end.
Lemma tmp_region_list_fold : forall l x kind values,
  tmp_region_list (fold_right RegionDo (RegionDo x (RegionEnd kind values)) l)=(l++[x],RegionEnd kind values).
Proof. induction l as [|a l IH];intros x kind values;cbn [fold_right tmp_region_list app];[reflexivity|rewrite IH;reflexivity]. Qed.

(** The GEMM kernel shape fixes the root prefix and the loop. *)
Lemma tmp_fold_last : forall l1 l2 i1 i2 kind values,
  fold_right RegionDo (RegionDo i1 (RegionEnd kind values)) l1=fold_right RegionDo (RegionDo i2 (RegionEnd kind values)) l2 ->
  l1=l2 /\ i1=i2.
Proof.
  intros l1 l2 i1 i2 kind values Same.
  pose proof (f_equal tmp_region_list Same) as E;rewrite !tmp_region_list_fold in E;injection E as E.
  exact (app_inj_tail _ _ _ _ E).
Qed.

(** ** Nest 2 *)

Lemma tmp_binary_valid : forall op a b,rs_valid (gt_binary_word op a b).
Proof.
  intros op a b;apply rs_valid_raw;unfold gt_binary_word.
  destruct (floating_compute_binary Binary32 NearestEven op a b) eqn:E;[eapply floating_compute_binary_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.
Lemma tmp_binary_eval : forall hw op a b value,rs_valid a -> rs_valid b ->
  eval_floating_in hw Index64 (FloatBinary Binary32 NearestEven op) [rs_word_binding a;rs_word_binding b]=Returned value ->
  value=rs_word_binding (gt_binary_word op a b).
Proof.
  intros hw op a b value Va Vb V;floating_in_reduce_in V;apply rs_valid_raw in Va,Vb.
  destruct (floating_compute_binary_total Binary32 NearestEven op _ _ Va Vb) as [result Computed].
  unfold rs_word_binding in V;rewrite (eval_floating_binary_bits Index64 Binary32 NearestEven op _ _ result Va Vb Computed) in V.
  injection V as <-;unfold rs_word_binding,gt_binary_word;rewrite Computed;reflexivity.
Qed.
Lemma tmp_word_valid : forall cfg context memory view i,rs_valid (tc_view_words cfg context memory view i).
Proof. intros;apply rs_valid_raw,tc_load_word_valid. Qed.
Lemma tmp_make_small : forall z,0<=z<2^62 -> make_bits Index64 Index z=Bits Index z.
Proof. intros z R;apply tc_make_index_small;change (scalar_half Index64 Index) with (2^63);lia. Qed.

Lemma tmp_fold_ext : forall {A B:Type} (f g:A->B->A) l a,(forall a k,In k l -> f a k=g a k) -> fold_left f l a=fold_left g l a.
Proof.
  intros A B f g l;induction l as [|k rest IH];intros a Same;[reflexivity|].
  cbn [fold_left];rewrite (Same a k (or_introl eq_refl));apply IH;intros;apply Same;right;assumption.
Qed.
Lemma tmp_fold_pairs : forall {A:Type} (f:A->nat->A) (c1 c2:nat->nat) l a,
  fold_left f (flat_map (fun j=>[c1 j;c2 j]) l) a=fold_left (fun acc j=>f (f acc (c1 j)) (c2 j)) l a.
Proof. intros A f c1 c2 l;induction l as [|j rest IH];intros a;[reflexivity|cbn [flat_map app fold_left];apply IH]. Qed.

Ltac tmp_keeps K :=
  lazymatch type of K with tc_keeps ?env ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>
      let H':=fresh "K" in pose proof (K _ _ H) as H';clear H end end.

Section Steps.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Lemma tmp_load : forall fuel run result view index env memory local next d (i:nat) m0,
  eval_instruction_in_context Index64 cfg context fuel run (LoadInstruction result view [index]) env memory=Returned (local,next) ->
  env view=Some (FloatingMemrefBinding Binary32 d) -> env index=Some (ScalarBinding (Bits Index (Z.of_nat i))) ->
  memory (view_allocation d)=m0 (view_allocation d) ->
  bind_fresh env result (rs_word_binding (tc_view_words cfg context m0 d i))=Returned local /\ next=memory.
Proof.
  intros fuel run result view index env memory local next d i m0 I View Index Frame.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [descriptor [values [value [L [S [E [B ->]]]]]]].
  unfold lookup_runtime_view in L;rewrite View in L;injection L as <-.
  cbn [lookup_scalars] in S;unfold lookup_scalar in S;rewrite Index in S;cbn [bind_execution lookup_scalars] in S;injection S as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ E) as [-> _].
  unfold tc_view_words;rewrite <-(tc_load_word_frame _ _ _ _ d _ Frame);split;[exact B|reflexivity].
Qed.

Lemma tmp_float : forall fuel run result op a b env memory local next wa wb,
  eval_instruction_in_context Index64 cfg context fuel run
    (FloatingInstruction result (FloatBinary Binary32 NearestEven op) [a;b]) env memory=Returned (local,next) ->
  env a=Some (rs_word_binding wa) -> env b=Some (rs_word_binding wb) -> rs_valid wa -> rs_valid wb ->
  bind_fresh env result (rs_word_binding (gt_binary_word op wa wb))=Returned local /\ next=memory.
Proof.
  intros fuel run result op a b env memory local next wa wb I Ha Hb Va Vb.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_bindings] in L;rewrite Ha,Hb in L;cbn [bind_execution] in L;injection L as <-.
  rewrite (tmp_binary_eval _ _ _ _ _ Va Vb V) in B;split;[exact B|reflexivity].
Qed.

Lemma tmp_store : forall fuel run view value index env memory local next d (i:nat) w A,
  eval_instruction_in_context Index64 cfg context fuel run (StoreInstruction view value [index]) env memory=Returned (local,next) ->
  env view=Some (FloatingMemrefBinding Binary32 d) -> env index=Some (ScalarBinding (Bits Index (Z.of_nat i))) ->
  env value=Some (rs_word_binding w) -> view_element d=Store32 -> view_offset d=0 -> view_strides d=[1] ->
  memory (view_allocation d)=Some A ->
  local=env /\ next=subgroup_output_memory memory (view_allocation d) A
    (write_bytes (allocation_cells A) (4*Z.of_nat i) (encode_integer (config_byte_order cfg) Store32 w)).
Proof.
  intros fuel run view value index env memory local next d i w A I View Index Value Width Offset Strides Present.
  destruct (subgroup_actual_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ I) as [-> [descriptor [binding [args [L [Vb [S St]]]]]]].
  unfold lookup_runtime_view in L;rewrite View in L;injection L as <-.
  rewrite Value in Vb;injection Vb as <-.
  cbn [lookup_scalars] in S;unfold lookup_scalar in S;rewrite Index in S;cbn [bind_execution lookup_scalars] in S;injection S as <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides St) as [raw [allocation [E [_ [Found ->]]]]].
  unfold rs_word_binding in E;injection E as <-.
  rewrite Present in Found;injection Found as <-;split;reflexivity.
Qed.

Lemma tmp_yield2 : forall fuel types a b env memory vals final ba bb,
  eval_region_in_context fuel Index64 cfg context YieldExit types (RegionEnd YieldExit [a;b]) env memory=Returned (vals,final) ->
  env a=Some ba -> env b=Some bb -> vals=[ba;bb] /\ final=memory.
Proof.
  intros fuel types a b env memory vals final ba bb Run Ha Hb.
  destruct fuel;cbn [eval_region_in_context] in Run;rewrite Context in Run;cbn [bind_execution exit_eqb] in Run;[discriminate|].
  cbn [lookup_bindings] in Run;rewrite Ha,Hb in Run;cbn [bind_execution] in Run.
  unfold check_runtime_region_result,check_typed_region_result in Run;cbn [bind_execution] in Run.
  destruct (runtime_arguments_check _ _ _);[injection Run as <- <-;split;reflexivity|discriminate].
Qed.

(** A counted loop of step 1 carrying two FP32 words into two results. *)
Definition tmp_pair_body (run:region_runner) (env:runtime_environment) induction a b body :=
  fun (iv:Z) (carried:list runtime_binding) (m:byte_memory)=>
    bind_execution (bind_runtime_values env [induction;a;b] (ScalarBinding (make_bits Index64 Index iv)::carried))
      (fun local=>run YieldExit [tmp_f32;tmp_f32] body local m).
Lemma tmp_args2 : forall u w,rs_valid u -> rs_valid w ->
  runtime_arguments_check Index64 [tmp_f32;tmp_f32] [rs_word_binding u;rs_word_binding w]=true.
Proof.
  intros u w Vu Vw;apply rs_valid_raw,floating_raw_validb_spec in Vu,Vw.
  cbn;unfold rs_word_binding;cbn;rewrite Vu,Vw;reflexivity.
Qed.
Lemma tmp_for_pair : forall fuel run lo hi st induction a b i1 i2 r1 r2 body env memory local next (hiv:nat) s1 s2,
  eval_instruction_in_context Index64 cfg context fuel run
    (ForInstruction lo hi st induction [a;b] [i1;i2] [r1;r2] [tmp_f32;tmp_f32] body) env memory=Returned (local,next) ->
  env lo=Some (ScalarBinding (Bits Index 0)) -> env hi=Some (ScalarBinding (Bits Index (Z.of_nat hiv))) ->
  env st=Some (ScalarBinding (Bits Index 1)) -> env i1=Some (rs_word_binding s1) -> env i2=Some (rs_word_binding s2) ->
  rs_valid s1 -> rs_valid s2 -> Z.of_nat hiv<2^62 ->
  exists vals,run_runtime_for fuel Index64 [tmp_f32;tmp_f32] (tmp_pair_body run env induction a b body) 0 (Z.of_nat hiv) 1
    [rs_word_binding s1;rs_word_binding s2] memory=Returned (vals,next) /\ bind_runtime_values env [r1;r2] vals=Returned local.
Proof.
  intros fuel run lo hi st induction a b i1 i2 r1 r2 body env memory local next hiv s1 s2 I Hlo Hhi Hst H1 H2 V1 V2 Small.
  unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_scalar in I;rewrite Hlo,Hhi,Hst in I;cbn [bind_execution lookup_bindings length Nat.eqb andb] in I.
  rewrite H1,H2 in I;cbn [bind_execution lookup_bindings length Nat.eqb andb] in I.
  unfold bind_instruction_results in I.
  unfold eval_runtime_for,eval_typed_for in I;
    rewrite (rs_index_args 0 (Z.of_nat hiv) ltac:(change (scalar_half Index64 Index) with (2^63);lia)
      ltac:(change (scalar_half Index64 Index) with (2^63);lia)) in I;cbn [andb] in I.
  rewrite (tmp_args2 _ _ V1 V2) in I.
  rewrite (rs_signed_small 0) in I by (change (scalar_half Index64 Index) with (2^63);lia).
  rewrite (rs_signed_small (Z.of_nat hiv)) in I by (change (scalar_half Index64 Index) with (2^63);lia).
  replace (signed_bits Index64 Index 1) with 1 in I by reflexivity;cbn [Z.ltb Z.compare] in I.
  match type of I with context[run_typed_for fuel Index64 ?c ?bd 0 (Z.of_nat hiv) 1 ?v memory]=>
    destruct (run_typed_for fuel Index64 c bd 0 (Z.of_nat hiv) 1 v memory) as [[out m]|r| |r|r] eqn:R end;
    cbn [bind_execution] in I;try discriminate.
  destruct (bind_runtime_values env [r1;r2] out) as [l|r| |r|r] eqn:B;cbn [bind_execution] in I;try discriminate.
  injection I as <- <-;exists out;split;[exact R|exact B].
Qed.

Lemma tmp_pair_fold : forall (step:nat->Z*Z->Z*Z) fuel types body (hi:nat) memory (lo:nat) (seed:Z*Z) values final,
  (forall j acc,rs_valid (fst acc) -> rs_valid (snd acc) -> rs_valid (fst (step j acc)) /\ rs_valid (snd (step j acc))) ->
  (forall (j:nat) acc returned next,(lo<=j<hi)%nat -> rs_valid (fst acc) -> rs_valid (snd acc) ->
    body (Z.of_nat j) [rs_word_binding (fst acc);rs_word_binding (snd acc)] memory=Returned (returned,next) ->
    returned=[rs_word_binding (fst (step j acc));rs_word_binding (snd (step j acc))] /\ next=memory) ->
  rs_valid (fst seed) -> rs_valid (snd seed) ->
  run_runtime_for fuel Index64 types body (Z.of_nat lo) (Z.of_nat hi) 1
    [rs_word_binding (fst seed);rs_word_binding (snd seed)] memory=Returned (values,final) ->
  values=[rs_word_binding (fst (fold_left (fun acc j=>step j acc) (seq lo (hi-lo)) seed));
    rs_word_binding (snd (fold_left (fun acc j=>step j acc) (seq lo (hi-lo)) seed))] /\ final=memory.
Proof.
  intros step;induction fuel as [|fuel IH];intros types body hi memory lo seed values final Keep Body V1 V2 Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (Z.of_nat lo<?Z.of_nat hi) eqn:Active;[discriminate|].
    injection Run as <- <-;apply Z.ltb_ge in Active.
    replace (hi-lo)%nat with O by lia;split;reflexivity.
  - destruct (Z.of_nat lo<?Z.of_nat hi) eqn:Active.
    + apply Z.ltb_lt in Active.
      destruct (signed_index_rangeb Index64 (Z.of_nat lo+1));[|discriminate].
      destruct (body (Z.of_nat lo) _ memory) as [[returned next]|reason| |reason|reason] eqn:Iteration;
        cbn [check_typed_region_result bind_execution] in Run;try discriminate.
      destruct (runtime_arguments_check Index64 types returned);cbn [bind_execution] in Run;[|discriminate].
      destruct (Body lo seed returned next ltac:(lia) V1 V2 Iteration) as [-> ->].
      replace (Z.of_nat lo+1) with (Z.of_nat (S lo)) in Run by lia.
      destruct (Keep lo seed V1 V2) as [K1 K2].
      destruct (IH types body hi memory (S lo) (step lo seed) values final Keep
        ltac:(intros;apply Body;[lia|assumption|assumption|assumption]) K1 K2 Run) as [Values Final].
      split;[|exact Final].
      replace (hi-lo)%nat with (S (hi-S lo)) by lia.
      exact Values.
    + injection Run as <- <-;apply Z.ltb_ge in Active.
      replace (hi-lo)%nat with O by lia;split;reflexivity.
Qed.

Lemma tmp_enter_pair : forall (run:region_runner) env induction a b body (j:nat) u w m vals m',
  tmp_pair_body run env induction a b body (Z.of_nat j) [rs_word_binding u;rs_word_binding w] m=Returned (vals,m') ->
  Z.of_nat j<2^62 ->
  exists local,local induction=Some (ScalarBinding (Bits Index (Z.of_nat j))) /\ local a=Some (rs_word_binding u) /\
    local b=Some (rs_word_binding w) /\ tc_keeps env local /\ run YieldExit [tmp_f32;tmp_f32] body local m=Returned (vals,m').
Proof.
  intros run env induction a b body j u w m vals m' Body Small;unfold tmp_pair_body in Body;cbn [bind_runtime_values] in Body.
  destruct (bind_fresh env induction _) as [e1| | | |] eqn:B1;cbn [bind_execution] in Body;try discriminate.
  destruct (bind_fresh e1 a _) as [e2| | | |] eqn:B2;cbn [bind_execution] in Body;try discriminate.
  destruct (bind_fresh e2 b _) as [e3| | | |] eqn:B3;cbn [bind_execution] in Body;try discriminate.
  exists e3;split;[|split;[|split;[|split]]].
  - rewrite (tc_fresh_keep _ _ _ _ _ _ B3 (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1))),tmp_make_small by lia;reflexivity.
  - exact (tc_fresh_keep _ _ _ _ _ _ B3 (tc_fresh _ _ _ _ B2)).
  - exact (tc_fresh _ _ _ _ B3).
  - exact (tc_keeps_trans _ _ _ (tc_keeps_fresh _ _ _ _ B1) (tc_keeps_trans _ _ _ (tc_keeps_fresh _ _ _ _ B2) (tc_keeps_fresh _ _ _ _ B3))).
  - exact Body.
Qed.

Lemma tmp_enter_unit : forall (run:region_runner) env induction body (i:nat) m vals m',
  rs_unit_body run env induction body (Z.of_nat i) [] m=Returned (vals,m') -> Z.of_nat i<2^62 ->
  exists local,local induction=Some (ScalarBinding (Bits Index (Z.of_nat i))) /\ tc_keeps env local /\
    run YieldExit [] body local m=Returned (vals,m').
Proof.
  intros run env induction body i m vals m' Body Small;unfold rs_unit_body in Body;cbn [bind_runtime_values] in Body.
  destruct (bind_fresh env induction _) as [local| | | |] eqn:B;cbn [bind_execution] in Body;try discriminate.
  exists local;split;[rewrite (tc_fresh _ _ _ _ B),tmp_make_small by lia;reflexivity|split;[exact (tc_keeps_fresh _ _ _ _ B)|exact Body]].
Qed.
End Steps.

Ltac tmp_subst_state E := match type of E with ?v=_=>subst v end.
Ltac tmp_index Context Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (ScalarInstruction _ (tc_index_op _) [?a;?b]) ?env _=Returned _ |- _=>
   match goal with Ha:env a=Some (ScalarBinding (Bits Index (Z.of_nat ?u))) |- _=>
   match goal with Hb:env b=Some (ScalarBinding (Bits Index (Z.of_nat ?w))) |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ u w Context I Ha Hb ltac:(cbn;tauto) ltac:(intros;discriminate)
      ltac:(cbn [rs_nat_value];lia)) as [B E];clear I;tmp_subst_state E;cbn [rs_nat_value] in B;rs_keep B end end end.
Ltac tmp_load_step Context Run m0 :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (LoadInstruction _ ?v [?i]) ?env _=Returned _ |- _=>
   match goal with Hv:env v=Some (FloatingMemrefBinding Binary32 ?d),Hi:env i=Some (ScalarBinding (Bits Index (Z.of_nat ?k))) |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (tmp_load _ _ Context _ _ _ _ _ _ _ _ _ _ k m0 I Hv Hi ltac:(assumption)) as [B E];clear I;tmp_subst_state E;
      rs_keep B end end.
Lemma tmp_lane_valid : forall W v t,rs_valid (fst (tgp_lane W v t)) /\ rs_valid (snd (tgp_lane W v t)).
Proof.
  intros W v t;unfold tgp_lane.
  generalize (0%Z,0%Z) (conj rs_zero_valid rs_zero_valid:rs_valid (fst (0%Z,0%Z)) /\ rs_valid (snd (0%Z,0%Z))).
  induction (tgp_lane_columns W t) as [|col rest IH];intros acc Valid;[exact Valid|cbn [fold_left];apply IH].
  unfold tgp_step,tgp_add;cbn [fst snd];split;apply tmp_binary_valid.
Qed.
Ltac tmp_valid := first [assumption|apply tmp_binary_valid|apply tmp_word_valid|exact rs_zero_valid
  |apply (proj1 (tmp_lane_valid _ _ _))|apply (proj2 (tmp_lane_valid _ _ _))].
Ltac tmp_float_step Context Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (FloatingInstruction _ (FloatBinary Binary32 NearestEven _) [?a;?b]) ?env _=Returned _ |- _=>
   match goal with Ha:env a=Some (rs_word_binding ?u) |- _=> match goal with Hb:env b=Some (rs_word_binding ?w) |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (tmp_float _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ I Ha Hb ltac:(tmp_valid) ltac:(tmp_valid)) as [B E];clear I;
      tmp_subst_state E;rs_keep B end end end.

Section Nest.
Local Open Scope nat_scope.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variables W N G Q rows:nat.
Hypothesis Groups:(N/W=G)%nat.
Hypothesis Lanes:(W/8=Q)%nat.
Hypothesis Width:tgp_widthb W=true.
Hypothesis Bound:(Z.of_nat (rows*N+N)<2^62)%Z.
Hypothesis RowsBound:(Z.of_nat rows<2^62)%Z.
Variables zero one c p:nat.
Variables Vc Vp:memref_descriptor.
Hypothesis Apart:view_allocation Vc<>view_allocation Vp.
Variable m0:byte_memory.
Local Notation cw:=(tc_view_words cfg context m0 Vc).

Lemma tmp_width_facts : (Q*8=W /\ 2<=Q /\ 16<=W /\ G*W<=N /\ W<=64)%nat.
Proof.
  assert (Le:(G*W<=N)%nat) by (rewrite <-Groups,Nat.mul_comm;apply Nat.Div0.mul_div_le).
  unfold tgp_widthb in Width;repeat rewrite Bool.orb_true_iff in Width.
  destruct Width as [[E|E]|E];apply Nat.eqb_eq in E;subst W;rewrite <-Lanes;cbn;lia.
Qed.

(** One lane: the fold [tgp_lane] of the group whose first word is C word [b]. *)
Lemma tmp_lane_run : forall (x:nat->nat) t fuel env memory local next (b:nat),
  (t<4)%nat -> (b+W<=rows*N)%nat ->
  env zero=Some (ScalarBinding (Bits Index 0)) -> env one=Some (ScalarBinding (Bits Index (Z.of_nat 1))) ->
  env (x 4)=Some (ScalarBinding (Bits Index (Z.of_nat Q))) -> env (x 5)=Some (ScalarBinding (Bits Index (Z.of_nat 8))) ->
  env (x (7+t))=Some (ScalarBinding (Bits Index (Z.of_nat (2*t)))) -> env (x 12)=Some (rs_word_binding 0) ->
  env (x 17)=Some (ScalarBinding (Bits Index (Z.of_nat b))) -> env (x 18)=Some (rs_word_binding (cw b)) ->
  env c=Some (FloatingMemrefBinding Binary32 Vc) -> memory (view_allocation Vc)=m0 (view_allocation Vc) ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (tmp_lane x zero one c t) env memory=Returned (local,next) ->
  next=memory /\ tc_keeps env local /\
  local (x (tmp_lane_base t+3))=Some (rs_word_binding (fst (tgp_lane W (fun col=>cw (b+col)) t))) /\
  local (x (tmp_lane_base t+4))=Some (rs_word_binding (snd (tgp_lane W (fun col=>cw (b+col)) t))).
Proof.
  intros x t fuel env memory local next b Lt Fits Hz Ho H4 H5 Ht H12 H17 H18 Hc Frame I.
  destruct tmp_width_facts as [Q8 [Q2 [W16 [GW W64]]]].
  unfold tmp_lane in I;cbv beta zeta in I.
  destruct (tmp_for_pair cfg context Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q 0 0 I Hz H4 Ho H12 H12
    rs_zero_valid rs_zero_valid ltac:(lia)) as [vals [Loop Bind]].
  set (s:=cw b).
  set (step:=fun (j:nat) (acc:Z*Z)=>tgp_step s (tgp_step s acc (cw (b+j*8+2*t))) (cw (b+j*8+2*t+1))).
  assert (Body:forall (j:nat) acc returned m',(0<=j<Q)%nat -> rs_valid (fst acc) -> rs_valid (snd acc) ->
    tmp_pair_body (eval_region_in_context fuel Index64 cfg context) env (x (tmp_lane_base t+0)) (x (tmp_lane_base t+1))
      (x (tmp_lane_base t+2))
      (tmp_region
        [tmp_ix Mul (x (tmp_lane_base t+5)) (x (tmp_lane_base t+0)) (x 5);
         tmp_ix Add (x (tmp_lane_base t+6)) (x 17) (x (tmp_lane_base t+5));
         tmp_ix Add (x (tmp_lane_base t+7)) (x (tmp_lane_base t+6)) (x (7+t));
         LoadInstruction (x (tmp_lane_base t+8)) c [x (tmp_lane_base t+7)];
         tmp_fx ComputeSubtract (x (tmp_lane_base t+9)) (x (tmp_lane_base t+8)) (x 18);
         tmp_fx ComputeMultiply (x (tmp_lane_base t+10)) (x (tmp_lane_base t+9)) (x (tmp_lane_base t+9));
         tmp_fx ComputeAdd (x (tmp_lane_base t+11)) (x (tmp_lane_base t+1)) (x (tmp_lane_base t+9));
         tmp_fx ComputeAdd (x (tmp_lane_base t+12)) (x (tmp_lane_base t+2)) (x (tmp_lane_base t+10));
         tmp_ix Add (x (tmp_lane_base t+13)) (x (tmp_lane_base t+7)) one;
         LoadInstruction (x (tmp_lane_base t+14)) c [x (tmp_lane_base t+13)];
         tmp_fx ComputeSubtract (x (tmp_lane_base t+15)) (x (tmp_lane_base t+14)) (x 18);
         tmp_fx ComputeMultiply (x (tmp_lane_base t+16)) (x (tmp_lane_base t+15)) (x (tmp_lane_base t+15));
         tmp_fx ComputeAdd (x (tmp_lane_base t+17)) (x (tmp_lane_base t+11)) (x (tmp_lane_base t+15));
         tmp_fx ComputeAdd (x (tmp_lane_base t+18)) (x (tmp_lane_base t+12)) (x (tmp_lane_base t+16))]
        (RegionEnd YieldExit [x (tmp_lane_base t+17);x (tmp_lane_base t+18)]))
      (Z.of_nat j) [rs_word_binding (fst acc);rs_word_binding (snd acc)] memory=Returned (returned,m') ->
    returned=[rs_word_binding (fst (step j acc));rs_word_binding (snd (step j acc))] /\ m'=memory).
  { intros j acc returned m' Range Va Vb Run0.
    destruct (tmp_enter_pair _ _ _ _ _ _ _ _ _ _ _ _ Run0 ltac:(lia)) as [loc [Hj [Ha [Hb [Kl Run]]]]];clear Run0.
    tmp_keeps Kl.
    unfold tmp_region in Run;cbn [fold_right] in Run;unfold tmp_ix,tmp_fx in Run.
    tmp_index Context Run;tmp_index Context Run;tmp_index Context Run.
    tmp_load_step Context Run m0.
    do 4 tmp_float_step Context Run.
    tmp_index Context Run.
    tmp_load_step Context Run m0.
    do 4 tmp_float_step Context Run.
    match goal with H1:?e (x (tmp_lane_base t+17))=Some ?v1,H2:?e (x (tmp_lane_base t+18))=Some ?v2 |- _=>
      destruct (tmp_yield2 _ _ Context _ _ _ _ _ _ _ _ _ _ Run H1 H2) as [-> ->] end.
    split;reflexivity. }
  destruct (tmp_pair_fold step fuel _ _ Q memory 0 (0%Z,0%Z) vals next
    ltac:(intros;split;cbn [step tgp_step fst snd];unfold tgp_add;apply tmp_binary_valid) Body rs_zero_valid rs_zero_valid Loop)
    as [Vals ->].
  subst vals;cbn [bind_runtime_values] in Bind.
  destruct (bind_fresh env _ _) as [e1| | | |] eqn:B1;cbn [bind_execution] in Bind;try discriminate.
  destruct (bind_fresh e1 _ _) as [e2| | | |] eqn:B2;cbn [bind_execution] in Bind;try discriminate.
  injection Bind as <-.
  assert (Same:fold_left (fun acc j=>step j acc) (seq 0 (Q-0)) (0%Z,0%Z)=tgp_lane W (fun col=>cw (b+col)) t).
  { unfold tgp_lane,tgp_lane_columns;rewrite Lanes,tmp_fold_pairs,Nat.sub_0_r,Nat.add_0_r.
    apply tmp_fold_ext;intros acc j _;unfold step,s.
    replace (b+(8*j+2*t))%nat with (b+j*8+2*t)%nat by lia.
    replace (b+(8*j+2*t+1))%nat with (b+j*8+2*t+1)%nat by lia;reflexivity. }
  rewrite Same in B1,B2.
  split;[reflexivity|split].
  - exact (tc_keeps_trans _ _ _ (tc_keeps_fresh _ _ _ _ B1) (tc_keeps_fresh _ _ _ _ B2)).
  - split;[exact (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1))|exact (tc_fresh _ _ _ _ B2)].
Qed.

Hypothesis Pelement:view_element Vp=Store32.
Hypothesis Poffset:view_offset Vp=0%Z.
Hypothesis Pstrides:view_strides Vp=[1%Z].
Variable A0:byte_allocation.
Hypothesis Present:m0 (view_allocation Vp)=Some A0.

(** The bytes of P word [j], the P cells after the first [k] words, and the memory after them. *)
Definition tmp_payload (j:nat) := encode_integer (config_byte_order cfg) Store32 (tgp_partials_word W N cw j).
Definition tmp_cells (k:nat) := warp_fold_reference_cells tmp_payload (rev (seq 0 k)) (allocation_cells A0).
Definition tmp_state (k:nat) (m:byte_memory) :=
  (forall a,a<>view_allocation Vp -> m a=m0 a) /\ m (view_allocation Vp)=Some (with_cells A0 (tmp_cells k)).

Lemma tmp_cells_step : forall k,
  write_bytes (write_bytes (tmp_cells k) (4*Z.of_nat k) (tmp_payload k)) (4*Z.of_nat (S k)) (tmp_payload (S k))=
  tmp_cells (S (S k)).
Proof.
  intros k;unfold tmp_cells;rewrite seq_S,seq_S,!rev_app_distr,!Nat.add_0_l;cbn [rev app warp_fold_reference_cells];reflexivity.
Qed.

Lemma tmp_word_index : forall r g,g<G ->
  tgp_partials_word W N cw (2*(r*G+g))=fst (tgp_row_group_moments W N cw r g) /\
  tgp_partials_word W N cw (S (2*(r*G+g)))=snd (tgp_row_group_moments W N cw r g).
Proof.
  intros r g Lg;rewrite <-Groups in Lg|-*.
  destruct (tgp_partials_word_index W N cw r g ltac:(lia) Lg) as [E0 E1].
  rewrite Nat.add_1_r in E1;split;assumption.
Qed.

Lemma tmp_with_cells_self : forall a,with_cells a (allocation_cells a)=a.
Proof. intros [];reflexivity. Qed.

Ltac tmp_lane_step Context Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ ?f _ (tmp_lane ?x _ _ _ ?t) ?e ?mm=Returned (?l,?n) |- _=>
    let L:=fresh "L" in pose proof (tmp_lane_run x t f e mm l n) as L;
    match goal with B:e _=Some (rs_word_binding (tc_view_words _ _ _ _ ?b)) |- _=>specialize (L b) end;
    specialize (L ltac:(lia) ltac:(lia));repeat (specialize (L ltac:(assumption)));
    let E:=fresh "E" in let K:=fresh "K" in let La:=fresh "La" in let Lb:=fresh "Lb" in
    destruct L as [E [K [La Lb]]];clear I;tmp_subst_state E;tmp_keeps K end.

(** The group loop of row [r]: it stores the partials of every group of the row. *)
Lemma tmp_group_loop_run : forall (x:nat->nat) fuel env memory local next (r:nat),
  (r<rows)%nat ->
  env zero=Some (ScalarBinding (Bits Index 0)) -> env one=Some (ScalarBinding (Bits Index (Z.of_nat 1))) ->
  env (x 2)=Some (ScalarBinding (Bits Index (Z.of_nat G))) -> env (x 3)=Some (ScalarBinding (Bits Index (Z.of_nat W))) ->
  env (x 4)=Some (ScalarBinding (Bits Index (Z.of_nat Q))) -> env (x 5)=Some (ScalarBinding (Bits Index (Z.of_nat 8))) ->
  env (x 6)=Some (ScalarBinding (Bits Index (Z.of_nat 2))) -> env (x 7)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) ->
  env (x 8)=Some (ScalarBinding (Bits Index (Z.of_nat 2))) -> env (x 9)=Some (ScalarBinding (Bits Index (Z.of_nat 4))) ->
  env (x 10)=Some (ScalarBinding (Bits Index (Z.of_nat 6))) -> env (x 12)=Some (rs_word_binding 0) ->
  env (x 13)=Some (ScalarBinding (Bits Index (Z.of_nat (r*N)))) ->
  env (x 14)=Some (ScalarBinding (Bits Index (Z.of_nat (r*(2*G))))) ->
  env c=Some (FloatingMemrefBinding Binary32 Vc) -> env p=Some (FloatingMemrefBinding Binary32 Vp) ->
  tmp_state (2*(r*G)) memory ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (tmp_group_loop x zero one c p) env memory=Returned (local,next) ->
  local=env /\ tmp_state (2*(r*G+G)) next.
Proof.
  intros x fuel env memory local next r Lr Hz Ho H2 H3 H4 H5 H6 H7 H8 H9 H10 H12 H13 H14 Hc Hp State I.
  destruct tmp_width_facts as [Q8 [Q2 [W16 [GW W64]]]].
  assert (GN:G<=N) by nia.
  assert (RowFit:r*N+N<=rows*N) by nia.
  unfold tmp_group_loop in I;cbv beta zeta in I.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat G) I Hz H2 Ho
    ltac:(change (scalar_half Index64 Index) with (2^63)%Z;lia) ltac:(change (scalar_half Index64 Index) with (2^63)%Z;lia))
    as [-> [out Loop]];clear I.
  split;[reflexivity|].
  pose (Inv:=fun (z:Z) (m:byte_memory)=>tmp_state (2*(r*G+Z.to_nat z)) m).
  assert (Final:Inv (Z.of_nat G) next).
  { match type of Loop with run_runtime_for _ _ _ ?bd _ _ _ _ _=_=>
      apply (rs_unit_loop Inv fuel bd 0 (Z.of_nat G) memory out next) end;[lia| |intros z m vals m' Range St Body|exact Loop].
    - unfold Inv;rewrite Nat.add_0_r;exact State.
    - unfold Inv in St|-*.
      set (g:=Z.to_nat z) in *.
      replace z with (Z.of_nat g) in Body by lia.
      replace (Z.to_nat (z+1)) with (S g) by lia.
      assert (Lg:g<G) by lia.
      assert (GroupFit:g*W+W<=N) by nia.
      assert (PFit:r*(2*G)+2*G<=rows*N) by nia.
      destruct (tmp_enter_unit _ _ _ _ g _ _ _ Body ltac:(lia)) as [loc [Hg [Kl Run]]];clear Body.
      tmp_keeps Kl.
      destruct St as [Frame PState].
      assert (FrameC:m (view_allocation Vc)=m0 (view_allocation Vc)) by (apply Frame;exact Apart).
      unfold tmp_region in Run;cbn [fold_right app map] in Run;unfold tmp_ix,tmp_fx in Run.
      tmp_index Context Run;tmp_index Context Run.
      tmp_load_step Context Run m0.
      do 4 tmp_lane_step Context Run.
      do 6 tmp_float_step Context Run.
      do 3 tmp_index Context Run.
      replace (r*(2*G)+g*2) with (2*(r*G+g)) in * by lia.
      replace (2*(r*G+g)+1) with (S (2*(r*G+g))) in * by lia.
      set (k:=2*(r*G+g)) in *.
      rs_head Run.
      match goal with I:eval_instruction_in_context _ _ _ _ _ (StoreInstruction _ ?v [?i]) ?e _=Returned _ |- _=>
        match goal with Hp':e p=Some _ |- _=>match goal with Hi:e i=Some (ScalarBinding (Bits Index (Z.of_nat k))) |- _=>
        match goal with Hv:e v=Some (rs_word_binding ?w) |- _=>
          destruct (tmp_store _ _ _ _ _ _ _ _ _ _ _ _ k w _ I Hp' Hi Hv Pelement Poffset Pstrides PState) as [Le1 Me1];
          clear I;subst e end end end end.
      rs_head Run.
      match goal with I:eval_instruction_in_context _ _ _ _ _ (StoreInstruction _ ?v [?i]) ?e ?mm=Returned _ |- _=>
        match goal with Hp':e p=Some _ |- _=>match goal with Hi:e i=Some (ScalarBinding (Bits Index (Z.of_nat (S k)))) |- _=>
        match goal with Hv:e v=Some (rs_word_binding ?w) |- _=>
          assert (P1:mm (view_allocation Vp)=Some (with_cells (with_cells A0 (tmp_cells k))
            (write_bytes (tmp_cells k) (4*Z.of_nat k) (encode_integer (config_byte_order cfg) Store32
              (gt_binary_word ComputeAdd (gt_binary_word ComputeAdd
                (fst (tgp_lane W (fun col=>cw (r*N+g*W+col)) 0)) (fst (tgp_lane W (fun col=>cw (r*N+g*W+col)) 1)))
                (gt_binary_word ComputeAdd
                (fst (tgp_lane W (fun col=>cw (r*N+g*W+col)) 2)) (fst (tgp_lane W (fun col=>cw (r*N+g*W+col)) 3))))))))
            by (rewrite Me1;apply replace_allocation_same);
          destruct (tmp_store _ _ _ _ _ _ _ _ _ _ _ _ (S k) w _ I Hp' Hi Hv Pelement Poffset Pstrides P1) as [Le2 Me2];
          clear I;subst e end end end end.
      pose proof (rs_yield_unit _ _ _ _ _ _ _ Context Run) as ->.
      split.
      + intros a Ne;rewrite Me2;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Ne.
        rewrite Me1;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Ne;exact (Frame a Ne).
      + rewrite Me2;unfold subgroup_output_memory;rewrite replace_allocation_same.
        replace (2*(r*G+S g)) with (S (S k)) by (unfold k;lia).
        rewrite <-tmp_cells_step;unfold tmp_payload.
        destruct (tmp_word_index r g Lg) as [W0 W1];fold k in W0,W1;rewrite W0,W1.
        reflexivity. }
  unfold Inv in Final;rewrite Nat2Z.id in Final;exact Final.
Qed.

Lemma tmp_const : forall fuel run result v env memory local next,
  eval_instruction_in_context Index64 cfg context fuel run
    (ScalarInstruction result (tc_op (Constant (tc_fast_z v)) [] Index) []) env memory=Returned (local,next) ->
  (Z.of_nat v<2^62)%Z ->
  bind_fresh env result (ScalarBinding (Bits Index (Z.of_nat v)))=Returned local /\ next=memory.
Proof.
  intros fuel run result v env memory local next I Small.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [value [L [E [B ->]]]]].
  cbn [lookup_scalars] in L;injection L as <-.
  rewrite tc_fast_z_spec in E;change (tc_op (Constant (Z.of_nat v)) [] Index) with (index_constant (Z.of_nat v)) in E.
  rewrite eval_index_constant in E by (change (scalar_modulus Index64 Index) with (2^64)%Z;lia).
  rewrite tmp_make_small in E by lia;injection E as <-;split;[exact B|reflexivity].
Qed.
Lemma tmp_fzero : forall fuel run result env memory local next,
  eval_instruction_in_context Index64 cfg context fuel run (FloatingInstruction result (FloatConstant Binary32 0) []) env memory=
    Returned (local,next) ->
  bind_fresh env result (rs_word_binding 0)=Returned local /\ next=memory.
Proof.
  intros fuel run result env memory local next I.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_bindings] in L;injection L as <-.
  cbn [eval_floating_in] in V;rewrite eval_floating_constant_bits in V by (apply rs_valid_raw,rs_zero_valid);injection V as <-.
  split;[exact B|reflexivity].
Qed.

Ltac tmp_const_step Context Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (ScalarInstruction _ (tc_op (Constant (tc_fast_z _)) [] Index) []) _ _=Returned _ |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (tmp_const _ _ _ _ _ _ _ _ I ltac:(lia)) as [B E];clear I;tmp_subst_state E;rs_keep B end.

(** Nest 2 (its erased template) from [m0]: the state after all [2*rows*G] partial words. *)
Theorem tmp_nest_template_run : forall xs fuel env values final rows_id,
  env zero=Some (ScalarBinding (Bits Index 0)) -> env one=Some (ScalarBinding (Bits Index 1)) ->
  env rows_id=Some (ScalarBinding (Bits Index (Z.of_nat rows))) ->
  env c=Some (FloatingMemrefBinding Binary32 Vc) -> env p=Some (FloatingMemrefBinding Binary32 Vp) ->
  eval_region_in_context fuel Index64 cfg context ReturnExit []
    (RegionDo (tmp_nest_template W N zero one rows_id c p xs) (RegionEnd ReturnExit [])) env m0=Returned (values,final) ->
  tmp_state (2*(rows*G)) final.
Proof.
  intros xs fuel env values final rows_id Hz Ho Hr Hc Hp Run.
  destruct tmp_width_facts as [Q8 [Q2 [W16 [GW W64]]]].
  assert (GN:G<=N) by nia.
  rs_head Run.
  destruct (tmp_region_end _ _ _ _ _ _ _ _ Run) as [_ ->];clear Run.
  unfold tmp_nest_template in I;cbv beta zeta in I;rewrite Groups,Lanes in I.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat rows) I Hz Hr Ho
    ltac:(change (scalar_half Index64 Index) with (2^63)%Z;lia) ltac:(change (scalar_half Index64 Index) with (2^63)%Z;nia))
    as [_ [out Loop]];clear I.
  pose (Inv:=fun (z:Z) (m:byte_memory)=>tmp_state (2*(Z.to_nat z*G)) m).
  assert (Final:Inv (Z.of_nat rows) m).
  { match type of Loop with run_runtime_for ?fl _ _ ?bd _ _ _ _ _=_=>
      apply (rs_unit_loop Inv fl bd 0 (Z.of_nat rows) m0 out m) end;[lia| |intros z mm vals mm' Range St Body|exact Loop].
    - unfold Inv,tmp_state,tmp_cells;cbn [Z.to_nat Nat.mul seq rev warp_fold_reference_cells].
      rewrite tmp_with_cells_self;split;[reflexivity|exact Present].
    - unfold Inv in St|-*.
      set (r:=Z.to_nat z) in *.
      replace z with (Z.of_nat r) in Body by lia.
      replace (Z.to_nat (z+1)) with (S r) by lia.
      assert (Lr:r<rows) by lia.
      assert (RowFit:r*N+N<=rows*N) by nia.
      assert (PFit:r*(2*G)+2*G<=rows*N) by nia.
      destruct (tmp_enter_unit _ _ _ _ r _ _ _ Body ltac:(lia)) as [loc [Hrow [Kl Run]]];clear Body.
      tmp_keeps Kl.
      unfold tmp_region in Run;cbn [fold_right] in Run;unfold tmp_k,tmp_ix in Run.
      do 11 tmp_const_step Context Run.
      rs_head Run;destruct (tmp_fzero _ _ _ _ _ _ _ I) as [B E];clear I;tmp_subst_state E;rs_keep B.
      do 2 tmp_index Context Run.
      rs_head Run.
      match goal with I:eval_instruction_in_context _ _ _ ?f _ (tmp_group_loop _ _ _ _ _) ?e ?m1=Returned (?l,?n) |- _=>
        pose proof (tmp_group_loop_run (fun i=>nth i xs 0) f e m1 l n r Lr) as L end.
      repeat (specialize (L ltac:(assumption))).
      destruct L as [-> St'].
      rewrite (rs_yield_unit _ _ _ _ _ _ _ Context Run).
      replace (2*(S r*G)) with (2*(r*G+G)) by lia;exact St'. }
  unfold Inv in Final;rewrite Nat2Z.id in Final;exact Final.
Qed.

(** Nest 2 as it appears in the source (its erasure is the template): P holds the partials words of the C words of
    [m0] at its first [tgp_partials_extent W N rows] words, and every other allocation is unchanged. *)
Theorem tmp_nest_run : forall nest xs fuel env values final rows_id,
  rs_erase_instruction nest=tmp_nest_template W N zero one rows_id c p xs ->
  env zero=Some (ScalarBinding (Bits Index 0)) -> env one=Some (ScalarBinding (Bits Index 1)) ->
  env rows_id=Some (ScalarBinding (Bits Index (Z.of_nat rows))) ->
  env c=Some (FloatingMemrefBinding Binary32 Vc) -> env p=Some (FloatingMemrefBinding Binary32 Vp) ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (RegionDo nest (RegionEnd ReturnExit [])) env m0=
    Returned (values,final) ->
  (forall a,a<>view_allocation Vp -> final a=m0 a) /\
  byte_memory_equiv final (subgroup_output_memory m0 (view_allocation Vp) A0
    (warp_fold_reference_cells tmp_payload (seq 0 (tgp_partials_extent W N rows)) (allocation_cells A0))).
Proof.
  intros nest xs fuel env values final rows_id Erased Hz Ho Hr Hc Hp Run.
  apply rs_erase_run in Run;cbn [rs_erase] in Run;rewrite Erased in Run.
  destruct (tmp_nest_template_run xs fuel env values final rows_id Hz Ho Hr Hc Hp Run) as [Frame Cells].
  split;[exact Frame|].
  intros id;unfold subgroup_output_memory.
  destruct (Nat.eq_dec id (view_allocation Vp)) as [->|Ne].
  - rewrite Cells,replace_allocation_same;split;[reflexivity|].
    intros address;cbn [allocation_cells with_cells];unfold tmp_cells,tgp_partials_extent;rewrite Groups.
    replace (2*rows*G) with (2*(rows*G)) by lia.
    apply warp_fold_reference_cells_permutation;[intros;apply encode_integer_length|apply Permutation_sym,Permutation_rev].
  - rewrite (Frame id Ne),replace_allocation_other by exact Ne.
    destruct (m0 id);[apply allocation_equiv_refl|exact I].
Qed.
End Nest.
