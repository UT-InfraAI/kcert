(** * One output event of the Winograd source (#466): the column region computes the strict FP32
    Winograd value of its output and stores it at [obase + j]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref WinogradConv.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains PolicyWinograd.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradPrograms WinogradTemplate WinogradFacts WinogradValues.
Import ListNotations.
Open Scope Z_scope.

(** ** Generic steps *)
Lemma wg_bind_values : forall ids vals env next,bind_runtime_values env ids vals=Returned next ->
  List.length ids=List.length vals /\ tc_keeps env next /\
  forall k,(k<List.length ids)%nat -> next (nth k ids 0%nat)=Some (nth k vals wb_default).
Proof.
  induction ids as [|id ids IH];intros [|v vals] env next B;cbn in B;try discriminate.
  - injection B as <-;split;[reflexivity|split;[intros i b K;exact K|intros k K;cbn in K;lia]].
  - destruct (bind_fresh env id v) as [mid|r| |r|r] eqn:F;cbn [bind_execution] in B;try discriminate.
    destruct (IH vals mid next B) as [L [Keep At]].
    pose proof (tc_fresh _ _ _ _ F) as Fresh;pose proof (tc_keeps_fresh _ _ _ _ F) as K1.
    split;[cbn;lia|split;[intros i b Kn;apply Keep,K1,Kn|]].
    intros [|k] K;cbn;[apply Keep,Fresh|apply At;cbn in K;lia].
Qed.

Lemma wg_lookup_values : forall env ids vals,lookup_bindings env ids=Returned vals ->
  List.length vals=List.length ids /\ forall k,(k<List.length ids)%nat -> env (nth k ids 0%nat)=Some (nth k vals wb_default).
Proof.
  intros env ids;induction ids as [|id ids IH];intros vals L;cbn in L.
  - injection L as <-;split;[reflexivity|intros k K;cbn in K;lia].
  - destruct (env id) as [v|] eqn:E;[|discriminate].
    destruct (lookup_bindings env ids) as [tail|r| |r|r] eqn:T;cbn [bind_execution] in L;try discriminate.
    injection L as <-;destruct (IH tail eq_refl) as [Len At].
    split;[cbn;lia|intros [|k] K;cbn;[exact E|apply At;cbn in K;lia]].
Qed.

Lemma wg_lookup_known : forall env ids vals,(forall k,(k<List.length ids)%nat -> env (nth k ids 0%nat)=Some (nth k vals wb_default)) ->
  List.length vals=List.length ids -> lookup_bindings env ids=Returned vals.
Proof.
  intros env ids;induction ids as [|id ids IH];intros [|v vals] At Len;cbn in Len;try lia;cbn;[reflexivity|].
  pose proof (At 0%nat ltac:(cbn;lia)) as A0;cbn in A0;rewrite A0;cbn.
  rewrite (IH vals);[reflexivity| |lia].
  intros k K;exact (At (S k) ltac:(cbn;lia)).
Qed.

Lemma wg_yield_returned : forall fuel iw cfg context types ids env memory values final,
  eval_region_in_context fuel iw cfg context YieldExit types (RegionEnd YieldExit ids) env memory=Returned (values,final) ->
  lookup_bindings env ids=Returned values /\ final=memory.
Proof.
  intros fuel iw cfg context types ids env memory values final H.
  destruct fuel;cbn [eval_region_in_context] in H;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  cbn [exit_eqb] in H.
  destruct (lookup_bindings env ids) as [vs|r| |r|r] eqn:L;cbn [bind_execution] in H;
    unfold check_runtime_region_result,check_typed_region_result in H;cbn [bind_execution] in H;try discriminate.
  destruct (runtime_arguments_check iw types vs);[|discriminate].
  injection H as <- <-;split;reflexivity.
Qed.

Fixpoint wg_zfold (step:Z->list Z->list Z) (iv:Z) (count:nat) (accs:list Z) : list Z :=
  match count with O=>accs | S rest=>wg_zfold step (iv+1) rest (step iv accs) end.

Theorem wg_unit_fold : forall fuel iw types body upper (step:Z->list Z->list Z) memory iv seeds out final,
  (forall index accs returned next,iv<=index<upper ->
    body index (map wg_word accs) memory=Returned (returned,next) ->
    returned=map wg_word (step index accs) /\ next=memory) ->
  run_runtime_for fuel iw types body iv upper 1 (map wg_word seeds) memory=Returned (out,final) ->
  out=map wg_word (wg_zfold step iv (Z.to_nat (upper-iv)) seeds) /\ final=memory.
Proof.
  induction fuel as [|fuel IH];intros iw types body upper step memory iv seeds out final Body Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (iv<?upper) eqn:Active;[discriminate|].
    injection Run as <- <-;apply Z.ltb_ge in Active.
    replace (Z.to_nat (upper-iv)) with O by lia;split;reflexivity.
  - destruct (iv<?upper) eqn:Active.
    + apply Z.ltb_lt in Active.
      destruct (signed_index_rangeb iw (iv+1));[|discriminate].
      destruct (body iv (map wg_word seeds) memory) as [[returned next]|reason| |reason|reason] eqn:Iteration;
        cbn [check_typed_region_result bind_execution] in Run;try discriminate.
      destruct (runtime_arguments_check iw types returned);cbn [bind_execution] in Run;[|discriminate].
      destruct (Body iv seeds returned next ltac:(lia) Iteration) as [-> ->].
      destruct (IH iw types body upper step memory (iv+1) (step iv seeds) out final
        ltac:(intros;apply Body;[lia|assumption]) Run) as [Values Final].
      split;[|exact Final].
      replace (Z.to_nat (upper-iv)) with (S (Z.to_nat (upper-(iv+1)))) by lia.
      exact Values.
    + injection Run as <- <-;apply Z.ltb_ge in Active.
      replace (Z.to_nat (upper-iv)) with O by lia;split;reflexivity.
Qed.

Lemma wg_pairs4_nth : forall (A:Type) (f:nat*nat->A) (d:A) a b,(a<4)%nat -> (b<4)%nat ->
  nth (4*a+b) (map f wg_pairs4) d=f (a,b).
Proof. intros A f d a b Ha Hb;do 4 (destruct a as [|a];[do 4 (destruct b as [|b];[reflexivity|]);lia|]);lia. Qed.
Lemma wg_pairs4_in : forall p,In p wg_pairs4 -> (fst p<4)%nat /\ (snd p<4)%nat.
Proof. intros [a b] In;cbn in In;repeat (destruct In as [E|In];[injection E as <- <-;cbn;lia|]);destruct In. Qed.

(** The carries after [n] channels: every entry's FMA chain over the first [n] channels. *)
Definition wg_chains (V U:nat->nat->nat->Z) (n:nat) : list Z :=
  map (fun '(a,b)=>policy_fma_chain (fun ic=>V ic a b) (fun ic=>U ic a b) n) wg_pairs4.
Definition wg_carry_step (V U:nat->nat->nat->Z) (index:Z) (accs:list Z) : list Z :=
  map (fun '(a,b)=>policy_fma (V (Z.to_nat index) a b) (U (Z.to_nat index) a b) (nth (4*a+b) accs 0)) wg_pairs4.
Lemma wg_chains_fold : forall V U n k,
  wg_zfold (wg_carry_step V U) (Z.of_nat k) n (wg_chains V U k)=wg_chains V U (k+n).
Proof.
  intros V U n;induction n as [|n IH];intros k;cbn [wg_zfold];[rewrite Nat.add_0_r;reflexivity|].
  replace (Z.of_nat k+1) with (Z.of_nat (S k)) by lia.
  replace (k+S n)%nat with (S k+n)%nat by lia;rewrite <-IH;f_equal.
  unfold wg_carry_step,wg_chains;rewrite Nat2Z.id.
  apply map_ext_in;intros [a b] In;apply wg_pairs4_in in In;cbn in In.
  rewrite (wg_pairs4_nth _ (fun '(a,b)=>policy_fma_chain (fun ic=>V ic a b) (fun ic=>U ic a b) k)) by lia.
  reflexivity.
Qed.
Lemma wg_chains_zero : forall V U,wg_chains V U 0=repeat 0 16.
Proof. reflexivity. Qed.

Lemma wg_Y_ext : forall (M M':nat->nat->Z) p q,(forall a b,(a<4)%nat -> (b<4)%nat -> M a b=M' a b) -> wg_Y M p q=wg_Y M' p q.
Proof.
  intros M M' p q E;unfold wg_Y,wg_R.
  destruct p as [|p];destruct q as [|q];rewrite ?(E 0%nat 0%nat),?(E 0%nat 1%nat),?(E 0%nat 2%nat),?(E 0%nat 3%nat),
    ?(E 1%nat 0%nat),?(E 1%nat 1%nat),?(E 1%nat 2%nat),?(E 1%nat 3%nat),?(E 2%nat 0%nat),?(E 2%nat 1%nat),?(E 2%nat 2%nat),
    ?(E 2%nat 3%nat),?(E 3%nat 0%nat),?(E 3%nat 1%nat),?(E 3%nat 2%nat),?(E 3%nat 3%nat) by lia;reflexivity.
Qed.

(** ** The event *)
Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:wg_ids.
Variable s:wg_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:wg_source_facts syntax ids s.
Hypothesis Links:wg_link_facts syntax ids.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let OC:=Z.of_nat (wg_oc s).
Let IC:=Z.of_nat (wg_ic s).
Let H:=Z.of_nat (wg_height s).
Let W:=Z.of_nat (wg_width s).
Let PH:=Z.of_nat (wg_pad_h s).
Let PW:=Z.of_nat (wg_pad_w s).
Let OW:=Z.of_nat (wg_out_w s).
Let OP:=Z.of_nat (wg_out_plane s).
Let PL:=Z.of_nat (wg_plane s).
Let SHH:=Z.of_nat (wg_shift (wg_pad_h s) (wg_height s)).
Let SHW:=Z.of_nat (wg_shift (wg_pad_w s) (wg_width s)).
Let rowres:=wb_results (wf_row_prefix syntax).
Let prefixres:=wb_results (wf_column_prefix syntax).

(** The event's patch flags and offsets, from the column prefix. *)
Definition wg_h0 (j:Z) := j/OW/2*2.
Definition wg_w0 (j:Z) := j mod OW/2*2.
Definition wg_eflag j (m n:nat) :=
  Z.land (wg_inside PH (H+PH-1) (wg_h0 j+Z.of_nat m)) (wg_inside PW (W+PW-1) (wg_w0 j+Z.of_nat n)).
Definition wg_eoff j (m n:nat) := (wg_h0 j+Z.of_nat m+SHH) mod H*W+(wg_w0 j+Z.of_nat n+SHW) mod W.

Record wg_parent (env:runtime_environment) (base wbase obase j:Z) xview wview : Prop := {
  wp_const:forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<wg_bound -> env id=Some (wg_index v);
  wp_float:forall id raw,wg_root_float (wf_root syntax) id raw=true -> env id=Some (wg_word raw);
  wp_base:env (nth 2 rowres 0%nat)=Some (wg_index base);
  wp_wbase:env (nth 3 rowres 0%nat)=Some (wg_index wbase);
  wp_obase:env (nth 4 rowres 0%nat)=Some (wg_index obase);
  wp_j:env (wf_column syntax)=Some (wg_index j);
  wp_x:env (wg_body_input ids 7)=Some (FloatingMemrefBinding Binary32 xview);
  wp_w:env (wg_body_input ids 8)=Some (FloatingMemrefBinding Binary32 wview)}.
Lemma wg_parent_keep : forall env env' base wbase obase j xview wview,
  wg_parent env base wbase obase j xview wview -> tc_keeps env env' -> wg_parent env' base wbase obase j xview wview.
Proof. intros env env' base wbase obase j xview wview [A B C D E F G I] K;constructor;intros;apply K;auto. Qed.

(** Shape ranges. *)
Record wg_ranges : Prop := {
  wr_shape:0<OC /\ 0<IC /\ 0<H /\ 0<W /\ PH<=2 /\ PW<=2 /\ PH<=H /\ PW<=W /\ 0<OW /\ 0<OP;
  wr_small:OC*9*IC+IC*PL+OP+H*W+OW+H+W+16<wg_bound}.
Hypothesis Ranges:wg_ranges.

Lemma wg_shift_range : 0<=SHH<H /\ 0<=SHW<W.
Proof using Facts Ranges.
  destruct Ranges as [[O [I [Hh [Ww [Ph [Pw [Ph2 [Pw2 _]]]]]]]] _].
  unfold SHH,SHW,wg_shift,H,W,PH,PW in *.
  destruct (Nat.eqb_spec (wg_pad_h s) 0);destruct (Nat.eqb_spec (wg_pad_w s) 0);lia.
Qed.

Lemma wg_prefix_run : forall env base wbase obase j xview wview fuel memory remaining local final,
  wg_parent env base wbase obase j xview wview -> 0<=j<OP ->
  eval_instruction_prefix fuel Index64 cfg context (wf_column_prefix syntax) env memory=Returned (remaining,(local,final)) ->
  final=memory /\ tc_keeps env local /\
  forall k,(k<90)%nat -> local (nth k prefixres 0%nat)=Some (nth k (wg_prefix_values j OW PH (H+PH-1) SHH H W PW (W+PW-1) SHW) wb_default).
Proof using Facts Links Context Ranges.
  intros env base wbase obase j xview wview fuel memory remaining local final Parent J Run.
  destruct Facts as [_ [PL0 [PW0 [PLen PE]]] _ _ _ _ _ _ _ CS _ _].
  pose proof (wg_constants_sound _ _ _ CS) as C.
  destruct Ranges as [[O [I [Hh [Ww [Ph [Pw [Ph2 [Pw2 [Ow Op]]]]]]]]] Small].
  pose proof wg_shift_range as [Sh Sw].
  assert (OPW:OW<=OP).
  { unfold OW,OP,wg_out_plane in *;rewrite Nat2Z.inj_mul.
    assert (1<=Z.of_nat (wg_out_h s)) by (rewrite Nat2Z.inj_mul in Op;nia);nia. }
  set (ins:=[wg_index j;wg_index OW;wg_index 0;wg_index 1;wg_index 2;wg_index 3;wg_index PH;wg_index (H+PH-1);
    wg_index SHH;wg_index H;wg_index W;wg_index PW;wg_index (W+PW-1);wg_index SHW;wg_index W]).
  assert (Inputs:forall k,(k<List.length (wgi_prefix ids))%nat ->
    env (nth k (wgi_prefix ids) 0%nat)=Some (nth k ins wb_default)).
  { rewrite PL0;unfold wg_prefix_program_inputs.
    assert (CI:forall id (v:nat),wg_constantb (wf_root syntax) id v=true -> Z.of_nat v<wg_bound -> env id=Some (wg_index (Z.of_nat v)))
      by (intros id v E B;apply (wp_const _ _ _ _ _ _ _ Parent);[exact E|lia]).
    destruct C.
    pose proof (wl_prefix0 _ _ Links) as L0.
    unfold wg_prefix_input in *.
    intros k K;unfold ins;do 15 (destruct k as [|k];[cbn [nth];
      first [rewrite L0;exact (wp_j _ _ _ _ _ _ _ Parent)
            |match goal with E:wg_constantb _ (nth ?p (wgi_prefix ids) 0%nat) ?v=true |- env (nth ?p (wgi_prefix ids) 0%nat)=_=>
               rewrite (CI _ _ E);[f_equal;unfold H,W,PH,PW,OW,SHH,SHW;try lia;f_equal;try lia;rewrite Nat2Z.inj_sub by lia;lia|
                 unfold H,W,PH,PW,OW,SHH,SHW in *;rewrite ?Nat2Z.inj_sub,?Nat2Z.inj_add by lia;lia] end
            |match goal with |- ?g=>idtac "FAILCASE" g end;fail 1]|]).
    lia. }
  destruct (wb_execution cfg context Context (wgi_prefix ids) ins prefixres ltac:(rewrite PL0;reflexivity) wg_prefix_program
    (wf_column_prefix syntax) fuel env memory remaining local final ltac:(rewrite PL0;exact PW0)
    ltac:(symmetry;exact PLen) PE Inputs Run) as [Final [Keep [Values _]]].
  split;[exact Final|split;[exact Keep|]].
  intros k K;rewrite (Values k ltac:(unfold prefixres;rewrite PLen;cbn;lia)).
  f_equal;f_equal.
  unfold ins;apply wg_prefix_eval;unfold wg_bound in *;lia.
Qed.
Lemma wg_nth_window : forall (l:list nat) a i,(i<16)%nat -> nth i (firstn 16 (skipn a l)) 0%nat=nth (a+i) l 0%nat.
Proof. intros l a i I;rewrite nth_firstn;destruct (Nat.ltb_spec i 16);[apply nth_skipn|lia]. Qed.

Definition wg_V_of memory xview base j (ic:nat) a b :=
  wg_V (wg_body_d cfg context memory xview (Z.of_nat ic) PL base (wg_eflag j) (wg_eoff j)) a b.
Definition wg_U_of memory wview wbase (ic:nat) a b := wg_U (wg_body_g cfg context memory wview (Z.of_nat ic) (OC*9) wbase) a b.

Lemma wg_body_run : forall env base wbase obase j xview wview index accs fuel memory types returned next,
  wg_parent env base wbase obase j xview wview ->
  (forall k,(k<90)%nat -> env (nth k prefixres 0%nat)=Some (nth k (wg_prefix_values j OW PH (H+PH-1) SHH H W PW (W+PW-1) SHW) wb_default)) ->
  env (wf_induction syntax)=Some (wg_index index) ->
  List.length accs=16%nat -> (forall k,(k<16)%nat -> env (nth k (wf_arguments syntax) 0%nat)=Some (wg_word (nth k accs 0))) ->
  0<=index<IC -> 0<=j<OP -> 0<=base -> base+IC*PL+8<wg_bound -> 0<=wbase -> wbase+IC*(OC*9)+8<wg_bound ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,next) ->
  returned=map wg_word (wg_carry_step (wg_V_of memory xview base j) (wg_U_of memory wview wbase) index accs) /\ next=memory.
Proof using Facts Links Context Ranges.
  intros env base wbase obase j xview wview index accs fuel memory types returned next Parent Hpre Hind Lacc Hacc
    I J B0r Br W0r Wr Run.
  destruct Facts as [_ _ [BL0 [BW0 [BLen BE]]] _ _ _ _ _ _ CS _ _].
  pose proof (wg_constants_sound _ _ _ CS) as CF.
  destruct Ranges as [[O [Ic [Hh [Ww [Ph [Pw [Ph2 [Pw2 [Ow Op]]]]]]]]] Small].
  unfold wf_fold_region in Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [remaining [local [state [Block End]]]].
  set (flag:=wg_eflag j);set (off:=wg_eoff j);set (acc:=fun a b=>nth (4*a+b) accs 0).
  set (ins:=wg_body_inputs xview wview index PL base (OC*9) wbase acc flag off).
  assert (CI:forall id (v:nat),wg_constantb (wf_root syntax) id v=true -> Z.of_nat v<wg_bound -> env id=Some (wg_index (Z.of_nat v)))
    by (intros id v E Bd;apply (wp_const _ _ _ _ _ _ _ Parent);[exact E|lia]).
  pose proof (wl_body0 _ _ Links) as B0;pose proof (wl_body2 _ _ Links) as B2;pose proof (wl_body4 _ _ Links) as B4.
  unfold wg_body_input in B0,B2,B4.
  assert (Eacc:forall i,(i<16)%nat -> nth (18+i) (wgi_body ids) 0%nat=nth i (wf_arguments syntax) 0%nat).
  { intros i Iv;rewrite <-(wl_accs _ _ Links);symmetry;exact (wg_nth_window _ 18 i Iv). }
  assert (EaccK:forall k i,k=(18+i)%nat -> (i<16)%nat -> nth k (wgi_body ids) 0%nat=nth i (wf_arguments syntax) 0%nat).
  { intros k i -> Iv;apply Eacc;exact Iv. }
  assert (Eins:forall i,(i<16)%nat -> nth (34+i) (wgi_body ids) 0%nat=nth (nth i wg_prefix_inside_positions 0%nat) prefixres 0%nat).
  { intros i Iv;rewrite <-(wg_nth_window _ 34 i Iv),(wl_ins _ _ Links).
    rewrite (nth_indep _ _ (nth 0 prefixres 0%nat)) by (rewrite length_map;cbn;lia).
    rewrite (map_nth (fun k=>nth k prefixres 0%nat));reflexivity. }
  assert (EinsK:forall k i,k=(34+i)%nat -> (i<16)%nat -> nth k (wgi_body ids) 0%nat=nth (nth i wg_prefix_inside_positions 0%nat) prefixres 0%nat).
  { intros k i -> Iv;apply Eins;exact Iv. }
  assert (Eoff:forall i,(i<16)%nat -> nth (50+i) (wgi_body ids) 0%nat=nth (nth i wg_prefix_offset_positions 0%nat) prefixres 0%nat).
  { intros i Iv;rewrite <-(wg_nth_window _ 50 i Iv),(wl_offs _ _ Links).
    rewrite (nth_indep _ _ (nth 0 prefixres 0%nat)) by (rewrite length_map;cbn;lia).
    rewrite (map_nth (fun k=>nth k prefixres 0%nat));reflexivity. }
  assert (EoffK:forall k i,k=(50+i)%nat -> (i<16)%nat -> nth k (wgi_body ids) 0%nat=nth (nth i wg_prefix_offset_positions 0%nat) prefixres 0%nat).
  { intros k i -> Iv;apply Eoff;exact Iv. }
  assert (Inputs:forall k,(k<List.length (wgi_body ids))%nat -> env (nth k (wgi_body ids) 0%nat)=Some (nth k ins wb_default)).
  { rewrite BL0;unfold wg_body_program_inputs.
    destruct CF;unfold wg_body_input in *;unfold ins,wg_body_inputs.
    intros k K.
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite B0;exact Hind|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc18 ltac:(unfold PL,IC in *;nia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite B2;exact (wp_base _ _ _ _ _ _ _ Parent)|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (CI _ _ wc19 ltac:(unfold OC in *;nia));f_equal;unfold OC;rewrite Nat2Z.inj_mul;reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite B4;exact (wp_wbase _ _ _ _ _ _ _ Parent)|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (wp_float _ _ _ _ _ _ _ Parent _ _ wc20)|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (wp_float _ _ _ _ _ _ _ Parent _ _ wc21)|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (wp_x _ _ _ _ _ _ _ Parent)|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (wp_w _ _ _ _ _ _ _ Parent)|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc22 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc23 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc24 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc25 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc26 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc27 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc28 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc29 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ wc30 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 18%nat 0%nat eq_refl ltac:(lia));rewrite (Hacc 0%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 19%nat 1%nat eq_refl ltac:(lia));rewrite (Hacc 1%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 20%nat 2%nat eq_refl ltac:(lia));rewrite (Hacc 2%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 21%nat 3%nat eq_refl ltac:(lia));rewrite (Hacc 3%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 22%nat 4%nat eq_refl ltac:(lia));rewrite (Hacc 4%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 23%nat 5%nat eq_refl ltac:(lia));rewrite (Hacc 5%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 24%nat 6%nat eq_refl ltac:(lia));rewrite (Hacc 6%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 25%nat 7%nat eq_refl ltac:(lia));rewrite (Hacc 7%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 26%nat 8%nat eq_refl ltac:(lia));rewrite (Hacc 8%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 27%nat 9%nat eq_refl ltac:(lia));rewrite (Hacc 9%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 28%nat 10%nat eq_refl ltac:(lia));rewrite (Hacc 10%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 29%nat 11%nat eq_refl ltac:(lia));rewrite (Hacc 11%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 30%nat 12%nat eq_refl ltac:(lia));rewrite (Hacc 12%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 31%nat 13%nat eq_refl ltac:(lia));rewrite (Hacc 13%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 32%nat 14%nat eq_refl ltac:(lia));rewrite (Hacc 14%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EaccK 33%nat 15%nat eq_refl ltac:(lia));rewrite (Hacc 15%nat ltac:(lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 34%nat 0%nat eq_refl ltac:(lia));rewrite (Hpre (nth 0%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 35%nat 1%nat eq_refl ltac:(lia));rewrite (Hpre (nth 1%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 36%nat 2%nat eq_refl ltac:(lia));rewrite (Hpre (nth 2%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 37%nat 3%nat eq_refl ltac:(lia));rewrite (Hpre (nth 3%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 38%nat 4%nat eq_refl ltac:(lia));rewrite (Hpre (nth 4%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 39%nat 5%nat eq_refl ltac:(lia));rewrite (Hpre (nth 5%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 40%nat 6%nat eq_refl ltac:(lia));rewrite (Hpre (nth 6%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 41%nat 7%nat eq_refl ltac:(lia));rewrite (Hpre (nth 7%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 42%nat 8%nat eq_refl ltac:(lia));rewrite (Hpre (nth 8%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 43%nat 9%nat eq_refl ltac:(lia));rewrite (Hpre (nth 9%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 44%nat 10%nat eq_refl ltac:(lia));rewrite (Hpre (nth 10%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 45%nat 11%nat eq_refl ltac:(lia));rewrite (Hpre (nth 11%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 46%nat 12%nat eq_refl ltac:(lia));rewrite (Hpre (nth 12%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 47%nat 13%nat eq_refl ltac:(lia));rewrite (Hpre (nth 13%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 48%nat 14%nat eq_refl ltac:(lia));rewrite (Hpre (nth 14%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EinsK 49%nat 15%nat eq_refl ltac:(lia));rewrite (Hpre (nth 15%nat wg_prefix_inside_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 50%nat 0%nat eq_refl ltac:(lia));rewrite (Hpre (nth 0%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 51%nat 1%nat eq_refl ltac:(lia));rewrite (Hpre (nth 1%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 52%nat 2%nat eq_refl ltac:(lia));rewrite (Hpre (nth 2%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 53%nat 3%nat eq_refl ltac:(lia));rewrite (Hpre (nth 3%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 54%nat 4%nat eq_refl ltac:(lia));rewrite (Hpre (nth 4%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 55%nat 5%nat eq_refl ltac:(lia));rewrite (Hpre (nth 5%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 56%nat 6%nat eq_refl ltac:(lia));rewrite (Hpre (nth 6%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 57%nat 7%nat eq_refl ltac:(lia));rewrite (Hpre (nth 7%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 58%nat 8%nat eq_refl ltac:(lia));rewrite (Hpre (nth 8%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 59%nat 9%nat eq_refl ltac:(lia));rewrite (Hpre (nth 9%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 60%nat 10%nat eq_refl ltac:(lia));rewrite (Hpre (nth 10%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 61%nat 11%nat eq_refl ltac:(lia));rewrite (Hpre (nth 11%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 62%nat 12%nat eq_refl ltac:(lia));rewrite (Hpre (nth 12%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 63%nat 13%nat eq_refl ltac:(lia));rewrite (Hpre (nth 13%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 64%nat 14%nat eq_refl ltac:(lia));rewrite (Hpre (nth 14%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EoffK 65%nat 15%nat eq_refl ltac:(lia));rewrite (Hpre (nth 15%nat wg_prefix_offset_positions 0%nat) ltac:(cbn;lia));reflexivity|].
    lia.
  }
  destruct (wb_execution cfg context Context (wgi_body ids) ins (wb_results (wf_body syntax)) ltac:(rewrite BL0;reflexivity)
    wg_body_program (wf_body syntax) fuel env memory _ local state ltac:(rewrite BL0;exact BW0)
    ltac:(symmetry;exact BLen) BE Inputs Block) as [Final [Keep [Values _]]].
  subst state.
  destruct (wg_yield_returned _ _ _ _ _ _ _ _ _ _ End) as [Yields ->].
  split;[|reflexivity].
  rewrite (wl_yields _ _ Links) in Yields.
  destruct (wg_lookup_values _ _ _ Yields) as [LenR AtR].
  rewrite length_map in LenR;cbn in LenR.
  assert (Eval:wb_eval cfg context memory ins wg_body_program=
    wg_body_values cfg context memory xview wview index PL base (OC*9) wbase acc flag off).
  { unfold ins;apply wg_body_eval.
    assert (PLe:PL=H*W) by (unfold PL,H,W,wg_plane;apply Nat2Z.inj_mul).
      assert (IP:index*PL<=(IC-1)*PL) by (apply Z.mul_le_mono_nonneg_r;[unfold PL;lia|lia]).
      assert (IO:index*(OC*9)<=(IC-1)*(OC*9)) by (apply Z.mul_le_mono_nonneg_r;[unfold OC;lia|lia]).
      assert (Off:forall m n,0<=off m n<PL).
      { intros m n;unfold off,wg_eoff;rewrite PLe.
        pose proof (Z.mod_pos_bound (wg_h0 j+Z.of_nat m+SHH) H Hh) as M1.
        pose proof (Z.mod_pos_bound (wg_w0 j+Z.of_nat n+SHW) W Ww) as M2.
        nia. }
      assert (0<=index*PL) by (apply Z.mul_nonneg_nonneg;unfold PL;lia).
      assert (0<=index*(OC*9)) by (apply Z.mul_nonneg_nonneg;unfold OC;lia).
      split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|split;[nia|split;[nia|]]]]]]]].
      intros m n _ _;pose proof (Off m n);nia. }
  rewrite Eval in Values.
  apply (nth_ext _ _ wb_default wb_default);[rewrite LenR,length_map;reflexivity|].
  intros k K;rewrite LenR in K.
  pose proof (AtR k ltac:(rewrite length_map;cbn;lia)) as A.
  rewrite (nth_indep _ _ (nth 0 (wb_results (wf_body syntax)) 0%nat)) in A by (rewrite length_map;cbn;lia).
  rewrite (map_nth (fun k=>nth k (wb_results (wf_body syntax)) 0%nat)) in A.
  rewrite Values in A by (rewrite BLen;destruct k as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]]]]];cbn;lia).
  injection A as A;rewrite <-A.
  assert (Ix:Z.of_nat (Z.to_nat index)=index) by lia.
  unfold wg_carry_step,wg_V_of,wg_U_of;rewrite Ix.
  do 16 (destruct k as [|k];[reflexivity|]);lia.
Qed.

Definition wg_event_M memory xview wview base wbase j a b :=
  policy_fma_chain (fun ic=>wg_V_of memory xview base j ic a b) (fun ic=>wg_U_of memory wview wbase ic a b) (wg_ic s).
Definition wg_event_word memory xview wview base wbase j :=
  wg_Y (wg_event_M memory xview wview base wbase j) (Z.to_nat (j/OW mod 2)) (Z.to_nat (j mod OW mod 2)).

Theorem wg_event_store : forall parent fuel memory after base wbase obase j xview wview oview,
  wg_parent parent base wbase obase j xview wview ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=j<OP -> 0<=base -> base+IC*PL+8<wg_bound -> 0<=wbase -> wbase+IC*(OC*9)+8<wg_bound -> 0<=obase -> obase+OP<wg_bound ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32 (wg_event_word memory xview wview base wbase j))).
Proof using Facts Links Context Ranges.
  intros parent fuel memory after base wbase obase j xview wview oview Parent Hout Element Offset Strides J B0 Bb W0 Wb O0 Ob Run.
  pose proof Facts as FactsCopy.
  destruct FactsCopy as [_ _ _ [TL0 [TW0 [TLen TE]]] _ Args Res Init Types CS _ _].
  pose proof (wg_constants_sound _ _ _ CS) as CF.
  pose proof Ranges as [[O [Ic [Hh [Ww [Ph [Pw [Ph2 [Pw2 [Ow Op]]]]]]]]] Small].
  assert (ICb:IC<wg_bound) by (clear -Small O Ic;unfold wg_bound in *;nia).
  assert (ICr:0<=IC<scalar_half Index64 Index)
    by (change (scalar_half Index64 Index) with 9223372036854775808;unfold wg_bound in *;lia).
  assert (CI:forall env id (v:nat),wg_parent env base wbase obase j xview wview ->
    wg_constantb (wf_root syntax) id v=true -> Z.of_nat v<wg_bound -> env id=Some (wg_index (Z.of_nat v)))
    by (intros env id v P E Bd;apply (wp_const _ _ _ _ _ _ _ P);[exact E|lia]).
  (* the column prefix *)
  unfold wf_column_region in Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [env1 [st1 [Prefix Rest]]]];clear Run.
  destruct (wg_prefix_run _ _ _ _ _ _ _ _ _ _ _ _ Parent J Prefix) as [-> [K1 Pre]].
  pose proof (wg_parent_keep _ _ _ _ _ _ _ _ Parent K1) as P1.
  (* the fold *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Rest) as [f2 [env2 [st2 [_ [Fold After]]]]];clear Rest.
  unfold wf_fold_instruction in Fold.
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IC _ _
    (CI _ _ 0%nat P1 (wc35 _ _ _ CF) ltac:(unfold wg_bound;lia))
    (CI _ _ (wg_ic s) P1 (wc33 _ _ _ CF) ltac:(exact ICb))
    (CI _ _ 1%nat P1 (wc36 _ _ _ CF) ltac:(unfold wg_bound;lia))
    ICr Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  assert (Seeds:values=map wg_word (repeat 0 16)).
  { destruct (wg_lookup_values _ _ _ Initial) as [LenV AtV].
    pose proof (wc37 _ _ _ CF) as Zs;rewrite forallb_forall in Zs.
    apply (nth_ext _ _ wb_default wb_default);[rewrite LenV,length_map,repeat_length,Init;reflexivity|].
    intros k K;rewrite LenV,Init in K.
    assert (Z0:env1 (nth k (wf_initial syntax) 0%nat)=Some (wg_word 0)).
    { apply (wp_float _ _ _ _ _ _ _ P1);apply Zs,nth_In;rewrite Init;exact K. }
    rewrite (AtV k ltac:(rewrite Init;exact K)) in Z0;injection Z0 as ->.
    rewrite (nth_indep _ _ (wg_word 0)) by (rewrite length_map,repeat_length;exact K).
    rewrite map_nth,nth_repeat;reflexivity. }
  subst values.
  set (V:=wg_V_of memory xview base j);set (U:=wg_U_of memory wview wbase).
  eapply (wg_unit_fold _ _ _ _ IC (wg_carry_step V U) memory 0 (repeat 0 16) out st2) in Loop as [Out St2].
  2:{ intros index accs returned next Iv Body.
    destruct (bind_runtime_values env1 (wf_induction syntax::wf_arguments syntax)
      (ScalarBinding (make_bits Index64 Index index)::map wg_word accs)) as [env3|r| |r|r] eqn:Bind;
      cbn [bind_execution] in Body;try discriminate.
    destruct (wg_bind_values _ _ _ _ Bind) as [LenB [K3 At3]].
    cbn [List.length] in LenB;rewrite length_map,Args in LenB.
    pose proof (At3 0%nat ltac:(cbn;lia)) as Hind;cbn [nth] in Hind.
    unfold make_bits in Hind;rewrite normalize_bits_small in Hind
      by (rewrite wg_modulus;unfold wg_bound in *;lia).
    refine (wg_body_run env3 base wbase obase j xview wview index accs _ memory _ returned next
      (wg_parent_keep _ _ _ _ _ _ _ _ P1 K3) _ Hind ltac:(lia) _ Iv J B0 Bb W0 Wb Body).
    - intros k K;apply K3,Pre,K.
    - intros k K;pose proof (At3 (S k) ltac:(cbn;rewrite Args;lia)) as A;cbn [nth] in A;rewrite A.
      rewrite (nth_indep _ _ (wg_word 0)) by (rewrite length_map;lia);rewrite map_nth;reflexivity. }
  subst st2;rewrite Z.sub_0_r in Out.
  pose proof (wg_chains_fold V U (Z.to_nat IC) 0) as Fch;rewrite wg_chains_zero in Fch;cbn [Nat.add Z.of_nat] in Fch.
  rewrite Fch in Out.
  subst out.
  destruct (wg_bind_values _ _ _ _ Results) as [LenRes [K2 At2]].
  pose proof (wg_parent_keep _ _ _ _ _ _ _ _ P1 K2) as P2.
  (* the tail *)
  unfold wf_after_fold in After.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After) as [f3 [env4 [st4 [TailRun Store]]]];clear After.
  set (chains:=wg_chains V U (Z.to_nat IC)).
  set (M:=fun a b=>nth (4*a+b) chains 0).
  set (tins:=wg_tail_inputs M (j/OW) (j mod OW) obase j).
  destruct CF.
  pose proof (wl_ms _ _ Links) as Ems;pose proof (wl_oh _ _ Links) as T16;pose proof (wl_ow _ _ Links) as T17;
  pose proof (wl_obase _ _ Links) as T20;pose proof (wl_pos _ _ Links) as T21.
  unfold wg_tail_input in *.
  assert (EmsK:forall k,(k<16)%nat -> nth k (wgi_tail ids) 0%nat=nth k (wf_results syntax) 0%nat).
  { intros k K;rewrite <-Ems,nth_firstn;destruct (Nat.ltb_spec k 16);[reflexivity|lia]. }
  assert (LenOut:List.length (wf_results syntax)=16%nat) by exact Res.
  assert (TInputs:forall k,(k<List.length (wgi_tail ids))%nat -> env2 (nth k (wgi_tail ids) 0%nat)=Some (nth k tins wb_default)).
  { rewrite TL0;unfold wg_tail_program_inputs,tins,wg_tail_inputs,M,chains.
    intros k K.
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 0%nat ltac:(lia));rewrite (At2 0%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 1%nat ltac:(lia));rewrite (At2 1%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 2%nat ltac:(lia));rewrite (At2 2%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 3%nat ltac:(lia));rewrite (At2 3%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 4%nat ltac:(lia));rewrite (At2 4%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 5%nat ltac:(lia));rewrite (At2 5%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 6%nat ltac:(lia));rewrite (At2 6%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 7%nat ltac:(lia));rewrite (At2 7%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 8%nat ltac:(lia));rewrite (At2 8%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 9%nat ltac:(lia));rewrite (At2 9%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 10%nat ltac:(lia));rewrite (At2 10%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 11%nat ltac:(lia));rewrite (At2 11%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 12%nat ltac:(lia));rewrite (At2 12%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 13%nat ltac:(lia));rewrite (At2 13%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 14%nat ltac:(lia));rewrite (At2 14%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite (EmsK 15%nat ltac:(lia));rewrite (At2 15%nat ltac:(rewrite LenOut;lia));reflexivity|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite T16;exact (K2 _ _ (Pre 1%nat ltac:(lia)))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite T17;exact (K2 _ _ (Pre 0%nat ltac:(lia)))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ 2%nat P2 wc31 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];exact (CI _ _ 0%nat P2 wc32 ltac:(unfold wg_bound;lia))|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite T20;exact (wp_obase _ _ _ _ _ _ _ P2)|].
    destruct k as [|k];[cbn [nth app map wg_pairs4 flat_map seq];rewrite T21;exact (wp_j _ _ _ _ _ _ _ P2)|].
    lia.

  }
  destruct (wb_execution cfg context Context (wgi_tail ids) tins (wb_results (wf_tail syntax)) ltac:(rewrite TL0;reflexivity)
    wg_tail_program (wf_tail syntax) f2 env2 memory _ env4 st4 ltac:(rewrite TL0;exact TW0)
    ltac:(symmetry;exact TLen) TE TInputs TailRun) as [-> [K4 [TValues _]]].
  assert (JO:0<=j/OW<wg_bound) by (split;[apply Z.div_pos;lia|apply Z.le_lt_trans with j;[apply Z.div_le_upper_bound;nia|lia]]).
  assert (JM:0<=j mod OW<wg_bound) by (pose proof (Z.mod_pos_bound j OW Ow);lia).
  unfold tins in TValues;rewrite (wg_tail_eval cfg context memory M (j/OW) (j mod OW) obase j JO JM O0 ltac:(lia) ltac:(lia)) in TValues.
  assert (N30:nth 30 (wg_tail_values M (j/OW) (j mod OW) obase j) wb_default=
    wg_word (wg_tail_pick (wg_eqz (j/OW mod 2)) (wg_tail_pick (wg_eqz (j mod OW mod 2)) (wg_Y M 0 0) (wg_Y M 0 1))
      (wg_tail_pick (wg_eqz (j mod OW mod 2)) (wg_Y M 1 0) (wg_Y M 1 1)))) by reflexivity.
  assert (N31:nth 31 (wg_tail_values M (j/OW) (j mod OW) obase j) wb_default=wg_index (obase+j)) by reflexivity.
  pose proof (TValues 30%nat ltac:(rewrite TLen;cbn;lia)) as V30;rewrite N30 in V30.
  pose proof (TValues 31%nat ltac:(rewrite TLen;cbn;lia)) as V31;rewrite N31 in V31.
  pose proof (wl_value _ _ Links) as WV;pose proof (wl_index _ _ Links) as WI.
  unfold wg_tail_value_position,wg_tail_index_position in WV,WI.
  rewrite <-WV in V30;rewrite <-WI in V31.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f4 [e4 [m4 [_ [I End]]]]];clear Store.
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
  unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite (K4 _ _ (K2 _ _ (K1 _ _ Hout))) in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite V30 in I;cbn [bind_execution] in I.
  cbn [lookup_scalars] in I;rewrite V31 in I;cbn [bind_execution] in I.
  unfold wg_word,wg_index in I;cbn [bind_execution] in I.
  match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|r| |r|r] eqn:Written end;
    cbn [bind_execution] in I;try discriminate.
  injection I as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]].
  injection Binding as <-.
  assert (Word:wg_event_word memory xview wview base wbase j=
    wg_tail_pick (wg_eqz (j/OW mod 2)) (wg_tail_pick (wg_eqz (j mod OW mod 2)) (wg_Y M 0 0) (wg_Y M 0 1))
      (wg_tail_pick (wg_eqz (j mod OW mod 2)) (wg_Y M 1 0) (wg_Y M 1 1))).
  { rewrite wg_tail_pick_value by lia.
    unfold wg_event_word;apply wg_Y_ext;intros a b A Bb'.
    unfold M,chains,wg_chains;rewrite (wg_pairs4_nth _ (fun '(a,b)=>policy_fma_chain (fun ic=>V ic a b) (fun ic=>U ic a b) (Z.to_nat IC))) by lia.
    unfold wg_event_M,IC;rewrite Nat2Z.id;reflexivity. }
  exists allocation;split;[exact Present|rewrite Final,Word;reflexivity].
Qed.

End Event.
