(** * The cell iteration of the RNN layer source, LSTM form (M10).

    One iteration of the cell loop for the cell (d, b, j): it loads every
    gate's gh word (from [gh]) and gx word, the c word (from [cn]), runs each
    gate body and stores the activation in place into [gh], runs the cell
    body, and stores h' into [out] and [hs] and c' into [cn]. All loads come
    before all stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate RnnSourcePhases RnnSourceCell.
Import ListNotations.
Open Scope Z_scope.

(** ** Bindings and lists *)

(** [rs_bind] agrees with any environment that binds every input to its
    word (no distinctness needed: equal ids carry equal words). *)
Lemma rs_bind_fold : forall inputs env start id,
  (forall x w,In (x,w) inputs -> env x=Some (rs_word_binding w)) ->
  fold_left (fun e entry=>rs_update e (fst entry) (rs_word_binding (snd entry))) inputs start id=
  if existsb (Nat.eqb id) (map fst inputs) then env id else start id.
Proof.
  induction inputs as [|[x w] rest IH];intros env start id Bound;[reflexivity|].
  cbn [fold_left fst snd map existsb].
  rewrite (IH env) by (intros;apply Bound;right;assumption).
  destruct (existsb (Nat.eqb id) (map fst rest));[rewrite Bool.orb_true_r;reflexivity|rewrite Bool.orb_false_r].
  unfold rs_update;destruct (Nat.eqb id x) eqn:E;[|reflexivity].
  apply Nat.eqb_eq in E;subst;symmetry;apply Bound;left;reflexivity.
Qed.
Lemma rs_bind_agree' : forall inputs env,(forall x w,In (x,w) inputs -> env x=Some (rs_word_binding w)) ->
  forall id,In id (map fst inputs) -> env id=rs_bind inputs id.
Proof.
  intros inputs env Bound id Member;unfold rs_bind;rewrite (rs_bind_fold _ env) by exact Bound.
  replace (existsb (Nat.eqb id) (map fst inputs)) with true;[reflexivity|].
  symmetry;apply existsb_exists;exists id;split;[exact Member|apply Nat.eqb_refl].
Qed.

(** [rs_body_run], also keeping every earlier binding. *)
Theorem rs_body_run_keep : forall cfg context body scope rest fuel expected types env memory result penv,
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context expected types (rs_prepend body rest) env memory=Returned result ->
  rs_closed scope body=true -> (forall id,In id scope -> env id=penv id) ->
  exists fuel' local penv',rs_eval (config_hardware cfg) penv body=Some penv' /\
    (forall id,In id (map rs_result body++scope) -> local id=penv' id) /\ tc_keeps env local /\
    eval_region_in_context fuel' Index64 cfg context expected types rest local memory=Returned result.
Proof.
  intros cfg context body;induction body as [|instruction others IH];
    intros scope rest fuel expected types env memory result penv Context Run Closed Agree.
  - exists fuel,env,penv;split;[reflexivity|split;[exact Agree|split;[intros x b K;exact K|exact Run]]].
  - destruct instruction as [| | | | | | | | | |id op operands|];try discriminate.
    cbn [rs_closed] in Closed;apply Bool.andb_true_iff in Closed as [Scoped Closed].
    destruct result as [rv rm];cbn [rs_prepend] in Run;destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]].
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
    rewrite (rs_lookup_agree _ _ _ _ Scoped Agree) in L.
    pose proof (tc_keeps_fresh _ _ _ _ B) as K0.
    apply rs_update_bind in B;subst e.
    destruct (IH (id::scope) rest f expected types (rs_update env id v) memory (rv,rm) (rs_update penv id v) Context Run' Closed)
      as [f' [local [penv' [Eval [Agree' [Keep Run'']]]]]].
    { intros x [<-|Member];unfold rs_update;[rewrite Nat.eqb_refl;reflexivity|].
      destruct (Nat.eqb x id);[reflexivity|exact (Agree _ Member)]. }
    exists f',local,penv';split;[cbn [rs_eval];rewrite L,V;exact Eval|split].
    + intros x Member;apply Agree';cbn [map rs_result] in Member;apply in_app_or in Member as [[<-|M]|M];
        apply in_or_app;[right;left;reflexivity|left;exact M|right;right;exact M].
    + split;[exact (tc_keeps_trans _ _ _ K0 Keep)|exact Run''].
Qed.

(** A successful FP32 store reads a valid word binding. *)
Lemma rs_store_bound : forall cfg context fuel run view value index env memory local next descriptor,
  check_execution_context Index64 context=Returned tt ->
  eval_instruction_in_context Index64 cfg context fuel run (StoreInstruction view value [index]) env memory=Returned (local,next) ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) ->
  exists w,env value=Some (rs_word_binding w) /\ rs_valid w.
Proof.
  intros cfg context fuel run view value index env memory local next descriptor Context I View.
  destruct (env value) as [binding|] eqn:Value.
  - destruct (rs_store_word _ _ _ _ _ _ _ _ _ _ _ _ _ Context I View Value) as [w [-> V]];exists w;split;[reflexivity|exact V].
  - unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
    unfold lookup_runtime_view in I;rewrite View in I;cbn [bind_execution] in I.
    unfold lookup_binding in I;rewrite Value in I;cbn [bind_execution] in I;discriminate.
Qed.

Lemma store_word_other_allocation : forall memory id position bytes other,other<>id ->
  store_word memory id position bytes other=memory other.
Proof.
  intros memory id position bytes other Different;unfold store_word.
  destruct (memory id);[apply replace_allocation_other;exact Different|reflexivity].
Qed.

Lemma rk_skipn_nth : forall {A} (l:list A) k d,(k<length l)%nat -> skipn k l=nth k l d::skipn (S k) l.
Proof.
  intros A l;induction l as [|x l IH];intros [|k] d Lt;cbn in Lt|-*;try lia;[reflexivity|].
  apply IH;lia.
Qed.
Lemma rk_skipn_all : forall {A} (l:list A) k,(length l<=k)%nat -> skipn k l=[].
Proof. intros A l k Le;apply length_zero_iff_nil;rewrite length_skipn;lia. Qed.
Lemma rk_in_combine : forall {A B} (l:list A) (l':list B) x y,In (x,y) (combine l l') ->
  exists i,nth_error l i=Some x /\ nth_error l' i=Some y.
Proof.
  intros A B l;induction l as [|a l IH];intros [|b l'] x y Member;cbn in Member;try contradiction.
  destruct Member as [E|Member];[injection E as -> ->;exists 0%nat;split;reflexivity|].
  destruct (IH _ _ _ Member) as [i [L R]];exists (S i);split;assumption.
Qed.
Lemma rk_combine_in : forall {A B} (l:list A) (l':list B) i x y,nth_error l i=Some x -> nth_error l' i=Some y -> In (x,y) (combine l l').
Proof.
  intros A B l;induction l as [|a l IH];intros [|b l'] [|i] x y L R;cbn in L,R|-*;try discriminate.
  - injection L as ->;injection R as ->;left;reflexivity.
  - right;exact (IH _ _ _ _ L R).
Qed.
Lemma rk_map_fst_combine : forall {A B} (l:list A) (l':list B),(length l<=length l')%nat -> map fst (combine l l')=l.
Proof.
  intros A B l;induction l as [|a l IH];intros [|b l'] Le;cbn in Le|-*;try lia;try reflexivity.
  rewrite IH by lia;reflexivity.
Qed.
Lemma rk_wf_in : forall x l,tc_wf_inb x l=true -> In x l.
Proof. intros x l E;unfold tc_wf_inb in E;apply existsb_exists in E as [y [M E]];apply Nat.eqb_eq in E;subst;exact M. Qed.
Lemma rk_nth_seq_map : forall (f:nat->Z) n i,(i<n)%nat -> nth_error (map f (seq 0 n)) i=Some (f i).
Proof.
  intros f n i Lt;rewrite nth_error_map.
  replace (nth_error (seq 0 n) i) with (Some i);[reflexivity|].
  symmetry;rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq;exact Lt);rewrite seq_nth by exact Lt;reflexivity.
Qed.

(** Radix decoding. *)
Lemma rk_div_rad : forall a n x,(x<n)%nat -> ((a*n+x)/n=a)%nat.
Proof. intros a n x Lt;rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact Lt;lia. Qed.
Lemma rk_mod_rad : forall a n x,(x<n)%nat -> ((a*n+x) mod n=x)%nat.
Proof. intros a n x Lt;rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small,Lt. Qed.
Lemma rk_rad_inj : forall a a' n x x',(x<n)%nat -> (x'<n)%nat -> (a*n+x=a'*n+x')%nat -> a=a' /\ x=x'.
Proof.
  intros a a' n x x' L L' E;split.
  - pose proof (f_equal (fun z=>z/n)%nat E) as F;cbn beta in F;rewrite (rk_div_rad a n x L),(rk_div_rad a' n x' L') in F;exact F.
  - pose proof (f_equal (fun z=>z mod n)%nat E) as F;cbn beta in F;rewrite (rk_mod_rad a n x L),(rk_mod_rad a' n x' L') in F;exact F.
Qed.

Ltac rk_track B :=
  lazymatch type of B with bind_fresh ?env ?id ?v=Returned ?next=>
    try match goal with Kp:tc_keeps ?e0 env |- _=>
      let K:=fresh "Kp" in pose proof (tc_keeps_trans _ _ _ Kp (tc_keeps_fresh _ _ _ _ B)) as K;clear Kp end end.
Ltac rk_transport Keep :=
  lazymatch type of Keep with tc_keeps ?env ?env'=>
    repeat match goal with H:env ?x=Some ?b |- _=>apply Keep in H end;
    try match goal with Kp:tc_keeps ?e0 env |- _=>
      let K:=fresh "Kp" in pose proof (tc_keeps_trans _ _ _ Kp Keep) as K;clear Kp end end.

Ltac rk_istep Context dims Dims Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (ScalarInstruction _ (tc_index_op _) [?a;?b]) ?env _=Returned _ |- _=>
   match goal with Ha:env a=Some (ScalarBinding (Bits Index (Z.of_nat ?x))),Hb:env b=Some (ScalarBinding (Bits Index (Z.of_nat ?y))) |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ x y Context I Ha Hb ltac:(cbn;tauto) ltac:(intros;discriminate)
      ltac:(apply (rk_small dims Dims);cbn [rs_nat_value];lia)) as [B E];clear I;subst;cbn [rs_nat_value] in B;rk_track B;rs_keep B end end.

Section Lstm.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:rnn_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation T:=(rn_steps dims).
Local Notation NG:=(rn_gates dims).
Hypothesis Lstm:rt_lstm cell=true.
Hypothesis Dims:rt_dims_okb dims=true.
Hypothesis Cellb:rt_cellb ids dims cell=true.

Definition rk_consts (env:runtime_environment) := forall id v,In (id,v) (rt_constants ids dims) -> env id=rk_index v.
Lemma rk_consts_keep : forall env env',rk_consts env -> tc_keeps env env' -> rk_consts env'.
Proof. intros env env' C K id v M;apply K,C,M. Qed.
Lemma rk_const_in : forall x v,In (x,v) [(ri_zero ids,0%nat);(ri_one ids,1%nat);(ri_ks ids,rn_ks dims);(ri_slices ids,S);(ri_batch ids,B);
   (ri_hidden ids,H);(ri_rows ids,N);(ri_dirs ids,D);(ri_last ids,(T-1)%nat);(ri_cells ids,(D*B*H)%nat);(ri_parts ids,(D*S*N*B)%nat);
   (ri_reds ids,(D*N*B)%nat);(ri_snb ids,(S*N*B)%nat);(ri_nb ids,(N*B)%nat)] -> In (x,v) (rt_constants ids dims).
Proof. intros x v M;unfold rt_constants;apply in_or_app;left;exact M. Qed.

Definition rk_gates := combine (ri_gates ids) (rc_gates cell).
Definition rk_gi i := nth i (ri_gates ids) (Build_rnn_gate_ids 0 0 0 0 0 0 0).
Definition rk_gate i := nth i (rc_gates cell) rn_default_gate.
Definition rk_ghpos (d b j i:nat) := ((d*N+(i*H+j))*B+b)%nat.

Lemma rt_gx_okb_spec : forall entries,rt_gx_okb ids dims entries=true ->
  forall gate id,In (gate,id) entries -> (gate<NG)%nat /\ id=rgi_gx (rk_gi gate).
Proof.
  induction entries as [|[g x] rest IH];intros Ok gate id Member;[destruct Member|].
  cbn [rt_gx_okb] in Ok;repeat rewrite Bool.andb_true_iff in Ok;destruct Ok as [[Lt E] Rest].
  destruct Member as [Eq|Member];[injection Eq as -> ->|exact (IH Rest _ _ Member)].
  apply Nat.ltb_lt in Lt;apply Nat.eqb_eq in E;split;[exact Lt|exact E].
Qed.

Lemma rk_cell_check : length (ri_gates ids)=NG /\ length (rc_gates cell)=NG /\
  (forall i,(i<NG)%nat -> rt_gate_okb (rk_gi i) (rk_gate i)=true) /\
  rc_acts cell=map rg_out (rc_gates cell) /\
  (forall gate id,In (gate,id) (rc_gx cell) -> (gate<NG)%nat /\ id=rgi_gx (rk_gi gate)) /\
  (exists c,rc_c cell=Some c) /\ rc_h cell=None /\
  rs_closed (rt_cell_scope cell) (rc_body cell)=true /\
  In (rc_hout cell) (map rs_result (rc_body cell)) /\
  (exists c,rc_cout cell=Some c /\ In c (map rs_result (rc_body cell))).
Proof.
  pose proof Cellb as Ok;unfold rt_cellb in Ok;repeat rewrite Bool.andb_true_iff in Ok.
  destruct Ok as [[[[[[[[[[L1 L2] Gates] Acts] Gx] Cb] Hb] Closed] Hout] Cout] _].
  apply Nat.eqb_eq in L1,L2.
  assert (Some_c:exists c,rc_c cell=Some c).
  { rewrite Lstm in Cb;destruct (rc_c cell) as [c|];[exists c;reflexivity|discriminate]. }
  assert (None_h:rc_h cell=None) by (rewrite Lstm in Hb;destruct (rc_h cell);[discriminate|reflexivity]).
  split;[exact L1|split;[exact L2|split;[|split;[|split;[|split;[exact Some_c|split;[exact None_h|split;[exact Closed|split]]]]]]]].
  - intros i Lt;rewrite forallb_forall in Gates;apply (Gates (rk_gi i,rk_gate i)).
    unfold rk_gi,rk_gate;rewrite <-combine_nth by congruence;apply nth_In;rewrite length_combine;lia.
  - unfold tc_nat_listb in Acts;destruct (list_eq_dec Nat.eq_dec (rc_acts cell) (map rg_out (rc_gates cell)));[assumption|discriminate].
  - exact (rt_gx_okb_spec _ Gx).
  - exact (rk_wf_in _ _ Hout).
  - unfold rt_lstm in Lstm;destruct (rc_cout cell) as [c|];[|discriminate].
    exists c;split;[reflexivity|exact (rk_wf_in _ _ Cout)].
Qed.

Lemma rk_offset_in : forall k,(k<NG)%nat -> In (rgi_offset (rk_gi k),(k*H)%nat) (rt_constants ids dims).
Proof.
  intros k Lt;destruct rk_cell_check as [L1 _];unfold rt_constants;apply in_or_app;right.
  apply (rk_combine_in _ _ k);[apply map_nth_error;unfold rk_gi;apply nth_error_nth';lia|].
  rewrite nth_error_map;rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq;exact Lt);rewrite seq_nth by exact Lt;reflexivity.
Qed.
Lemma rk_gates_nth : forall k,(k<NG)%nat -> skipn k rk_gates=(rk_gi k,rk_gate k)::skipn (Datatypes.S k) rk_gates.
Proof.
  intros k Lt;destruct rk_cell_check as [L1 [L2 _]].
  rewrite (rk_skipn_nth _ _ (Build_rnn_gate_ids 0 0 0 0 0 0 0,rn_default_gate)) by (unfold rk_gates;rewrite length_combine;lia).
  unfold rk_gates at 1;rewrite combine_nth by congruence;reflexivity.
Qed.
Lemma rk_gates_end : skipn NG rk_gates=[].
Proof. destruct rk_cell_check as [L1 [L2 _]];apply rk_skipn_all;unfold rk_gates;rewrite length_combine;lia. Qed.

(** Index facts of a cell iteration. *)
Lemma rk_cell_facts : forall d b j t i,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> (t<T)%nat -> (i<NG)%nat ->
  (i*H+j<N /\ d*N+(i*H+j)<D*N /\ (d*N+(i*H+j))*B+b<D*N*B /\ ((t*B+b)*D+d)*N+(i*H+j)<T*B*D*N /\
   ((t*B+b)*D+d)*H+j<T*B*D*H /\ (d*B+b)*H+j<D*B*H /\ t*B+b<T*B /\ (t*B+b)*D+d<T*B*D /\
   D*N<=D*N*B /\ T*B*D<=T*B*D*N /\ T*B*D<=T*B*D*H /\ T*B<=T*B*D /\ d*N<=D*N /\ N<=D*N /\ T<=T*B)%nat.
Proof.
  intros d b j t i Hd Hb Hj Ht Hi;destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
  assert (A1:((i+1)*H<=NG*H)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A2:((d+1)*N<=D*N)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A3:((d*N+(i*H+j)+1)*B<=D*N*B)%nat) by (apply Nat.mul_le_mono_r;unfold rn_rows in *;lia).
  assert (A4:((t+1)*B<=T*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A5:((t*B+b+1)*D<=T*B*D)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A6:(((t*B+b)*D+d+1)*N<=T*B*D*N)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A7:(((t*B+b)*D+d+1)*H<=T*B*D*H)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A8:((d*B+b+1)*H<=D*B*H)%nat) by (apply Nat.mul_le_mono_r;
    assert ((d+1)*B<=D*B)%nat by (apply Nat.mul_le_mono_r;lia);lia).
  assert (A9:(D*N*1<=D*N*B)%nat) by (apply Nat.mul_le_mono_l;lia).
  assert (A10:(T*B*D*1<=T*B*D*N)%nat) by (apply Nat.mul_le_mono_l;lia).
  assert (A11:(T*B*D*1<=T*B*D*H)%nat) by (apply Nat.mul_le_mono_l;lia).
  assert (A12:(T*B*1<=T*B*D)%nat) by (apply Nat.mul_le_mono_l;lia).
  assert (A13:(d*N<=D*N)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A14:(1*N<=D*N)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A15:(T*1<=T*B)%nat) by (apply Nat.mul_le_mono_l;lia).
  unfold rn_rows in *;repeat split;lia.
Qed.

Lemma rk_ghpos_lt : forall d b j i,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> (i<NG)%nat -> (rk_ghpos d b j i<D*N*B)%nat.
Proof.
  intros d b j i Ld Lb Lj Li;destruct (rk_dims dims Dims) as [_ [_ [_ [_ [T0 _]]]]].
  destruct (rk_cell_facts d b j 0 i Ld Lb Lj T0 Li) as [_ [_ [F _]]];unfold rk_ghpos;exact F.
Qed.

Lemma rk_gate_loads : forall n k fuel env memory result rest (d b j t:nat) Vgh Vgx (ghw gxw:nat->Z),
  (n+k=NG)%nat -> rk_consts env ->
  env (ri_cj ids)=rk_index j -> env (ri_cdn ids)=rk_index (d*N) -> env (ri_cb ids)=rk_index b ->
  env (ri_cgxb ids)=rk_index (((t*B+b)*D+d)*N) ->
  env (ri_gh ids)=Some (FloatingMemrefBinding Binary32 Vgh) -> env (ri_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) ->
  rs_view cfg context ReadAccess memory Vgh (Z.of_nat (D*N*B)) -> rs_view cfg context ReadAccess memory Vgx (Z.of_nat (T*B*D*N)) ->
  (d<D)%nat -> (b<B)%nat -> (j<H)%nat -> (t<T)%nat ->
  (forall i,(i<NG)%nat -> word_at memory (view_allocation Vgh) (Z.of_nat (rk_ghpos d b j i)) (flat_store_bytes cfg (ghw i)) /\ rs_valid (ghw i)) ->
  (forall i,(i<NG)%nat -> word_at memory (view_allocation Vgx) (Z.of_nat (rn_gx_index dims t b d (i*H+j))) (flat_store_bytes cfg (gxw i)) /\ rs_valid (gxw i)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rs_prepend (concat (map (fun entry=>rt_gate_loads ids (fst entry) (snd entry)) (skipn k rk_gates))) rest) env memory=Returned result ->
  exists fuel' env',eval_region_in_context fuel' Index64 cfg context YieldExit [] rest env' memory=Returned result /\ tc_keeps env env' /\
    forall i,(k<=i<NG)%nat -> env' (rg_gh (rk_gate i))=Some (rs_word_binding (ghw i)) /\ env' (rgi_gx (rk_gi i))=Some (rs_word_binding (gxw i)) /\
      env' (rgi_x (rk_gi i))=rk_index (rk_ghpos d b j i).
Proof.
  induction n as [|n IH];intros k fuel env memory result rest d b j t Vgh Vgx ghw gxw Nk Consts Hj Hdn Hb Hgxb Hgh Hgx Rgh Rgx Ld Lb Lj Lt Wgh Wgx Run.
  - replace k with NG in Run by lia;rewrite rk_gates_end in Run;cbn [map concat rs_prepend] in Run.
    exists fuel,env;split;[exact Run|split;[intros x v K;exact K|intros i Li;lia]].
  - assert (Lk:(k<NG)%nat) by lia;destruct result as [rv rm].
    rewrite (rk_gates_nth k Lk) in Run;cbn [map concat fst snd] in Run;rewrite rs_prepend_app in Run.
    unfold rt_gate_loads in Run;cbn [rs_prepend] in Run;unfold rt_add,rt_mul in Run.
    destruct (rk_cell_facts d b j t k Ld Lb Lj Lt Lk) as [F1 [F2 [F3 [F4 [F5 [F6 [F7 [F8 [F9 [F10 [F11 [F12 [F13 [F14 F15]]]]]]]]]]]]]].
    pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
    pose proof (Consts _ _ (rk_offset_in k Lk)) as Hoff.
    pose proof (Consts _ _ (rk_const_in (ri_batch ids) B ltac:(cbn;tauto))) as Hbatch.
    assert (Kp:tc_keeps env env) by (intros x v K;exact K).
    unfold rk_index in *.
    do 4 rk_istep Context dims Dims Run.
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rk_ghpos d b j k)) (ghw k) I Rgh
      ltac:(unfold rk_ghpos;lia) ltac:(eassumption) ltac:(eassumption) (proj1 (Wgh k Lk)) (proj2 (Wgh k Lk))) as [Bl ->];clear I.
    rk_track Bl;rs_keep Bl.
    rk_istep Context dims Dims Run.
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rn_gx_index dims t b d (k*H+j))) (gxw k) I Rgx
      ltac:(unfold rn_gx_index;lia) ltac:(eassumption) ltac:(eassumption) (proj1 (Wgx k Lk)) (proj2 (Wgx k Lk))) as [Bl ->];clear I.
    rk_track Bl;rs_keep Bl.
    match goal with Kp:tc_keeps env ?cur |- _=>
      destruct (IH (Datatypes.S k) _ cur memory (rv,rm) rest d b j t Vgh Vgx ghw gxw ltac:(lia) (rk_consts_keep _ _ Consts Kp)
        ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
        Rgh Rgx Ld Lb Lj Lt Wgh Wgx Run) as [f' [env' [Run' [Keep Facts]]]];
      exists f',env';split;[exact Run'|split;[exact (tc_keeps_trans _ _ _ Kp Keep)|]] end.
    intros i Li;destruct (Nat.eq_dec i k) as [->|Ne];[|apply Facts;lia].
    split;[|split];apply Keep;eassumption.
Qed.

Lemma rk_gate_bodies : forall n k fuel env memory result rest (d b j:nat) Vgh m0 (ghw gxw:nat->Z),
  (n+k=NG)%nat ->
  env (ri_gh ids)=Some (FloatingMemrefBinding Binary32 Vgh) ->
  rs_view cfg context WriteAccess m0 Vgh (Z.of_nat (D*N*B)) -> memory_headers_equal m0 memory ->
  (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
  (forall i,(k<=i<NG)%nat -> env (rg_gh (rk_gate i))=Some (rs_word_binding (ghw i)) /\ env (rgi_gx (rk_gi i))=Some (rs_word_binding (gxw i)) /\
      env (rgi_x (rk_gi i))=rk_index (rk_ghpos d b j i)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rs_prepend (concat (map (fun entry=>rg_body (snd entry)++
    [StoreInstruction (ri_gh ids) (rg_out (snd entry)) [rgi_x (fst entry)]]) (skipn k rk_gates))) rest) env memory=Returned result ->
  exists fuel' env' m',eval_region_in_context fuel' Index64 cfg context YieldExit [] rest env' m'=Returned result /\ tc_keeps env env' /\
    memory_headers_equal memory m' /\ (forall a,a<>view_allocation Vgh -> m' a=memory a) /\
    (forall p bytes,(forall i,(k<=i<NG)%nat -> p<>Z.of_nat (rk_ghpos d b j i)) ->
      word_at memory (view_allocation Vgh) p bytes -> word_at m' (view_allocation Vgh) p bytes) /\
    forall i,(k<=i<NG)%nat -> env' (rg_out (rk_gate i))=Some (rs_word_binding (rn_gate_word (config_hardware cfg) (rk_gate i) (ghw i) (gxw i))).
Proof.
  induction n as [|n IH];intros k fuel env memory result rest d b j Vgh m0 ghw gxw Nk Hgh Rgh Hdr Ld Lb Lj Facts Run.
  - replace k with NG in Run by lia;rewrite rk_gates_end in Run;cbn [map concat rs_prepend] in Run.
    exists fuel,env,memory;split;[exact Run|split;[intros x v K;exact K|split;[intros a;reflexivity|split;[reflexivity|split;
      [intros p bytes _ W;exact W|intros i Li;lia]]]]].
  - assert (Lk:(k<NG)%nat) by lia;destruct result as [rv rm].
    destruct rk_cell_check as [L1 [L2 [Gates _]]].
    pose proof (Gates k Lk) as Ok;unfold rt_gate_okb in Ok;repeat rewrite Bool.andb_true_iff in Ok;destruct Ok as [[Closed Gx] Out].
    rewrite (rk_gates_nth k Lk) in Run;cbn [map concat fst snd] in Run;rewrite !rs_prepend_app in Run.
    destruct (Facts k (conj (Nat.le_refl k) Lk)) as [Fgh [Fgx Fx]].
    set (inputs:=rn_gate_inputs (rk_gate k) (ghw k) (gxw k)).
    assert (Bound:forall x w,In (x,w) inputs -> env x=Some (rs_word_binding w)).
    { intros x w M;unfold inputs,rn_gate_inputs in M;destruct M as [E|M];[injection E as <- <-;exact Fgh|].
      destruct (rg_gx (rk_gate k)) as [y|] eqn:Gy;cbn in M;[|contradiction].
      destruct M as [E|[]];injection E as <- <-;apply Nat.eqb_eq in Gx;subst y;exact Fgx. }
    assert (Scope:map fst inputs=rg_gh (rk_gate k)::match rg_gx (rk_gate k) with Some x=>[x] | None=>[] end)
      by (unfold inputs,rn_gate_inputs;destruct (rg_gx (rk_gate k));reflexivity).
    destruct (rs_body_run_keep _ _ _ _ _ _ _ _ _ _ _ (rs_bind inputs) Context Run Closed
      ltac:(intros id M;apply (rs_bind_agree' _ _ Bound);rewrite Scope;exact M)) as [f1 [e1 [pe1 [Eval [Agree [K1 Run1]]]]]].
    cbn [rs_prepend] in Run1;rs_head Run1.
    destruct (rs_store_bound _ _ _ _ _ _ _ _ _ _ _ _ Context I (K1 _ _ Hgh)) as [wv [Hv Vv]].
    destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rk_ghpos d b j k)) wv I (rs_view_headers _ _ _ _ _ _ _ Rgh Hdr)
      ltac:(pose proof (rk_ghpos_lt d b j k Ld Lb Lj Lk);lia) (K1 _ _ Hgh) (K1 _ _ Fx) Hv Vv) as [-> ->];clear I.
    assert (Word:rn_gate_word (config_hardware cfg) (rk_gate k) (ghw k) (gxw k)=wv).
    { unfold rn_gate_word,rs_body_word;fold inputs;rewrite Eval;unfold rs_word.
      rewrite <-(Agree (rg_out (rk_gate k))),Hv;[reflexivity|].
      apply rk_wf_in in Out;apply in_or_app;destruct Out as [E|M];[right;left;exact E|left;exact M]. }
    destruct (IH (Datatypes.S k) _ e1 _ (rv,rm) rest d b j Vgh m0 ghw gxw ltac:(lia) (K1 _ _ Hgh) Rgh
      (memory_headers_equal_trans' _ _ _ Hdr (store_word_headers _ _ _ _)) Ld Lb Lj
      ltac:(intros i Li;destruct (Facts i ltac:(lia)) as [A1 [A2 A3]];split;[apply K1,A1|split;[apply K1,A2|apply K1,A3]]) Run1)
      as [f' [env' [m' [Run' [Keep [Hdr' [Frame [Pres Outs]]]]]]]].
    exists f',env',m';split;[exact Run'|split;[exact (tc_keeps_trans _ _ _ K1 Keep)|split;[|split;[|split]]]].
    + exact (memory_headers_equal_trans' _ _ _ (store_word_headers _ _ _ _) Hdr').
    + intros a Ne;rewrite (Frame a Ne);apply store_word_other_allocation,Ne.
    + intros p bytes Apart W;apply Pres;[intros i Li;apply Apart;lia|].
      apply word_at_store_other;[exact (proj1 (store_bytes_shape cfg _))|right;apply Apart;lia|exact W].
    + intros i Li;destruct (Nat.eq_dec i k) as [->|Ne];[|apply Outs;lia].
      rewrite Word;apply Keep,Hv.
Qed.

(** One cell iteration (d, b, j) at step [g]. *)
Lemma rk_cell_body : forall fuel env memory vals final (d b j g:nat) Vgh Vgx Vout Vhs Vcn (ghw gxw:nat->Z) cw,
  rk_consts env ->
  env (ri_ce ids)=rk_index ((d*B+b)*H+j) -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
  env (ri_g ids)=rk_index g -> (g<T)%nat ->
  env (ri_gh ids)=Some (FloatingMemrefBinding Binary32 Vgh) -> env (ri_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) ->
  env (ri_out ids)=Some (FloatingMemrefBinding Binary32 Vout) -> env (ri_hs ids)=Some (FloatingMemrefBinding Binary32 Vhs) ->
  env (ri_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) ->
  rs_view cfg context ReadAccess memory Vgh (Z.of_nat (D*N*B)) -> rs_view cfg context WriteAccess memory Vgh (Z.of_nat (D*N*B)) ->
  rs_view cfg context ReadAccess memory Vgx (Z.of_nat (T*B*D*N)) -> rs_view cfg context WriteAccess memory Vout (Z.of_nat (T*B*D*H)) ->
  rs_view cfg context WriteAccess memory Vhs (Z.of_nat (D*B*H)) ->
  rs_view cfg context ReadAccess memory Vcn (Z.of_nat (D*B*H)) -> rs_view cfg context WriteAccess memory Vcn (Z.of_nat (D*B*H)) ->
  (forall i,(i<NG)%nat -> word_at memory (view_allocation Vgh) (Z.of_nat (rk_ghpos d b j i)) (flat_store_bytes cfg (ghw i)) /\ rs_valid (ghw i)) ->
  (forall i,(i<NG)%nat -> word_at memory (view_allocation Vgx) (Z.of_nat (rn_gx_index dims (rn_time dims d g) b d (i*H+j)))
    (flat_store_bytes cfg (gxw i)) /\ rs_valid (gxw i)) ->
  word_at memory (view_allocation Vcn) (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg cw) -> rs_valid cw ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rt_cell_body ids cell) env memory=Returned (vals,final) ->
  let acts:=map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate i) (ghw i) (gxw i)) (seq 0 NG) in
  let h':=rn_cell_h (config_hardware cfg) cell acts gxw cw 0 in
  let c':=rn_cell_c (config_hardware cfg) cell acts gxw cw 0 in
  rs_valid h' /\ rs_valid c' /\ exists m1,memory_headers_equal memory m1 /\ (forall a,a<>view_allocation Vgh -> m1 a=memory a) /\
    (forall p bytes,(forall i,(i<NG)%nat -> p<>Z.of_nat (rk_ghpos d b j i)) ->
      word_at memory (view_allocation Vgh) p bytes -> word_at m1 (view_allocation Vgh) p bytes) /\
    final=store_word (store_word (store_word m1 (view_allocation Vout) (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) (flat_store_bytes cfg h'))
      (view_allocation Vhs) (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg h')) (view_allocation Vcn) (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg c').
Proof.
  intros fuel env memory vals final d b j g Vgh Vgx Vout Vhs Vcn ghw gxw cw Consts He Ld Lb Lj Hg Lg Hgh Hgx Hvo Hhs Hcn
    Rgh Wgh' Rgx Wout Whs Rcn Wcn Wgh Wgx Wc Vc Run acts h' c'.
  destruct rk_cell_check as [L1 [L2 [Gates [Acts [GxOk [[cid Hc] [Hh [Closed [Hout_in [cout [Hcout Cout_in]]]]]]]]]]].
  destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (Lt:(rn_time dims d g<T)%nat) by (unfold rn_time;destruct (Nat.eqb d 0);lia).
  destruct (rk_cell_facts d b j (rn_time dims d g) 0 Ld Lb Lj Lt G0) as [F1 [F2 [F3 [F4 [F5 [F6 [F7 [F8 [F9 [F10 [F11 [F12 [F13 [F14 F15]]]]]]]]]]]]]].
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  assert (Small:Z.of_nat T<2^62) by (apply (rk_small dims Dims);lia).
  unfold rt_cell_body,rt_cell_straight in Run;rewrite !rs_prepend_app in Run.
  match type of Run with context[rs_prepend (rt_cell_index ids) ?r]=>set (REST:=r) in Run end.
  unfold rt_cell_index in Run;cbn [rs_prepend] in Run;unfold rt_rem,rt_div,rt_mul,rt_add in Run.
  pose proof (Consts _ _ (rk_const_in (ri_hidden ids) H ltac:(cbn;tauto))) as Khid.
  pose proof (Consts _ _ (rk_const_in (ri_batch ids) B ltac:(cbn;tauto))) as Kbat.
  pose proof (Consts _ _ (rk_const_in (ri_last ids) (T-1) ltac:(cbn;tauto))) as Klast.
  pose proof (Consts _ _ (rk_const_in (ri_zero ids) 0 ltac:(cbn;tauto))) as Kzero.
  pose proof (Consts _ _ (rk_const_in (ri_dirs ids) D ltac:(cbn;tauto))) as Kdirs.
  pose proof (Consts _ _ (rk_const_in (ri_rows ids) N ltac:(cbn;tauto))) as Krows.
  assert (Kp:tc_keeps env env) by (intros x v K;exact K).
  unfold rk_index in *.
  assert (X1:((d+1)*B<=D*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (X2:(D*B*1<=D*B*H)%nat) by (apply Nat.mul_le_mono_l;lia).
  pose proof (rk_mod_rad (d*B+b) H j Lj) as M1;pose proof (rk_div_rad (d*B+b) H j Lj) as M2.
  pose proof (rk_mod_rad d B b Lb) as M3;pose proof (rk_div_rad d B b Lb) as M4.
  rk_istep Context dims Dims Run;rewrite M1 in *.
  rk_istep Context dims Dims Run;rewrite M2 in *.
  rk_istep Context dims Dims Run;rewrite M3 in *.
  rk_istep Context dims Dims Run;rewrite M4 in *.
  destruct (rk_time cfg context Context ids dims _ _ _ _ _ _ g d ltac:(eassumption) ltac:(eassumption) Lg ltac:(eassumption)
    ltac:(eassumption) Small Run) as [fT [eT [Run1 [Keep1 Ht]]]];clear Run;rename Run1 into Run.
  match type of Keep1 with forall x v,?e x=Some v -> _=>change (tc_keeps e eT) in Keep1 end.
  rk_transport Keep1.
  do 8 rk_istep Context dims Dims Run.
  subst REST.
  change (combine (ri_gates ids) (rc_gates cell)) with (skipn 0 rk_gates) in Run.
  match goal with Kp:tc_keeps env ?cur |- _=>
    destruct (rk_gate_loads NG 0%nat _ cur memory _ _ d b j (rn_time dims d g) Vgh Vgx ghw gxw ltac:(lia) (rk_consts_keep _ _ Consts Kp)
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      Rgh Rgx Ld Lb Lj Lt Wgh Wgx Run) as [fL [eL [Run2 [KLd LF]]]] end.
  clear Run;rename Run2 into Run;rk_transport KLd.
  rewrite Hc,Hh,Hcout in Run;cbn [rs_opt_load rs_prepend] in Run.
  rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat ((d*B+b)*H+j)) cw I Rcn
    ltac:(lia) ltac:(eassumption) ltac:(eassumption) Wc Vc) as [Bl ->];clear I.
  pose proof (tc_keeps_fresh _ _ _ _ Bl) as KCl;pose proof (tc_fresh _ _ _ _ Bl) as Fc.
  rk_track Bl;rs_keep Bl.
  change (combine (ri_gates ids) (rc_gates cell)) with (skipn 0 rk_gates) in Run.
  match goal with Kp:tc_keeps env ?cur |- _=>
    destruct (rk_gate_bodies NG 0%nat _ cur memory _ _ d b j Vgh memory ghw gxw ltac:(lia) ltac:(eassumption) Wgh' (fun _=>eq_refl) Ld Lb Lj
      ltac:(intros i Li;destruct (LF i Li) as [A1 [A2 A3]];split;[apply KCl,A1|split;[apply KCl,A2|apply KCl,A3]]) Run)
      as [fG [eG [mG [Run4 [KGb [Hdr4 [Frame4 [Pres4 Outs4]]]]]]]] end.
  clear Run;rename Run4 into Run;pose proof (KGb _ _ Fc) as Fc4;rk_transport KGb.
  set (inputs:=rn_cell_inputs cell acts gxw cw 0).
  assert (Bound:forall x w,In (x,w) inputs -> eG x=Some (rs_word_binding w)).
  { intros x w M;unfold inputs,rn_cell_inputs in M;rewrite Hc,Hh in M;cbn [rs_opt] in M.
    apply in_app_or in M as [M|M].
    - destruct (rk_in_combine _ _ _ _ M) as [i [Ei Ew]].
      rewrite Acts,nth_error_map in Ei.
      destruct (nth_error (rc_gates cell) i) as [gate|] eqn:Gi;cbn in Ei;[injection Ei as <-|discriminate].
      assert (Li:(i<NG)%nat) by (rewrite <-L2;apply nth_error_Some;congruence).
      unfold acts in Ew;rewrite rk_nth_seq_map in Ew by exact Li;injection Ew as <-.
      replace gate with (rk_gate i) by (unfold rk_gate;apply nth_error_nth,Gi).
      exact (Outs4 i ltac:(lia)).
    - apply in_app_or in M as [M|M].
      + apply in_map_iff in M as [[gate id] [E M]];cbn in E;injection E as <- <-.
        destruct (GxOk _ _ M) as [Lgate ->].
        apply KGb,KCl;exact (proj1 (proj2 (LF gate ltac:(lia)))).
      + cbn in M;destruct M as [E|[]];injection E as <- <-;exact Fc4. }
  assert (Scope:map fst inputs=rt_cell_scope cell).
  { unfold inputs,rn_cell_inputs,rt_cell_scope;rewrite Hc,Hh;cbn [rs_opt].
    rewrite !map_app,rk_map_fst_combine,map_map;[reflexivity|].
    unfold acts;rewrite Acts,!length_map,length_seq;lia. }
  destruct (rs_body_run_keep _ _ _ _ _ _ _ _ _ _ _ (rs_bind inputs) Context Run Closed
    ltac:(intros id M;apply (rs_bind_agree' _ _ Bound);rewrite Scope;exact M)) as [fC [eC [pC [Eval [Agree [KCb Run5]]]]]].
  clear Run;rename Run5 into Run;rk_transport KCb.
  assert (Hh':h'=match pC (rc_hout cell) with Some (FloatingBinding (FloatBits Binary32 w))=>w | _=>0 end).
  { unfold h',rn_cell_h,rs_body_word;fold inputs;rewrite Eval;reflexivity. }
  assert (Hc':c'=match pC cout with Some (FloatingBinding (FloatBits Binary32 w))=>w | _=>0 end).
  { unfold c',rn_cell_c;rewrite Hcout;unfold rs_body_word;fold inputs;rewrite Eval;reflexivity. }
  rewrite <-(Agree (rc_hout cell)) in Hh' by (apply in_or_app;left;exact Hout_in).
  rewrite <-(Agree cout) in Hc' by (apply in_or_app;left;exact Cout_in).
  rs_head Run.
  destruct (rs_store_bound _ _ _ _ _ _ _ _ _ _ _ _ Context I ltac:(eassumption)) as [wh [Hwh Vwh]].
  rewrite Hwh in Hh';cbn in Hh'.
  destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) wh I
    (rs_view_headers _ _ _ _ _ _ _ Wout Hdr4) ltac:(unfold rn_out_index;lia) ltac:(eassumption) ltac:(eassumption) Hwh Vwh) as [-> ->];clear I.
  rs_head Run.
  destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat ((d*B+b)*H+j)) wh I
    (rs_view_headers _ _ _ _ _ _ _ Whs (memory_headers_equal_trans' _ _ _ Hdr4 (store_word_headers _ _ _ _))) ltac:(lia)
    ltac:(eassumption) ltac:(eassumption) Hwh Vwh) as [-> ->];clear I.
  rs_head Run.
  destruct (rs_store_bound _ _ _ _ _ _ _ _ _ _ _ _ Context I ltac:(eassumption)) as [wc [Hwc Vwc]].
  rewrite Hwc in Hc';cbn in Hc'.
  destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat ((d*B+b)*H+j)) wc I
    (rs_view_headers _ _ _ _ _ _ _ Wcn (memory_headers_equal_trans' _ _ _ (memory_headers_equal_trans' _ _ _ Hdr4 (store_word_headers _ _ _ _))
      (store_word_headers _ _ _ _))) ltac:(lia) ltac:(eassumption) ltac:(eassumption) Hwc Vwc) as [-> ->];clear I.
  rewrite (rs_yield_unit _ _ _ _ _ _ _ Context Run).
  rewrite Hh',Hc';split;[exact Vwh|split;[exact Vwc|]].
  exists mG;split;[exact Hdr4|split;[exact Frame4|split;[|reflexivity]]].
  intros p bytes Apart W;apply Pres4;[intros i Li;apply Apart;lia|exact W].
Qed.

End Lstm.
