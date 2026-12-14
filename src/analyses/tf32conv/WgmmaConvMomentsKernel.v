(** Complete-memory semantics of the fused conv + fragment moments source (#988, moments part;
    analyses/tf32conv/WgmmaConvMomentsRecipe.v).

    The source owns a conv row [r] and a slot [j]. It folds the 64 candidates [q] of the global half-tile
    [H = r/OC*OP/64 + j]: each candidate stores the conv word of row [r] at position [q mod OP], and the select keeps
    the carries for a candidate outside image [r/OC]. The slot then stores its two carries at
    [ybase + 2*(r*slots + j)] and the next word.

    Every store of the run writes, at its address [i], the word [wcmm_word i] of the caller snapshot (the conv
    reads the input and weight views and the lane reads the anchor view, all apart from the output), so the final
    output cells are the snapshot's cells with every written address replaced by its word. The written addresses
    are exactly the [y] addresses of the active rows and the pair addresses of the active rows' slots
    ([wcmm_outputs]): a [y] address of row [r] is the candidate of the slot whose fragment holds its position (the
    fragments cover the plane, WgmmaFoldFragments.wmf_cover), and a candidate outside the image writes a [y] address
    of the same row. The pair words are the restated fragment folds ([WgmmaFoldFragments.wmf_fold]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured StructuredIR Structured FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence
  Tf32ConvContraction.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory SubgroupContractInputs
  I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch
  WarpFoldKernelBytes WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration
  Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvBody Tf32ConvEvent Tf32ConvKernel
  Tf32ConvTermFold Tf32ConvInterleaveEvent Tf32ConvShape WgmmaConvFoldRecipe WgmmaConvFoldEvent WgmmaConvMomentsRecipe.
From Kcert.Analyses.numerics Require Import WgmmaFoldOrders WgmmaFoldFragments.
Import ListNotations.
Open Scope Z_scope.

(** ** Cells written by consistent stores *)
(** With four-byte payloads, a list of written outputs determines the cells pointwise by its members only. *)
Lemma wcmm_cells_point (payload:nat->list Z) outs cells a :
  (forall o,List.length (payload o)=4%nat) ->
  warp_fold_reference_cells payload outs cells a =
  if (0<=?a) && existsb (Nat.eqb (Z.to_nat (a/4))) outs then nth_error (payload (Z.to_nat (a/4))) (Z.to_nat (a mod 4))
  else cells a.
Proof.
  intros Length. induction outs as [|o older IH];cbn [warp_fold_reference_cells existsb].
  - rewrite Bool.andb_false_r;reflexivity.
  - unfold write_bytes. rewrite Length. change (Z.of_nat 4) with 4.
    destruct ((4*Z.of_nat o<=?a) && (a<?4*Z.of_nat o+4)) eqn:In.
    + apply andb_true_iff in In as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
      assert (D:a/4=Z.of_nat o) by (symmetry;apply Z.div_unique with (r:=a-4*Z.of_nat o);lia).
      assert (M:a mod 4=a-4*Z.of_nat o) by (symmetry;apply Z.mod_unique with (q:=Z.of_nat o);lia).
      rewrite D,M,Nat2Z.id,Nat.eqb_refl. cbn [orb]. rewrite (proj2 (Z.leb_le 0 a) ltac:(lia)). reflexivity.
    + rewrite IH. destruct (0<=?a) eqn:A;cbn [andb];[|reflexivity].
      apply Z.leb_le in A. destruct (Nat.eqb_spec (Z.to_nat (a/4)) o) as [E|E];[|reflexivity].
      exfalso. apply andb_false_iff in In as [Lo|Hi];[apply Z.leb_gt in Lo|apply Z.ltb_ge in Hi];
        pose proof (Z.div_mod a 4 ltac:(lia));pose proof (Z.mod_pos_bound a 4 ltac:(lia));
        assert (Z.of_nat o=a/4) by (rewrite <-E,Z2Nat.id by (apply Z.div_pos;lia);reflexivity);lia.
Qed.

Lemma wcmm_cells_members (payload:nat->list Z) first second cells a :
  (forall o,List.length (payload o)=4%nat) -> (forall o,In o first <-> In o second) ->
  warp_fold_reference_cells payload first cells a=warp_fold_reference_cells payload second cells a.
Proof.
  intros Length Same. rewrite !wcmm_cells_point by exact Length.
  replace (existsb (Nat.eqb (Z.to_nat (a/4))) first) with (existsb (Nat.eqb (Z.to_nat (a/4))) second);[reflexivity|].
  destruct (existsb (Nat.eqb (Z.to_nat (a/4))) second) eqn:S;symmetry.
  - apply existsb_exists in S as [o [M E]]. apply Nat.eqb_eq in E;subst o. apply existsb_exists.
    exists (Z.to_nat (a/4));split;[apply Same,M|apply Nat.eqb_refl].
  - apply Bool.not_true_iff_false. intros F. apply existsb_exists in F as [o [M E]]. apply Nat.eqb_eq in E;subst o.
    apply Same in M. assert (T:existsb (Nat.eqb (Z.to_nat (a/4))) second=true)
      by (apply existsb_exists;exists (Z.to_nat (a/4));split;[exact M|apply Nat.eqb_refl]). congruence.
Qed.

Lemma wcmm_cells_ext (payload:nat->list Z) outs first second :
  (forall a,first a=second a) -> forall a,
  warp_fold_reference_cells payload outs first a=warp_fold_reference_cells payload outs second a.
Proof.
  intros Same. induction outs as [|o older IH];intros a;cbn [warp_fold_reference_cells];[apply Same|].
  apply warp_fold_write_cells_equiv;exact IH.
Qed.

(** The output allocation of [after] is that of [before] with [outs] written; every other allocation is kept. *)
Definition wcmm_writes out (payload:nat->list Z) outs (before after:byte_memory) :=
  exists alloc,before out=Some alloc /\
    (exists last,after out=Some last /\ allocation_header last=allocation_header alloc /\
      forall a,allocation_cells last a=warp_fold_reference_cells payload outs (allocation_cells alloc) a) /\
    forall other,other<>out -> after other=before other.

Lemma wcmm_writes_nil out payload memory alloc : memory out=Some alloc -> wcmm_writes out payload [] memory memory.
Proof. intros P. exists alloc;split;[exact P|split;[exists alloc;auto|auto]]. Qed.

Lemma wcmm_writes_trans out payload first second m1 m2 m3 :
  wcmm_writes out payload first m1 m2 -> wcmm_writes out payload second m2 m3 ->
  wcmm_writes out payload (second++first) m1 m3.
Proof.
  intros [a1 [P1 [[l1 [L1 [H1 C1]]] F1]]] [a2 [P2 [[l2 [L2 [H2 C2]]] F2]]].
  rewrite L1 in P2;injection P2 as <-. exists a1;split;[exact P1|split].
  - exists l2;split;[exact L2|split;[congruence|]]. intros a. rewrite C2,wf_reference_cells_append.
    apply wcmm_cells_ext;exact C1.
  - intros other D. rewrite F2,F1 by exact D;reflexivity.
Qed.

Lemma wcmm_writes_store out (payload:nat->list Z) memory alloc idx after :
  memory out=Some alloc ->
  after=subgroup_output_memory memory out alloc (write_bytes (allocation_cells alloc) (4*Z.of_nat idx) (payload idx)) ->
  wcmm_writes out payload [idx] memory after.
Proof.
  intros P ->. exists alloc;split;[exact P|split].
  - exists (with_cells alloc (write_bytes (allocation_cells alloc) (4*Z.of_nat idx) (payload idx))).
    unfold subgroup_output_memory;rewrite replace_allocation_same. split;[reflexivity|split;reflexivity].
  - intros other D;unfold subgroup_output_memory;apply replace_allocation_other,D.
Qed.

Lemma wcmm_writes_equiv out (payload:nat->list Z) outs before after alloc target :
  (forall o,List.length (payload o)=4%nat) -> before out=Some alloc ->
  wcmm_writes out payload outs before after -> (forall o,In o outs <-> In o target) ->
  byte_memory_equiv after (subgroup_output_memory before out alloc
    (warp_fold_reference_cells payload target (allocation_cells alloc))).
Proof.
  intros Length P [a [P' [[last [L [H C]]] F]]] Same. rewrite P in P';injection P' as <-.
  intros id. unfold subgroup_output_memory. destruct (Nat.eq_dec id out) as [->|D].
  - rewrite L,replace_allocation_same. split;[exact H|]. intros a. cbn [allocation_cells with_cells].
    rewrite C. apply wcmm_cells_members;assumption.
  - rewrite F,replace_allocation_other by exact D. destruct (before id);[apply allocation_equiv_refl|exact I].
Qed.

Lemma wcmm_writes_frame out payload outs before after other :
  wcmm_writes out payload outs before after -> other<>out -> after other=before other.
Proof. intros [a [_ [_ F]]] D;apply F,D. Qed.

(** ** A loop with carries and a memory invariant *)
Lemma wcmm_run_for (P:Z->byte_memory->Prop) (V:Z->list runtime_binding) fuel iw types body iv upper memory values
    final :
  iv<=upper ->
  (forall i r m m',iv<=i<upper -> P i m -> body i (V i) m=Returned (r,m') -> r=V (i+1) /\ P (i+1) m') ->
  P iv memory ->
  run_runtime_for fuel iw types body iv upper 1 (V iv) memory=Returned (values,final) ->
  values=V upper /\ P upper final.
Proof.
  revert iv memory. induction fuel as [|fuel IH];intros iv memory Le Step Start Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (iv<?upper) eqn:A;[discriminate|]. apply Z.ltb_ge in A. injection Run as <- <-.
    replace upper with iv by lia. split;[reflexivity|exact Start].
  - destruct (iv<?upper) eqn:A.
    + apply Z.ltb_lt in A. destruct (signed_index_rangeb iw (iv+1));[|discriminate].
      destruct (body iv (V iv) memory) as [[r m']|reason| |reason|reason] eqn:Iteration;
        cbn [check_typed_region_result bind_execution] in Run;try discriminate.
      destruct (runtime_arguments_check iw types r);cbn [bind_execution] in Run;[|discriminate].
      destruct (Step iv r memory m' ltac:(lia) Start Iteration) as [-> Next].
      apply (IH (iv+1) m');[lia| |exact Next|exact Run].
      intros i r' m m'' I. apply Step. lia.
    + apply Z.ltb_ge in A. injection Run as <- <-. replace upper with iv by lia. split;[reflexivity|exact Start].
Qed.

(** ** The selected fold of the candidates is the fragment fold *)
Lemma wcmm_fold_filter {A} (f:A->nat->A) (keep:nat->bool) start n acc :
  fold_left (fun a k=>if keep k then f a k else a) (seq start n) acc=fold_left f (filter keep (seq start n)) acc.
Proof.
  revert start acc. induction n as [|n IH];intros start acc;[reflexivity|].
  cbn [seq fold_left filter]. destruct (keep start);cbn [fold_left];apply IH.
Qed.

Lemma wcmm_filter_interval lo hi start n :
  filter (fun k=>Nat.leb lo k && Nat.ltb k hi) (seq start n)=seq (Nat.max lo start) (Nat.min hi (start+n)-Nat.max lo start).
Proof.
  revert start. induction n as [|n IH];intros start.
  - cbn [seq filter]. replace (Nat.min hi (start+0)-Nat.max lo start)%nat with 0%nat by lia. reflexivity.
  - cbn [seq filter]. rewrite IH. destruct (Nat.leb lo start && Nat.ltb start hi) eqn:K.
    + apply andb_true_iff in K as [L H]. apply Nat.leb_le in L. apply Nat.ltb_lt in H.
      replace (Nat.max lo start) with start by lia. replace (Nat.max lo (S start)) with (S start) by lia.
      replace (Nat.min hi (start+S n)-start)%nat with (S (Nat.min hi (S start+n)-S start)) by lia. reflexivity.
    + apply andb_false_iff in K as [L|H];[apply Nat.leb_gt in L|apply Nat.ltb_ge in H].
      * replace (Nat.max lo start) with lo by lia. replace (Nat.max lo (S start)) with lo by lia.
        replace (start+S n)%nat with (S start+n)%nat by lia. reflexivity.
      * replace (Nat.min hi (S start+n)-Nat.max lo (S start))%nat with 0%nat by lia.
        replace (Nat.min hi (start+S n)-Nat.max lo start)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma wcmm_fold_ext_in {A} (f g:A->nat->A) l acc :
  (forall a k,In k l -> f a k=g a k) -> fold_left f l acc=fold_left g l acc.
Proof.
  revert acc. induction l as [|k l IH];intros acc Same;[reflexivity|]. cbn [fold_left].
  rewrite Same by (left;reflexivity). apply IH. intros a k' M. apply Same. right;exact M.
Qed.

Lemma wcmm_fold_offset {A} (f:A->nat->A) d e start n acc : (e<=start+d)%nat ->
  fold_left (fun a k=>f a (d+k-e)%nat) (seq start n) acc=fold_left f (seq (start+d-e) n) acc.
Proof.
  revert start acc. induction n as [|n IH];intros start acc Le;[reflexivity|].
  cbn [seq fold_left]. rewrite IH by lia. replace (d+start-e)%nat with (start+d-e)%nat by lia.
  replace (S start+d-e)%nat with (S (start+d-e)) by lia. reflexivity.
Qed.

(** The candidate step: the moment step of the candidate's word when it lies in the image, else the carry. *)
Definition wcmm_cand_step anchor (z:nat->Z) (h image plane:nat) (acc:wfold_pair) (k:nat) :=
  if Nat.leb image (64*h+k) && Nat.ltb (64*h+k) (image+plane) then wfold_moment_step anchor acc (z (64*h+k-image)%nat)
  else acc.
Definition wcmm_cands anchor z h image plane n := fold_left (wcmm_cand_step anchor z h image plane) (seq 0 n) wfold_zero.

Theorem wcmm_cands_fragment anchor (z:nat->Z) plane b j :
  let h:=(wmf_first plane b+j)%nat in
  wcmm_cands anchor z h (b*plane) plane 64=wmf_fold anchor z (wmf_frag plane b j).
Proof.
  intros h. unfold wcmm_cands,wmf_fold,wmf_frag,wmf_lo,wmf_hi. fold h.
  rewrite (Nat.mul_succ_l b plane). set (image:=(b*plane)%nat).
  set (lo:=(image-64*h)%nat). set (hi:=(image+plane-64*h)%nat).
  set (F:=fun acc p=>wfold_moment_step anchor acc (z p)).
  transitivity (fold_left (fun a k=>if Nat.leb lo k && Nat.ltb k hi then (fun a k=>F a (64*h+k-image)%nat) a k else a)
    (seq 0 64) wfold_zero).
  { apply wcmm_fold_ext_in. intros a k _. unfold wcmm_cand_step.
    replace (Nat.leb image (64*h+k) && Nat.ltb (64*h+k) (image+plane)) with (Nat.leb lo k && Nat.ltb k hi);[reflexivity|].
    unfold lo,hi. destruct (Nat.leb_spec (image-64*h) k), (Nat.ltb_spec k (image+plane-64*h)),
      (Nat.leb_spec image (64*h+k)), (Nat.ltb_spec (64*h+k) (image+plane));cbn [andb];lia. }
  rewrite wcmm_fold_filter,wcmm_filter_interval. rewrite Nat.add_0_l.
  rewrite (wcmm_fold_offset F (64*h) image) by (unfold lo;lia).
  f_equal. f_equal;unfold lo,hi;lia.
Qed.

(** ** Instruction steps *)
Lemma wcmm_pure_index context instr result opcode a b x y env local :
  check_execution_context Index64 context=Returned tt ->
  tc_erase instr=ScalarInstruction result (tc_index_op opcode) [a;b] -> In opcode [Add;Mul;DivU;RemU] ->
  env a=Some (ScalarBinding (Bits Index x)) -> env b=Some (ScalarBinding (Bits Index y)) ->
  0<=tc_binary_value opcode x y<scalar_half Index64 Index ->
  eval_pure_instruction Index64 context instr env=Returned local ->
  local result=Some (ScalarBinding (Bits Index (tc_binary_value opcode x y))) /\ tc_keeps env local.
Proof.
  intros Context Erase Allowed X Y Range Run.
  destruct (tc_erase_scalar_inv _ _ _ _ Erase) as [op [-> [Op Ty]]].
  destruct (tc_pure_scalar _ _ _ _ _ _ Context Run) as [vs [v [Args [Val Bind]]]].
  cbn [lookup_scalars] in Args; rewrite X,Y in Args; injection Args as <-.
  apply (tc_eval_binary _ _ opcode) in Val; [|exact Op|cbn in Allowed|-*;tauto].
  rewrite Ty in Val. cbn [tc_index_op tc_op scalar_result] in Val. rewrite tc_index_value in Val by exact Range.
  subst v. split;[eapply tc_fresh|eapply tc_keeps_fresh];eassumption.
Qed.

Lemma wcmm_uge_value actual x y v :
  scalar_instruction actual=Compare UGe -> scalar_result actual=Integer W1 ->
  eval_scalar Index64 actual [Bits Index x;Bits Index y]=Returned v -> v=crop_bit (y <=? x).
Proof.
  intros Op Ty V. apply (tc_eval_compare _ _ UGe) in V; [|exact Op].
  rewrite Ty in V; cbn [compare_bits] in V. destruct (y <=? x); exact V.
Qed.

Lemma wcmm_bool_step cfg context fuel env memory types values final i rest id op a b x y result :
  check_execution_context Index64 context=Returned tt ->
  tc_erase i=ScalarInstruction id op [a;b] ->
  (forall actual v, scalar_instruction actual=scalar_instruction op -> scalar_result actual=scalar_result op ->
    eval_scalar Index64 actual [x;y]=Returned v -> v=crop_bit result) ->
  env a=Some (ScalarBinding x) -> env b=Some (ScalarBinding y) ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (RegionDo i rest) env memory=Returned (values,final) ->
  exists f next, tc_keeps env next /\ next id=Some (ScalarBinding (crop_bit result)) /\
    eval_region_in_context f Index64 cfg context YieldExit types rest next memory=Returned (values,final).
Proof.
  intros C E Op A B Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [next [m [_ [I R]]]]].
  destruct i; try discriminate. cbn [tc_erase] in E. injection E as Id EO Args; subst.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ C I) as [vs [v [L [V [Bind ->]]]]].
  cbn [lookup_scalars] in L; rewrite A,B in L; cbn [bind_execution] in L; injection L as <-.
  specialize (Op operation v eq_refl eq_refl V). subst v.
  exists f,next; split; [exact (tc_keeps_fresh _ _ _ _ Bind) | split; [exact (tc_fresh _ _ _ _ Bind) | exact R]].
Qed.

Lemma wcmm_bind_three env first second third a b c next :
  bind_runtime_values env [first;second;third] [a;b;c]=Returned next ->
  next first=Some a /\ next second=Some b /\ next third=Some c /\ tc_keeps env next.
Proof.
  intros Bind;cbn [bind_runtime_values] in Bind.
  destruct (bind_fresh env first a) as [m1|r| |r|r] eqn:B1;cbn [bind_execution] in Bind;try discriminate.
  destruct (bind_fresh m1 second b) as [m2|r| |r|r] eqn:B2;cbn [bind_execution] in Bind;try discriminate.
  destruct (bind_fresh m2 third c) as [m3|r| |r|r] eqn:B3;cbn [bind_execution] in Bind;try discriminate.
  injection Bind as <-.
  split;[exact (tc_fresh_keep _ _ _ _ _ _ B3 (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1)))|].
  split;[exact (tc_fresh_keep _ _ _ _ _ _ B3 (tc_fresh _ _ _ _ B2))|].
  split;[exact (tc_fresh _ _ _ _ B3)|].
  intros id v K. apply (tc_fresh_keep _ _ _ _ _ _ B3),(tc_fresh_keep _ _ _ _ _ _ B2),(tc_fresh_keep _ _ _ _ _ _ B1),K.
Qed.

Local Ltac carry_bindings B :=
  match type of B with bind_fresh ?env _ _=Returned _ =>
    repeat match goal with H:env _=Some _ |- _ => apply (tc_fresh_keep _ _ _ _ _ _ B) in H end
  end.

Local Ltac lane_float Context Run Result :=
  let rest:=fresh "rest" in let local:=fresh "local" in let state:=fresh "state" in
  let I:=fresh "Instruction" in let Tail:=fresh "Tail" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [rest [local [state [_ [I Tail]]]]];
  clear Run; rename Tail into Run;
  let vs:=fresh "args" in let v:=fresh "val" in let L:=fresh "Args" in let V:=fresh "Eval" in let B:=fresh "Bound" in
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];
  clear I; floating_in_reduce_in V;
  cbn [lookup_bindings] in L;
  repeat match goal with H:?env ?id=Some _ |- _=>match type of L with context[env id]=>rewrite H in L end end;
  cbn [bind_execution] in L; injection L as <-;
  first [apply wcm_binary_eval in V|apply wcm_select_eval in V];
  subst v; pose proof (tc_fresh _ _ _ _ B) as Result; carry_bindings B; clear B.

Section Kernel.
Variable l:wcmm_loops.
Let c:=wcmm_conv l.
Let cids:=tg_propose c.
Let base:=tgi_base cids.
Let ids:=wcmm_propose l.
Variable s:tg_shape.
Variable body:structured_region.
Variables slots ybase:Z.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Hypothesis Check:wcmm_source_checkb body l cids s slots ybase=true.
Hypothesis Facts:tg_source_facts c cids s.
Let plane:=Z.of_nat (tg_out_plane s).
Let oc:=Z.of_nat (tg_out_channels s).
Let bstride:=Z.of_nat (tg_in_channels s*tg_plane s).
Let terms:=Z.of_nat (tg_terms s).

(** The index sizes of a run over [rows] conv rows. *)
Definition wcmm_sizes rows :=
  0<=rows /\ rows*bstride+oc*terms+rows*plane+terms*Z.of_nat (tg_plane s)+Z.of_nat (tg_plane s)+terms+plane<4611686018427387904 /\
  rows*plane<=ybase /\ ybase+2*rows*slots<4611686018427387904 /\ rows*plane+64*(slots+1)<4611686018427387904.

Lemma wcmm_bstride_le : bstride<=terms*Z.of_nat (tg_plane s).
Proof.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape. pose proof (tg_taps_positive s Shape) as T.
  unfold bstride,terms,tg_terms. rewrite <-Nat2Z.inj_mul. apply Nat2Z.inj_le. clear -T. nia.
Qed.

Lemma wcmm_root_index env : wcm_root_bound (wf_root c) env ->
  forall id v,tc_constant_is (wf_root c) id Index v=true -> 0<=v<9223372036854775808 ->
  env id=Some (ScalarBinding (Bits Index v)).
Proof.
  intros Root id v Is R. rewrite (wcm_root_integer _ _ (tgf_root _ _ _ Facts) Root _ _ _ Is),tc_index_value by exact R.
  reflexivity.
Qed.

Lemma wcmm_pure_cons ctx i rest env final :
  eval_pure_prefix Index64 ctx (i::rest) env=Returned final ->
  exists e,eval_pure_instruction Index64 ctx i env=Returned e /\ eval_pure_prefix Index64 ctx rest e=Returned final.
Proof.
  cbn [eval_pure_prefix]. destruct (eval_pure_instruction Index64 ctx i env) as [e| | | |];
    cbn [bind_execution];intros H;try discriminate. exists e;split;[reflexivity|exact H].
Qed.

Local Ltac pure_step Run env next I E op x y L K Range :=
  let R:=fresh "R" in
  destruct (wcmm_pure_cons _ _ _ _ _ Run) as [next [I R]];clear Run;rename R into Run;
  destruct (wcmm_pure_index _ _ _ op _ _ x y env _ Context E ltac:(cbn;tauto) ltac:(tgi_lookup) ltac:(tgi_lookup)
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;exact Range) I)
    as [L K];cbn [tc_binary_value] in L.

(** The row: the conv's row prefix and the four setup instructions. *)
Lemma wcmm_row_eval rows entered rowenv r :
  wcm_root_bound (wf_root c) entered -> wcmm_sizes rows -> 0<=r<rows ->
  entered (wf_row c)=Some (ScalarBinding (Bits Index r)) ->
  eval_pure_prefix Index64 context (wf_row_prefix c++wcmm_setup l) entered=Returned rowenv ->
  tc_keeps entered rowenv /\
  rowenv (tid_base base)=Some (ScalarBinding (Bits Index (r/oc*bstride))) /\
  rowenv (tid_wbase base)=Some (ScalarBinding (Bits Index (r mod oc*terms))) /\
  rowenv (tid_obase base)=Some (ScalarBinding (Bits Index (r*plane))) /\
  rowenv (tid_channel base)=Some (ScalarBinding (Bits Index (r mod oc))) /\
  rowenv (wmi_image ids)=Some (ScalarBinding (Bits Index (r/oc*plane))) /\
  rowenv (wmi_next ids)=Some (ScalarBinding (Bits Index (r/oc*plane+plane))) /\
  rowenv (wmi_first ids)=Some (ScalarBinding (Bits Index (r/oc*plane/64))) /\
  rowenv (wmi_part ids)=Some (ScalarBinding (Bits Index (r*slots))).
Proof.
  intros Root Sizes R Row Run.
  destruct Sizes as [Rows [Big [Below [Pairs Cands]]]].
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_out_plane_positive s Shape) as Plane0. pose proof (tgs_oc _ Shape) as OcR.
  pose proof (tg_terms_positive s Shape) as Terms0.
  unfold tg_channel_limit in OcR.
  assert (Oc0:0<oc) by (unfold oc;lia).
  assert (OcB:oc<9223372036854775808) by (unfold oc;lia).
  assert (Bs0:0<=bstride) by (unfold bstride;lia). assert (T0:0<=terms) by (unfold terms;lia).
  assert (P0:0<plane) by (unfold plane;lia).
  destruct (wcmm_source_fields _ _ _ _ _ _ Check) as [NB [NF [Setup [_ [_ [_ [_ [_ [_ [_ [Frag [SlotsC [_ [_ [SP _]]]]]]]]]]]]]]].
  pose proof (wcmm_root_index _ Root) as Ix.
  assert (PI0:0<=Z.of_nat (tg_plane s)) by lia.
  assert (N1:0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;lia).
  assert (N2:0<=oc*terms) by (apply Z.mul_nonneg_nonneg;lia).
  assert (N3:0<=rows*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (N4:0<=terms*Z.of_nat (tg_plane s)) by (apply Z.mul_nonneg_nonneg;lia).
  assert (N5:0<=rows*slots) by (apply Z.mul_nonneg_nonneg;lia).
  assert (RB:r*bstride<=rows*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (RP:r*plane<=rows*plane) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (RowsP:rows*1<=rows*plane) by (apply Z.mul_le_mono_nonneg_l;lia).
  assert (Q:0<=r/oc<=r).
  { split;[apply Z.div_pos;lia|]. apply Z.div_le_upper_bound;[lia|].
    pose proof (Z.mul_le_mono_nonneg_r 1 oc r ltac:(lia) ltac:(lia));lia. }
  assert (M:0<=r mod oc<oc) by (apply Z.mod_pos_bound;lia).
  assert (QB:r/oc*bstride<=r*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (QB0:0<=r/oc*bstride) by (apply Z.mul_nonneg_nonneg;lia).
  assert (QP:r/oc*plane<=r*plane) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (QP0:0<=r/oc*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (QP1:(r/oc+1)*plane<=rows*plane) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (MT:r mod oc*terms<=oc*terms) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (MT0:0<=r mod oc*terms) by (apply Z.mul_nonneg_nonneg;lia).
  assert (SR:r*slots<=rows*slots) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (SR0:0<=r*slots) by (apply Z.mul_nonneg_nonneg;lia).
  assert (RP0:0<=r*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (Hoc:entered (tid_oc base)=Some (ScalarBinding (Bits Index oc))) by (apply Ix;[exact (tgf_oc _ _ _ Facts)|lia]).
  assert (Hbs:entered (tid_bstride base)=Some (ScalarBinding (Bits Index bstride))).
  { apply Ix;[exact (tgf_bstride _ _ _ Facts)|].
    pose proof wcmm_bstride_le. lia. }
  assert (Hterms:entered (tid_terms base)=Some (ScalarBinding (Bits Index terms)))
    by (apply Ix;[exact (tgf_terms _ _ _ Facts)|lia]).
  assert (Hlout:entered (tid_lout base)=Some (ScalarBinding (Bits Index plane)))
    by (apply Ix;[exact (tgf_lout _ _ _ Facts)|lia]).
  assert (Hfrag:entered (wcmm_fragment l)=Some (ScalarBinding (Bits Index 64))) by (apply Ix;[exact Frag|lia]).
  assert (Hslots:entered (wcmm_slots l)=Some (ScalarBinding (Bits Index slots))).
  { apply Ix;[exact SlotsC|]. assert (slots*1<=slots*plane) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
  pose proof (tgf_row _ _ _ Facts) as RowT. unfold tc_row_template in RowT.
  assert (RowBase:tg_row_base cids=tc_with_terms base (tid_terms base)).
  { unfold tg_row_base. rewrite (tgf_flipped _ _ _ Facts),NF. reflexivity. }
  rewrite RowBase in RowT. cbn [tid_batch tid_channel tid_base tid_wbase tid_obase tid_oc tid_bstride tid_terms tid_lout
    tc_with_terms] in RowT.
  destruct (wf_row_prefix c) as [|i0 [|i1 [|i2 [|i3 [|i4 [|]]]]]] eqn:Prefix;cbn [map] in RowT;try discriminate.
  injection RowT as E0 E1 E2 E3 E4.
  rewrite pure_prefix_append in Run.
  destruct (eval_pure_prefix Index64 context [i0;i1;i2;i3;i4] entered) as [convenv| | | |] eqn:ConvRun;
    cbn [bind_execution] in Run;try discriminate.
  rewrite Z.mul_add_distr_r,Z.mul_1_l in QP1.
  assert (Rq:0<=r/oc<9223372036854775808) by lia.
  assert (Rm:0<=r mod oc<9223372036854775808) by lia.
  assert (Rb:0<=r/oc*bstride<9223372036854775808) by lia.
  assert (Rw:0<=r mod oc*terms<9223372036854775808) by lia.
  assert (Ro:0<=r*plane<9223372036854775808) by lia.
  assert (Ri:0<=r/oc*plane<9223372036854775808) by lia.
  assert (Rn:0<=r/oc*plane+plane<9223372036854775808) by lia.
  assert (Rf:0<=r/oc*plane/64<9223372036854775808).
  { split;[apply Z.div_pos;lia|]. apply Z.le_lt_trans with (r/oc*plane);[apply Z.div_le_upper_bound;lia|lia]. }
  assert (Rs:0<=r*slots<9223372036854775808) by lia.
  pure_step ConvRun entered e0 I0 E0 DivU r oc Hbatch K0 Rq.
  pure_step ConvRun e0 e1 I1 E1 RemU r oc Hch K1 Rm.
  pure_step ConvRun e1 e2 I2 E2 Mul (r/oc) bstride Hbase K2 Rb.
  pure_step ConvRun e2 e3 I3 E3 Mul (r mod oc) terms Hwbase K3 Rw.
  pure_step ConvRun e3 e4 I4 E4 Mul r plane Hobase K4 Ro.
  cbn [eval_pure_prefix] in ConvRun. injection ConvRun as <-.
  unfold wcmm_setup_template in Setup.
  destruct (wcmm_setup l) as [|j0 [|j1 [|j2 [|j3 [|]]]]];cbn [map] in Setup;try discriminate.
  injection Setup as F0 F1 F2 F3.
  pure_step Run e4 f0 J0 F0 Mul (r/oc) plane Himage L0 Ri.
  pure_step Run f0 f1 J1 F1 Add (r/oc*plane) plane Hnext L1 Rn.
  pure_step Run f1 f2 J2 F2 DivU (r/oc*plane) 64 Hfirst L2 Rf.
  pure_step Run f2 f3 J3 F3 Mul r slots Hpart L3 Rs.
  cbn [eval_pure_prefix] in Run. injection Run as <-.
  split;[intros ? ? H;tgi_lookup|].
  repeat split;tgi_lookup.
Qed.

Section Run.
Variable rows:Z.
Hypothesis Sizes:wcmm_sizes rows.
Variable snap:byte_memory.
Variables xv wv av ov:memref_descriptor.
Let out:=view_allocation ov.
Hypothesis ApartX:view_allocation xv<>out.
Hypothesis ApartW:view_allocation wv<>out.
Hypothesis ApartA:view_allocation av<>out.
Hypothesis Element:view_element ov=Store32.
Hypothesis Offset:view_offset ov=0.
Hypothesis Strides:view_strides ov=[1].

(** The words of the snapshot: the conv word of row [r] at position [p], the anchor of row [r], the pair of slot [j]
    of row [r], and the word the source stores at output address [i]. *)
Definition wcmm_y r p := tg_event_chain cids s cfg context snap xv wv (r/oc*bstride) (r mod oc*terms) p.
Definition wcmm_anchor r := tc_load_word cfg context snap av r.
Definition wcmm_pair r j :=
  wcmm_cands (wcmm_anchor r) (fun p=>wcmm_y r (Z.of_nat p)) (Z.to_nat (r/oc*plane/64+j)) (Z.to_nat (r/oc*plane))
    (Z.to_nat plane) 64.
Definition wcmm_word (idx:nat) :=
  let i:=Z.of_nat idx in
  if i<?ybase then wcmm_y (i/plane) (i mod plane) else
  let k:=i-ybase in let pair:=wcmm_pair ((k/2)/slots) ((k/2) mod slots) in
  if k mod 2=?0 then fst pair else snd pair.
Definition wcmm_payload idx := encode_integer (config_byte_order cfg) Store32 (wcmm_word idx).

Lemma wcmm_payload_length idx : List.length (wcmm_payload idx)=4%nat.
Proof. apply encode_integer_length. Qed.

Lemma wcmm_chain_frame m base0 wbase0 p :
  subgroup_unchanged_inputs out m snap ->
  tg_event_chain cids s cfg context m xv wv base0 wbase0 p=tg_event_chain cids s cfg context snap xv wv base0 wbase0 p.
Proof.
  intros Frame. unfold tg_event_chain;apply tc_zfold_ext;intros n a. unfold tg_event_step.
  rewrite (tc_load_word_frame _ _ _ _ wv _ (Frame _ ApartW)),(tc_load_word_frame _ _ _ _ xv _ (Frame _ ApartX)).
  reflexivity.
Qed.

Definition wcmm_candidate_region :=
  fold_right RegionDo (RegionDo (wf_fold_instruction c) (fold_right RegionDo
    (RegionDo (wf_store c) (fold_right RegionDo (RegionEnd YieldExit (wcmm_yields l)) (wcmm_lane l))) (wf_tail c)))
    (wcmm_candidate_setup l).

(** One candidate [q = 64*h + k] of row [r]: the conv word stored at its position, and the selected moment step. *)
Lemma wcmm_candidate_eval fuel env m vals m' r h k a b :
  wcm_root_bound (wf_root c) env -> 0<=r<rows -> (k<64)%nat ->
  0<=64*Z.of_nat h+Z.of_nat k<4611686018427387904 ->
  env (tid_base base)=Some (ScalarBinding (Bits Index (r/oc*bstride))) ->
  env (tid_wbase base)=Some (ScalarBinding (Bits Index (r mod oc*terms))) ->
  env (tid_obase base)=Some (ScalarBinding (Bits Index (r*plane))) ->
  env (wf_row c)=Some (ScalarBinding (Bits Index r)) ->
  env (wmi_image ids)=Some (ScalarBinding (Bits Index (r/oc*plane))) ->
  env (wmi_next ids)=Some (ScalarBinding (Bits Index (r/oc*plane+plane))) ->
  env (wmi_start ids)=Some (ScalarBinding (Bits Index (64*Z.of_nat h))) ->
  env (wcmm_candidate l)=Some (ScalarBinding (Bits Index (Z.of_nat k))) ->
  env (nth 0 (wcmm_carries l) 0%nat)=Some (tc_word_binding a) ->
  env (nth 1 (wcmm_carries l) 0%nat)=Some (tc_word_binding b) ->
  env (tid_input base)=Some (FloatingMemrefBinding Binary32 xv) ->
  env (tid_weight base)=Some (FloatingMemrefBinding Binary32 wv) ->
  env (wmi_anchor ids)=Some (FloatingMemrefBinding Binary32 av) ->
  env (wf_view c)=Some (FloatingMemrefBinding Binary32 ov) ->
  subgroup_unchanged_inputs out m snap ->
  eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32;FloatingType Binary32]
    wcmm_candidate_region env m=Returned (vals,m') ->
  let next:=wcmm_cand_step (wcmm_anchor r) (fun p=>wcmm_y r (Z.of_nat p)) h (Z.to_nat (r/oc*plane)) (Z.to_nat plane)
    (a,b) k in
  vals=[tc_word_binding (fst next);tc_word_binding (snd next)] /\
  wcmm_writes out wcmm_payload [Z.to_nat (r*plane+(64*Z.of_nat h+Z.of_nat k) mod plane)] m m'.
Proof.
  intros Root R K Q Hbase Hwbase Hobase Hrow Himage Hnext Hstart Hk Ha Hb Hx Hw Ha' Hout Frame Run next.
  destruct Sizes as [Rows [Big [Below [Pairs Cands]]]].
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_out_plane_positive s Shape) as Plane0. pose proof (tgs_oc _ Shape) as OcR.
  pose proof (tg_terms_positive s Shape) as Terms0. pose proof (tg_plane_positive s Shape) as PlaneIn0.
  unfold tg_channel_limit in OcR.
  assert (Oc0:0<oc) by (unfold oc;lia). assert (P0:0<plane) by (unfold plane;lia).
  assert (Bs0:0<=bstride) by (unfold bstride;lia). assert (T0:0<=terms) by (unfold terms;lia).
  assert (N1:0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;lia).
  assert (N2:0<=oc*terms) by (apply Z.mul_nonneg_nonneg;lia).
  assert (N3:0<=rows*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (N4:1*Z.of_nat (tg_plane s)<=terms*Z.of_nat (tg_plane s)) by (apply Z.mul_le_mono_nonneg_r;unfold terms;lia).
  assert (Q0:0<=r/oc) by (apply Z.div_pos;lia).
  assert (Qr:r/oc<r+1) by (pose proof (Z.mul_le_mono_nonneg_r 1 oc r ltac:(lia) ltac:(lia));
    assert (r/oc<=r) by (apply Z.div_le_upper_bound;lia);lia).
  assert (M:0<=r mod oc<oc) by (apply Z.mod_pos_bound;lia).
  assert (QB:(r/oc+1)*bstride<=rows*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (QB0:0<=r/oc*bstride) by (apply Z.mul_nonneg_nonneg;lia).
  assert (MT:r mod oc*terms<=oc*terms) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (MT0:0<=r mod oc*terms) by (apply Z.mul_nonneg_nonneg;lia).
  assert (RP:(r+1)*plane<=rows*plane) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (RP0:0<=r*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (QP:(r/oc+1)*plane<=rows*plane) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (QP0:0<=r/oc*plane) by (apply Z.mul_nonneg_nonneg;lia).
  rewrite Z.mul_add_distr_r,Z.mul_1_l in QB,RP,QP.
  set (q:=64*Z.of_nat h+Z.of_nat k) in *.
  assert (Pos:0<=q mod plane<plane) by (apply Z.mod_pos_bound;lia).
  destruct (wcmm_source_fields _ _ _ _ _ _ Check) as [NB [NF [_ [_ [Cand [Lane [Yields _]]]]]]].
  pose proof (wcmm_root_index _ Root) as Ix.
  unfold wcmm_candidate_template in Cand. unfold wcmm_candidate_region in Run.
  destruct (wcmm_candidate_setup l) as [|k0 [|k1 [|k2 [|k3 [|k4 [|]]]]]];cbn [map] in Cand;try discriminate.
  injection Cand as C0 C1 C2 C3 C4. cbn [fold_right] in Run.
  (* q, the two bounds, the flag and the position *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f0 [e0 [m0 [_ [I0 R0]]]]];clear Run.
  destruct (wcm_index_step context cfg _ _ _ _ Add _ _ (64*Z.of_nat h) (Z.of_nat k) env m _ _ Context C0
    ltac:(cbn;tauto) Hstart Hk ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;
      fold q;lia) I0) as [Hq [K0 ->]].
  cbn [tc_binary_value] in Hq. fold q in Hq.
  destruct (wcmm_bool_step cfg context _ e0 m _ _ _ k1 _ _ _ _ _ (Bits Index q) (Bits Index (r/oc*plane)) _ Context C1
    (fun actual v=>wcmm_uge_value actual _ _ v) Hq (K0 _ _ Himage) R0) as [f1 [e1 [K1 [Hlow R1]]]].
  destruct (wcmm_bool_step cfg context _ e1 m _ _ _ k2 _ _ _ _ _ (Bits Index q) (Bits Index (r/oc*plane+plane)) _ Context C2
    (fun actual v=>crop_lt_value actual _ _ v) (K1 _ _ Hq) (K1 _ _ (K0 _ _ Hnext)) R1) as [f2 [e2 [K2 [Hhigh R2]]]].
  destruct (wcmm_bool_step cfg context _ e2 m _ _ _ k3 _ _ _ _ _ _ _ _ Context C3
    (fun actual v=>crop_and_value actual _ _ v) (K2 _ _ Hlow) Hhigh R2) as [f3 [e3 [K3 [Hinside R3]]]].
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R3) as [f4 [e4 [m4 [_ [I4 R4]]]]];clear R3.
  assert (Hlout:e3 (tid_lout base)=Some (ScalarBinding (Bits Index plane)))
    by (apply K3,K2,K1,K0,Ix;[exact (tgf_lout _ _ _ Facts)|lia]).
  destruct (wcm_index_step context cfg _ _ _ _ RemU _ _ q plane e3 m _ _ Context C4
    ltac:(cbn;tauto) (K3 _ _ (K2 _ _ (K1 _ _ Hq))) Hlout
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia) I4) as [Hpos [K4 ->]].
  cbn [tc_binary_value] in Hpos.
  assert (KE:tc_keeps env e4) by (intros ? ? H;apply K4,K3,K2,K1,K0,H).
  assert (Hin4:e4 (wmi_inside ids)=Some (ScalarBinding (crop_bit ((r/oc*plane<=?q) && (q<?r/oc*plane+plane)))))
    by (apply K4;exact Hinside).
  clear I0 I4 C0 C1 C2 C3 C4 Hq Hlow Hhigh Hinside R0 R1 R2.
  (* the conv word at the position *)
  pose proof (tgf_root _ _ _ Facts) as Constants.
  pose proof (wcm_root_integer _ _ Constants Root) as Integer.
  assert (Words:tc_word_constants base e4).
  { apply (tc_word_constants_keep _ env);[|exact KE].
    constructor; unfold base; first
      [rewrite (Integer _ _ _ (tgf_mag _ _ _ Facts))|rewrite (Integer _ _ _ (tgf_inf _ _ _ Facts))
      |rewrite (Integer _ _ _ (tgf_half _ _ _ Facts))|rewrite (Integer _ _ _ (tgf_keep _ _ _ Facts))
      |rewrite (Integer _ _ _ (tgf_nan _ _ _ Facts))]; reflexivity. }
  assert (Init:forall init,wf_initial c=[init] -> e4 init=Some (FloatingBinding (FloatBits Binary32 0))).
  { intros init E. destruct (tgf_initial _ _ _ Facts) as [z [Zid Found]]. rewrite E in Zid; injection Zid as <-.
    apply KE. apply (Root _ _ _ (tc_root_float_zero_member _ _ Found)); reflexivity. }
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R4) as [f5 [e5 [m5 [_ [I5 R5]]]]];clear R4.
  destruct (tg_term_loop c cids s cfg context Facts Context e4 f5 m e5 m5 (r/oc*bstride) (r mod oc*terms) (q mod plane) xv wv
    (fun id v C V=>KE _ _ (Ix id v C V)) Words (KE _ _ (Ix _ _ (tgf_zero _ _ _ Facts) ltac:(lia)))
    (KE _ _ (Ix _ _ (tgf_one _ _ _ Facts) ltac:(lia))) (KE _ _ (Ix _ _ (tgf_terms _ _ _ Facts) ltac:(lia)))
    (KE _ _ Hbase) (KE _ _ Hwbase) Hpos Init (KE _ _ Hx) (KE _ _ Hw) QB0 MT0 Pos
    ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
    ltac:(change (scalar_half Index64 Index) with 9223372036854775808;rewrite Nat2Z.inj_mul;fold oc terms;lia)
    ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
    ltac:(change (scalar_half Index64 Index) with 9223372036854775808;fold plane;lia) I5) as [K5 [_ [Sum ->]]].
  clear I5.
  set (word:=tg_event_chain cids s cfg context m xv wv (r/oc*bstride) (r mod oc*terms) (q mod plane)) in Sum.
  assert (Word:word=wcmm_y r (q mod plane)) by (unfold word,wcmm_y;apply wcmm_chain_frame,Frame).
  (* the output index and the store *)
  pose proof (tgf_tail _ _ _ Facts) as Tail. unfold tg_tail_template in Tail.
  rewrite (tgf_bias _ _ _ Facts),NB in Tail. cbn [app] in Tail.
  pose proof (tgf_value _ _ _ Facts) as Value. rewrite (tgf_bias _ _ _ Facts),NB in Value.
  rewrite <-Value in Sum.
  destruct (wf_tail c) as [|t0 [|]];cbn [map] in Tail;try discriminate. injection Tail as T0'.
  cbn [fold_right] in R5.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R5) as [f6 [e6 [m6 [_ [I6 R6]]]]];clear R5.
  destruct (wcm_index_step context cfg _ _ _ _ Add _ _ (r*plane) (q mod plane) e5 m _ _ Context T0'
    ltac:(cbn;tauto) (K5 _ _ (KE _ _ Hobase)) (K5 _ _ Hpos)
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia) I6) as [Hidx [K6 ->]].
  cbn [tc_binary_value] in Hidx. clear I6.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R6) as [f7 [e7 [m7 [_ [I7 R7]]]]];clear R6.
  unfold wf_store,eval_instruction_in_context in I7;rewrite Context in I7;cbn [bind_execution] in I7.
  unfold lookup_runtime_view in I7;rewrite (K6 _ _ (K5 _ _ (KE _ _ Hout))) in I7;cbn [bind_execution] in I7.
  unfold lookup_binding in I7;rewrite (K6 _ _ Sum) in I7;cbn [bind_execution] in I7.
  rewrite (tgf_index _ _ _ Facts) in I7. cbn [lookup_scalars] in I7;rewrite Hidx in I7;cbn [bind_execution] in I7.
  cbn [tc_word_binding bind_execution] in I7.
  match type of I7 with context[eval_runtime_memref_store ?a' ?c' ?d' ?m'' ?v' ?x' ?is'] =>
    destruct (eval_runtime_memref_store a' c' d' m'' v' x' is') as [written| | | |] eqn:Written end;
    cbn [bind_execution] in I7;try discriminate.
  injection I7 as <- <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [_ [Present Stored]]]]].
  injection Binding as <-. clear Written.
  assert (Writes:wcmm_writes out wcmm_payload [Z.to_nat (r*plane+q mod plane)] m written).
  { apply (wcmm_writes_store _ _ _ allocation);[exact Present|]. rewrite Stored.
    rewrite Z2Nat.id by lia. f_equal. f_equal. unfold wcmm_payload,wcmm_word. rewrite Z2Nat.id by lia.
    rewrite (proj2 (Z.ltb_lt (r*plane+q mod plane) ybase) ltac:(lia)).
    replace ((r*plane+q mod plane)/plane) with r by (apply Z.div_unique with (r:=q mod plane);lia).
    replace ((r*plane+q mod plane) mod plane) with (q mod plane) by (apply Z.mod_unique with (q:=r);lia).
    rewrite Word. reflexivity. }
  assert (FrameA:written (view_allocation av)=snap (view_allocation av)).
  { rewrite (wcmm_writes_frame _ _ _ _ _ _ Writes ApartA). apply Frame,ApartA. }
  (* the lane *)
  rewrite Lane,Yields in R7. unfold wcmm_lane_template in R7. cbn [fold_right] in R7.
  change (wcmm_propose l) with ids in R7. change (wcmm_conv l) with c in R7.
  assert (Ha7:e6 (nth 0 (wcmm_carries l) 0%nat)=Some (tc_word_binding a)) by (apply K6,K5,KE,Ha).
  assert (Hb7:e6 (nth 1 (wcmm_carries l) 0%nat)=Some (tc_word_binding b)) by (apply K6,K5,KE,Hb).
  assert (Hin7:e6 (wmi_inside ids)=Some (ScalarBinding (crop_bit ((r/oc*plane<=?q) && (q<?r/oc*plane+plane)))))
    by (apply K6,K5,Hin4).
  assert (Hs7:e6 (wf_value c)=Some (tc_word_binding word)) by (apply K6,Sum).
  assert (Hr7:e6 (wf_row c)=Some (ScalarBinding (Bits Index r))) by (apply K6,K5,KE,Hrow).
  assert (Hav7:e6 (wmi_anchor ids)=Some (FloatingMemrefBinding Binary32 av)) by (apply K6,K5,KE,Ha').
  clear K0 K1 K2 K3 K4 K5 K6 KE Hin4 Sum Ha Hb Hrow Ha' Hidx Hpos Hlout Hbase Hwbase Hobase Himage Hnext Hstart Hk
    Hx Hw Hout Init Words.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R7) as [f8 [e8 [m8 [_ [I8 R8]]]]]; clear R7.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I8) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]]; clear I8.
  unfold lookup_runtime_view in Lv; rewrite Hav7 in Lv; injection Lv as <-.
  cbn [lookup_scalars] in Li; rewrite Hr7 in Li; cbn [bind_execution] in Li; injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> _]; clear Ld.
  rewrite (tc_load_word_frame _ _ _ _ av _ FrameA) in B. fold (wcmm_anchor r) in B.
  pose proof (tc_fresh _ _ _ _ B) as Loaded; carry_bindings B; clear B.
  change (FloatingBinding (FloatBits Binary32 (wcmm_anchor r))) with (tc_word_binding (wcmm_anchor r)) in Loaded.
  lane_float Context R8 Hd. lane_float Context R8 Hsq. lane_float Context R8 Ha1. lane_float Context R8 Hb1.
  lane_float Context R8 Han. lane_float Context R8 Hbn.
  match type of R8 with eval_region_in_context ?n _ _ _ _ _ _ _ _=_ => destruct n end;
    cbn [eval_region_in_context] in R8; rewrite Context in R8; cbn [bind_execution exit_eqb] in R8; [discriminate|].
  cbn [lookup_bindings] in R8. rewrite Han,Hbn in R8. cbn [bind_execution] in R8.
  unfold check_runtime_region_result,check_typed_region_result in R8; cbn [bind_execution] in R8.
  destruct (runtime_arguments_check _ _ _); [|discriminate]. injection R8 as <- <-.
  split;[|exact Writes].
  (* the selected step *)
  set (image:=Z.to_nat (r/oc*plane)).
  assert (Flag:(r/oc*plane<=?q) && (q<?r/oc*plane+plane)=Nat.leb image (64*h+k) && Nat.ltb (64*h+k) (image+Z.to_nat plane)).
  { unfold image,q. destruct (Z.leb_spec (r/oc*plane) (64*Z.of_nat h+Z.of_nat k)),
      (Z.ltb_spec (64*Z.of_nat h+Z.of_nat k) (r/oc*plane+plane)),
      (Nat.leb_spec (Z.to_nat (r/oc*plane)) (64*h+k)), (Nat.ltb_spec (64*h+k) (Z.to_nat (r/oc*plane)+Z.to_nat plane));
      cbn [andb];lia. }
  unfold next,wcmm_cand_step. fold image. rewrite <-Flag.
  destruct ((r/oc*plane<=?q) && (q<?r/oc*plane+plane)) eqn:Inside;[|reflexivity].
  apply andb_true_iff in Inside as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
  assert (Local:q mod plane=Z.of_nat (64*h+k-image)).
  { unfold image. rewrite Nat2Z.inj_sub by lia. rewrite Z2Nat.id by lia. fold q.
    rewrite Nat2Z.inj_add,Nat2Z.inj_mul. fold q.
    symmetry. apply Z.mod_unique with (q:=r/oc);lia. }
  rewrite <-Local,<-Word. unfold wfold_moment_step,wfold_pair_add,policy_add,policy_subtract,policy_multiply. reflexivity.
Qed.

(** The half-tile of slot [j] of row [r], its candidates' [y] addresses, and the addresses an event writes (the
    last first). *)
Definition wcmm_tile r j := Z.to_nat (r/oc*plane/64+j).
Definition wcmm_ys r j :=
  map (fun k=>Z.to_nat (r*plane+(64*Z.of_nat (wcmm_tile r j)+Z.of_nat k) mod plane)) (seq 0 64).
Definition wcmm_pair_index r j := Z.to_nat (ybase+2*(r*slots+j)).
Definition wcmm_event_outputs r j := [S (wcmm_pair_index r j);wcmm_pair_index r j]++rev (wcmm_ys r j).

Definition wcmm_slot_ready env r j :=
  wcm_root_bound (wf_root c) env /\
  env (tid_base base)=Some (ScalarBinding (Bits Index (r/oc*bstride))) /\
  env (tid_wbase base)=Some (ScalarBinding (Bits Index (r mod oc*terms))) /\
  env (tid_obase base)=Some (ScalarBinding (Bits Index (r*plane))) /\
  env (wf_row c)=Some (ScalarBinding (Bits Index r)) /\
  env (wmi_image ids)=Some (ScalarBinding (Bits Index (r/oc*plane))) /\
  env (wmi_next ids)=Some (ScalarBinding (Bits Index (r/oc*plane+plane))) /\
  env (wmi_first ids)=Some (ScalarBinding (Bits Index (r/oc*plane/64))) /\
  env (wmi_part ids)=Some (ScalarBinding (Bits Index (r*slots))) /\
  env (wcmm_slot l)=Some (ScalarBinding (Bits Index j)) /\
  env (tid_input base)=Some (FloatingMemrefBinding Binary32 xv) /\
  env (tid_weight base)=Some (FloatingMemrefBinding Binary32 wv) /\
  env (wmi_anchor ids)=Some (FloatingMemrefBinding Binary32 av) /\
  env (wf_view c)=Some (FloatingMemrefBinding Binary32 ov).

Lemma wcmm_slot_ready_keep env env' r j : wcmm_slot_ready env r j -> tc_keeps env env' -> wcmm_slot_ready env' r j.
Proof.
  intros [Root H] Keep. split;[exact (wcm_root_keep _ _ _ Root Keep)|].
  repeat match goal with H:_ /\ _ |- _ => destruct H as [?H ?H] end.
  repeat split;apply Keep;assumption.
Qed.

Lemma wcmm_firstn_snoc {A} (xs:list A) n d : (n<List.length xs)%nat -> firstn (S n) xs=firstn n xs++[nth n xs d].
Proof.
  revert xs. induction n as [|n IH];intros [|x xs] L;cbn [List.length] in L;try lia.
  - reflexivity.
  - change (firstn (S (S n)) (x::xs)) with (x::firstn (S n) xs). change (firstn (S n) (x::xs)) with (x::firstn n xs).
    change (nth (S n) (x::xs) d) with (nth n xs d). rewrite IH by lia. reflexivity.
Qed.

(** One event: slot [j] of row [r]. *)
Theorem wcmm_slot_event fuel env before after r j alloc0 :
  wcmm_slot_ready env r j -> 0<=r<rows -> 0<=j<slots ->
  subgroup_unchanged_inputs out before snap -> before out=Some alloc0 ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wcmm_slot_region l) env before=Returned ([],after) ->
  wcmm_writes out wcmm_payload (wcmm_event_outputs r j) before after.
Proof.
  intros Ready R J Frame Present0 Run.
  destruct Sizes as [Rows [Big [Below [Pairs Cands]]]].
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_out_plane_positive s Shape) as Plane0.
  assert (P0:0<plane) by (unfold plane;lia).
  assert (N3:0<=rows*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (QP:(r/oc*plane)<=rows*plane).
  { apply Z.le_trans with (r*plane);[apply Z.mul_le_mono_nonneg_r;[lia|]|apply Z.mul_le_mono_nonneg_r;lia].
    apply Z.div_le_upper_bound;[unfold oc;pose proof (tgs_oc _ Shape);lia|].
    pose proof (Z.mul_le_mono_nonneg_r 1 oc r ltac:(lia) ltac:(unfold oc;pose proof (tgs_oc _ Shape);lia));lia. }
  assert (QP0:0<=r/oc*plane) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos;[lia|unfold oc;pose proof (tgs_oc _ Shape);lia]|lia]).
  assert (F0:0<=r/oc*plane/64<=r/oc*plane) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;lia]).
  pose proof (Z.mul_div_le (r/oc*plane) 64 ltac:(lia)) as F64.
  assert (SR:r*slots+j<rows*slots).
  { pose proof (Z.mul_le_mono_nonneg_r (r+1) rows slots ltac:(lia) ltac:(lia));lia. }
  assert (SR0:0<=r*slots) by (apply Z.mul_nonneg_nonneg;lia).
  destruct Ready as [Root [Hbase [Hwbase [Hobase [Hrow [Himage [Hnext [Hfirst [Hpart [Hj [Hx [Hw [Ha Hout]]]]]]]]]]]]].
  destruct (wcmm_source_fields _ _ _ _ _ _ Check) as [NB [NF [_ [SlotT [_ [_ [_ [After [Carries [Sums [Frag [_ [Pair [Ybase _]]]]]]]]]]]]]].
  pose proof (wcmm_root_index _ Root) as Ix.
  assert (Seeds:exists s1 s2,wcmm_seeds l=[s1;s2] /\ env s1=Some (tc_word_binding 0) /\ env s2=Some (tc_word_binding 0)).
  { unfold wcmm_source_checkb in Check. repeat rewrite andb_true_iff in Check.
    destruct Check as [[[[[[[[[[[[[[[[[[_ _] _] _] _] _] _] _] _] _] _] SeedsC] _] _] _] _] _] _] _].
    destruct (wcmm_seeds l) as [|s1 [|s2 [|]]];try discriminate. apply andb_true_iff in SeedsC as [Z1 Z2].
    exists s1,s2;split;[reflexivity|split];
      [apply (Root _ _ _ (tc_root_float_zero_member _ _ Z1))|apply (Root _ _ _ (tc_root_float_zero_member _ _ Z2))];
      reflexivity. }
  destruct Seeds as [s1 [s2 [SeedsE [Hseed1 Hseed2]]]].
  unfold wcmm_slot_region in Run. change (wcmm_conv l) with c in Run. unfold wcmm_slot_template in SlotT.
  destruct (wcmm_slot_setup l) as [|t0 [|t1 [|]]];cbn [map] in SlotT;try discriminate.
  injection SlotT as T0 T1. cbn [fold_right] in Run.
  set (tile:=r/oc*plane/64+j).
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f0 [e0 [m0 [_ [I0 R0]]]]];clear Run.
  destruct (wcm_index_step context cfg _ _ _ _ Add _ _ (r/oc*plane/64) j env before _ _ Context T0
    ltac:(cbn;tauto) Hfirst Hj ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia) I0)
    as [Htile [K0 ->]].
  cbn [tc_binary_value] in Htile. fold tile in Htile.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R0) as [f1 [e1 [m1 [_ [I1 R1]]]]];clear R0.
  destruct (wcm_index_step context cfg _ _ _ _ Mul _ _ tile 64 e0 before _ _ Context T1
    ltac:(cbn;tauto) Htile (K0 _ _ (Ix _ _ Frag ltac:(lia)))
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;unfold tile;lia) I1)
    as [Hstart [K1 ->]].
  cbn [tc_binary_value] in Hstart. clear I0 I1.
  assert (KE:tc_keeps env e1) by (intros ? ? H;apply K1,K0,H).
  set (H:=wcmm_tile r j).
  assert (HZ:Z.of_nat H=tile) by (unfold H,wcmm_tile;fold tile;rewrite Z2Nat.id by lia;reflexivity).
  rewrite <-HZ,Z.mul_comm in Hstart.
  (* the candidate loop *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [_ [Loop R2]]]]];clear R1.
  destruct (warp_fold_unit_loop Index64 cfg _ _ _ _ _ _ _ _ _ _ _ _ _ 64 _ _
    (KE _ _ (Ix _ _ (tgf_zero _ _ _ Facts) ltac:(lia))) (KE _ _ (Ix _ _ Frag ltac:(lia)))
    (KE _ _ (Ix _ _ (tgf_one _ _ _ Facts) ltac:(lia))) ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
    Loop) as [values [outs [Initial [_ [Iter Bound]]]]]. clear Loop.
  rewrite SeedsE in Initial. cbn [lookup_bindings] in Initial. rewrite (KE _ _ Hseed1),(KE _ _ Hseed2) in Initial.
  cbn [bind_execution] in Initial. injection Initial as <-.
  set (z:=fun p:nat=>wcmm_y r (Z.of_nat p)).
  set (acc:=fun n:nat=>wcmm_cands (wcmm_anchor r) z H (Z.to_nat (r/oc*plane)) (Z.to_nat plane) n).
  set (V:=fun i:Z=>[tc_word_binding (fst (acc (Z.to_nat i)));tc_word_binding (snd (acc (Z.to_nat i)))]).
  set (yf:=fun k:nat=>Z.to_nat (r*plane+(64*Z.of_nat H+Z.of_nat k) mod plane)).
  set (Inv:=fun (i:Z) m=>0<=i<=64 /\ wcmm_writes out wcmm_payload (rev (map yf (seq 0 (Z.to_nat i)))) before m /\
    subgroup_unchanged_inputs out m snap).
  destruct (wcmm_carries l) as [|a_id [|b_id [|]]] eqn:CarriesE;cbn [List.length] in Carries;try discriminate.
  assert (Step:forall i res m m',0<=i<64 -> Inv i m ->
    (fun index carried state=>bind_execution (bind_runtime_values e1 (wcmm_candidate l::[a_id;b_id])
      (ScalarBinding (make_bits Index64 Index index)::carried))
      (fun environment=>eval_region_in_context f2 Index64 cfg context YieldExit [FloatingType Binary32;FloatingType Binary32]
        wcmm_candidate_region environment state)) i (V i) m=Returned (res,m') ->
    res=V (i+1) /\ Inv (i+1) m').
  { intros i res m m' I [_ [W Fm]] Body. cbv beta in Body.
    set (n:=Z.to_nat i). assert (Ni:Z.of_nat n=i) by (unfold n;lia). assert (N64:(n<64)%nat) by lia.
    unfold V in Body. fold n in Body.
    destruct (bind_runtime_values e1 [wcmm_candidate l;a_id;b_id] _) as [E| | | |] eqn:Bind;cbn [bind_execution] in Body;
      try discriminate.
    destruct (wcmm_bind_three _ _ _ _ _ _ _ _ Bind) as [Hk [Ha0 [Hb0 KB]]].
    rewrite tc_index_value in Hk by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    rewrite <-Ni in Hk.
    assert (KEB:tc_keeps env E) by (intros ? ? X;apply KB,KE,X).
    destruct (wcmm_candidate_eval _ E m res m' r H n (fst (acc n)) (snd (acc n)) (wcm_root_keep _ _ _ Root KEB) R N64
      ltac:(rewrite HZ;unfold tile;lia) (KEB _ _ Hbase) (KEB _ _ Hwbase) (KEB _ _ Hobase) (KEB _ _ Hrow) (KEB _ _ Himage)
      (KEB _ _ Hnext) (KB _ _ Hstart) Hk ltac:(rewrite CarriesE;exact Ha0) ltac:(rewrite CarriesE;exact Hb0)
      (KEB _ _ Hx) (KEB _ _ Hw) (KEB _ _ Ha) (KEB _ _ Hout) Fm Body) as [Res Wn].
    assert (Acc:acc (S n)=wcmm_cand_step (wcmm_anchor r) z H (Z.to_nat (r/oc*plane)) (Z.to_nat plane) (acc n) n).
    { unfold acc,wcmm_cands. rewrite seq_S,fold_left_app. reflexivity. }
    split.
    - rewrite Res. unfold V. replace (Z.to_nat (i+1)) with (S n) by lia. rewrite Acc.
      destruct (acc n) as [p1 p2];reflexivity.
    - change (0<=i+1<=64 /\ wcmm_writes out wcmm_payload (rev (map yf (seq 0 (Z.to_nat (i+1))))) before m' /\
        subgroup_unchanged_inputs out m' snap).
      split;[lia|split].
      + replace (Z.to_nat (i+1)) with (S n) by lia. rewrite seq_S,map_app,rev_app_distr. cbn [map rev app].
        apply (wcmm_writes_trans _ _ _ _ _ _ _ W Wn).
      + intros other D. rewrite (wcmm_writes_frame _ _ _ _ _ _ Wn D). apply Fm,D. }
  change [tc_word_binding 0;tc_word_binding 0] with (V 0) in Iter.
  destruct (wcmm_run_for Inv V _ Index64 _ _ 0 64 before outs m2 ltac:(lia) Step
    ltac:(split;[lia|split;[cbn;apply (wcmm_writes_nil _ _ _ alloc0),Present0|exact Frame]]) Iter)
    as [Outs [_ [W64 Frame64]]].
  clear Iter Step.
  replace (Z.to_nat 64) with 64%nat in W64 by reflexivity.
  set (ys:=wcmm_ys r j). change (map yf (seq 0 64)) with ys in W64.
  (* the two pair stores *)
  subst outs. unfold V in Bound. replace (Z.to_nat 64) with 64%nat in Bound by reflexivity.
  destruct (wcmm_sums l) as [|u1 [|u2 [|]]] eqn:SumsE;cbn [List.length] in Sums;try discriminate.
  destruct (tc_bind_two _ _ _ _ _ _ Bound) as [Hu1 [Hu2 K2]]. clear Bound.
  unfold wcmm_after_template in After.
  destruct (wcmm_after l) as [|a0 [|a1 [|a2 [|a3 [|]]]]];cbn [map] in After;try discriminate.
  injection After as A0 A1 A2 A3. cbn [fold_right] in R2. cbn [nth] in R2.
  assert (KE2:tc_keeps env e2) by (intros ? ? X;apply K2,KE,X).
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R2) as [f3 [e3 [m3 [_ [I3 R3]]]]];clear R2.
  destruct (wcm_index_step context cfg _ _ _ _ Add _ _ (r*slots) j e2 m2 _ _ Context A0
    ltac:(cbn;tauto) (KE2 _ _ Hpart) (KE2 _ _ Hj)
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia) I3) as [Hs [K3 ->]].
  cbn [tc_binary_value] in Hs.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R3) as [f4 [e4 [m4 [_ [I4 R4]]]]];clear R3.
  destruct (wcm_index_step context cfg _ _ _ _ Mul _ _ (r*slots+j) 2 e3 m2 _ _ Context A1
    ltac:(cbn;tauto) Hs (K3 _ _ (KE2 _ _ (Ix _ _ Pair ltac:(lia))))
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia) I4) as [Hs2 [K4 ->]].
  cbn [tc_binary_value] in Hs2.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R4) as [f5 [e5 [m5 [_ [I5 R5]]]]];clear R4.
  destruct (wcm_index_step context cfg _ _ _ _ Add _ _ ybase ((r*slots+j)*2) e4 m2 _ _ Context A2
    ltac:(cbn;tauto) (K4 _ _ (K3 _ _ (KE2 _ _ (Ix _ _ Ybase ltac:(lia))))) Hs2
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia) I5) as [Hi1 [K5 ->]].
  cbn [tc_binary_value] in Hi1.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R5) as [f6 [e6 [m6 [_ [I6 R6]]]]];clear R5.
  destruct (wcm_index_step context cfg _ _ _ _ Add _ _ (ybase+(r*slots+j)*2) 1 e5 m2 _ _ Context A3
    ltac:(cbn;tauto) Hi1 (K5 _ _ (K4 _ _ (K3 _ _ (KE2 _ _ (Ix _ _ (tgf_one _ _ _ Facts) ltac:(lia))))))
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia) I6) as [Hi2 [K6 ->]].
  cbn [tc_binary_value] in Hi2. clear I3 I4 I5 I6.
  assert (K26:tc_keeps e2 e6) by (intros ? ? X;apply K6,K5,K4,K3,X).
  assert (Pfst:wcmm_word (wcmm_pair_index r j)=fst (acc 64%nat)).
  { unfold wcmm_word,wcmm_pair_index. rewrite Z2Nat.id by lia.
    rewrite (proj2 (Z.ltb_ge (ybase+2*(r*slots+j)) ybase) ltac:(lia)).
    replace (ybase+2*(r*slots+j)-ybase) with (2*(r*slots+j)) by lia.
    replace (2*(r*slots+j)/2) with (r*slots+j) by (apply Z.div_unique with (r:=0);lia).
    replace (2*(r*slots+j) mod 2) with 0 by (apply Z.mod_unique with (q:=r*slots+j);lia).
    replace ((r*slots+j)/slots) with r by (apply Z.div_unique with (r:=j);lia).
    replace ((r*slots+j) mod slots) with j by (apply Z.mod_unique with (q:=r);lia). reflexivity. }
  assert (Psnd:wcmm_word (S (wcmm_pair_index r j))=snd (acc 64%nat)).
  { unfold wcmm_word,wcmm_pair_index. rewrite Nat2Z.inj_succ,Z2Nat.id by lia.
    rewrite (proj2 (Z.ltb_ge (Z.succ (ybase+2*(r*slots+j))) ybase) ltac:(lia)).
    replace (Z.succ (ybase+2*(r*slots+j))-ybase) with (2*(r*slots+j)+1) by lia.
    replace ((2*(r*slots+j)+1)/2) with (r*slots+j) by (apply Z.div_unique with (r:=1);lia).
    replace ((2*(r*slots+j)+1) mod 2) with 1 by (apply Z.mod_unique with (q:=r*slots+j);lia).
    replace ((r*slots+j)/slots) with r by (apply Z.div_unique with (r:=j);lia).
    replace ((r*slots+j) mod slots) with j by (apply Z.mod_unique with (q:=r);lia). reflexivity. }
  (* store s1 *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R6) as [f7 [e7 [m7 [_ [I7 R7]]]]];clear R6.
  unfold eval_instruction_in_context in I7;rewrite Context in I7;cbn [bind_execution] in I7.
  unfold lookup_runtime_view in I7;rewrite (K26 _ _ (KE2 _ _ Hout)) in I7;cbn [bind_execution] in I7.
  unfold lookup_binding in I7;rewrite (K26 _ _ Hu1) in I7;cbn [bind_execution] in I7.
  cbn [lookup_scalars] in I7;rewrite (K6 _ _ Hi1) in I7;cbn [bind_execution tc_word_binding] in I7.
  match type of I7 with context[eval_runtime_memref_store ?a' ?c' ?d' ?m'' ?v' ?x' ?is'] =>
    destruct (eval_runtime_memref_store a' c' d' m'' v' x' is') as [w1| | | |] eqn:Written1 end;
    cbn [bind_execution] in I7;try discriminate.
  injection I7 as <- <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written1)
    as [raw1 [alloc1 [Binding1 [_ [Present1 Stored1]]]]].
  injection Binding1 as <-. clear Written1.
  assert (W1:wcmm_writes out wcmm_payload [wcmm_pair_index r j] m2 w1).
  { apply (wcmm_writes_store _ _ _ alloc1);[exact Present1|]. rewrite Stored1.
    unfold wcmm_pair_index. rewrite Z2Nat.id by lia. unfold wcmm_payload. rewrite <-Pfst.
    replace (4*(ybase+(r*slots+j)*2)) with (4*(ybase+2*(r*slots+j))) by lia. unfold wcmm_pair_index.
    reflexivity. }
  (* store s2 *)
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R7) as [f8 [e8 [m8 [_ [I8 R8]]]]];clear R7.
  unfold eval_instruction_in_context in I8;rewrite Context in I8;cbn [bind_execution] in I8.
  unfold lookup_runtime_view in I8;rewrite (K26 _ _ (KE2 _ _ Hout)) in I8;cbn [bind_execution] in I8.
  unfold lookup_binding in I8;rewrite (K26 _ _ Hu2) in I8;cbn [bind_execution] in I8.
  cbn [lookup_scalars] in I8;rewrite Hi2 in I8;cbn [bind_execution tc_word_binding] in I8.
  match type of I8 with context[eval_runtime_memref_store ?a' ?c' ?d' ?m'' ?v' ?x' ?is'] =>
    destruct (eval_runtime_memref_store a' c' d' m'' v' x' is') as [w2| | | |] eqn:Written2 end;
    cbn [bind_execution] in I8;try discriminate.
  injection I8 as <- <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written2)
    as [raw2 [alloc2 [Binding2 [_ [Present2 Stored2]]]]].
  injection Binding2 as <-. clear Written2.
  assert (W2:wcmm_writes out wcmm_payload [S (wcmm_pair_index r j)] w1 w2).
  { apply (wcmm_writes_store _ _ _ alloc2);[exact Present2|]. rewrite Stored2.
    unfold wcmm_pair_index. rewrite Nat2Z.inj_succ,Z2Nat.id by lia. unfold wcmm_payload. rewrite <-Psnd.
    unfold wcmm_pair_index. replace (4*(ybase+(r*slots+j)*2+1)) with (4*Z.succ (ybase+2*(r*slots+j))) by lia.
    reflexivity. }
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ R8) as [_ ->].
  unfold wcmm_event_outputs. fold ys.
  change ([S (wcmm_pair_index r j);wcmm_pair_index r j]++rev ys) with ([S (wcmm_pair_index r j)]++([wcmm_pair_index r j]++rev ys)).
  apply (wcmm_writes_trans _ _ _ _ _ w1);[apply (wcmm_writes_trans _ _ _ _ _ m2);[exact W64|exact W1]|exact W2].
Qed.

(** ** The whole source *)
(** The two outer loops as a warp-fold kernel whose column region is the slot region. *)
Definition wcmm_owner_syntax : warp_fold_syntax :=
  {|wf_root:=wf_root c;wf_zero:=wf_zero c;wf_one:=wf_one c;wf_rows:=wf_rows c;wf_row:=wf_row c;
    wf_row_prefix:=wf_row_prefix c++wcmm_setup l;wf_columns:=wcmm_slots l;wf_column:=wcmm_slot l;wf_column_prefix:=[];
    wf_count:=wf_count c;wf_induction:=wf_induction c;wf_arguments:=wf_arguments c;wf_initial:=wf_initial c;
    wf_results:=wf_results c;wf_types:=wf_types c;wf_body:=wf_body c;wf_yields:=wf_yields c;wf_tail:=wf_tail c;
    wf_view:=wf_view c;wf_value:=wf_value c;wf_index:=wf_index c|}.
Lemma wcmm_kernel_owner : wcmm_kernel l=wf_kernel_with wcmm_owner_syntax (wcmm_slot_region l).
Proof. reflexivity. Qed.

(** The addresses the source writes: every [y] address of an active row, and the pair of every slot of an active
    row. *)
Definition wcmm_pairs :=
  flat_map (fun r:nat=>flat_map (fun j:nat=>[wcmm_pair_index (Z.of_nat r) (Z.of_nat j);S (wcmm_pair_index (Z.of_nat r) (Z.of_nat j))])
    (seq 0 (Z.to_nat slots))) (seq 0 (Z.to_nat rows)).
Definition wcmm_outputs := seq 0 (Z.to_nat (rows*plane))++wcmm_pairs.

(** The slots of an image reach its last pixel (WgmmaFoldFragments.wmf_slots_ok, at every image of a row). *)
Definition wcmm_slots_cover := forall r,0<=r<rows -> (r/oc+1)*plane<=64*(r/oc*plane/64+slots).

Lemma wcmm_indices_member lower count i : lower<=i<lower+Z.of_nat count -> In i (half_dot_iteration_indices lower count).
Proof.
  revert lower. induction count as [|count IH];intros lower R;cbn [half_dot_iteration_indices];[lia|].
  destruct (Z.eq_dec i lower) as [->|D];[left;reflexivity|right;apply IH;lia].
Qed.

Lemma wcmm_events_chain events before final alloc :
  wf_chain_with (fun _=>wcmm_slot_region l) wcmm_owner_syntax cfg context before events final ->
  forall root,wcm_root_bound (wf_root c) root ->
  root (tid_input base)=Some (FloatingMemrefBinding Binary32 xv) ->
  root (tid_weight base)=Some (FloatingMemrefBinding Binary32 wv) ->
  root (wmi_anchor ids)=Some (FloatingMemrefBinding Binary32 av) ->
  root (wf_view c)=Some (FloatingMemrefBinding Binary32 ov) ->
  Forall (wf_event_capture wcmm_owner_syntax context root) events ->
  Forall (fun e=>0<=wf_event_row e<rows /\ 0<=wf_event_column e<slots) events ->
  subgroup_unchanged_inputs out before snap -> before out=Some alloc ->
  wcmm_writes out wcmm_payload
    (flat_map (fun e=>wcmm_event_outputs (wf_event_row e) (wf_event_column e)) (rev events)) before final.
Proof.
  intros Chain root Root Hx Hw Ha Hout. revert alloc.
  induction Chain as [before|event following final Exec Tail IH];intros alloc Captures Bounds Frame Present.
  - apply (wcmm_writes_nil _ _ _ alloc),Present.
  - inversion Captures as [|? ? Capture Captures'];subst. inversion Bounds as [|? ? [RowB ColB] Bounds'];subst.
    set (r:=wf_event_row event) in *. set (j:=wf_event_column event) in *.
    unfold wf_event_capture,wf_column_capture in Capture. fold r j in Capture.
    destruct (bind_fresh root (wf_row wcmm_owner_syntax) (ScalarBinding (make_bits Index64 Index r))) as [entered| | | |]
      eqn:Enter;cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix wcmm_owner_syntax) entered) as [rowenv| | | |] eqn:RowRun;
      cbn [bind_execution] in Capture;try discriminate.
    destruct Sizes as [Rows [Big [Below [Pairs Cands]]]].
    assert (N3:0<=rows*plane) by (apply Z.mul_nonneg_nonneg;[lia|unfold plane;lia]).
    assert (RowsP:rows*1<=rows*plane) by (apply Z.mul_le_mono_nonneg_l;[lia|
      pose proof (tg_out_plane_positive s (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)));unfold plane;lia]).
    assert (RHalf:0<=r<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    assert (JHalf:0<=j<scalar_half Index64 Index).
    { change (scalar_half Index64 Index) with 9223372036854775808.
      assert (slots*1<=slots*plane) by (apply Z.mul_le_mono_nonneg_l;[lia|
        pose proof (tg_out_plane_positive s (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)));unfold plane;lia]).
      lia. }
    pose proof (tc_keeps_fresh _ _ _ _ Enter) as KE.
    pose proof (tc_fresh _ _ _ _ Enter) as Hr. rewrite tc_index_value in Hr by exact RHalf.
    destruct (wcmm_row_eval rows entered rowenv r (wcm_root_keep _ _ _ Root KE) Sizes ltac:(lia) Hr RowRun)
      as [KR [Hbase [Hwbase [Hobase [Hch [Himage [Hnext [Hfirst Hpart]]]]]]]].
    pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
    pose proof (tc_fresh _ _ _ _ Capture) as Hj. rewrite tc_index_value in Hj by exact JHalf.
    assert (Keep:tc_keeps root (wf_event_env event)) by (intros ? ? X;apply KC,KR,KE,X).
    assert (Ready:wcmm_slot_ready (wf_event_env event) r j).
    { split;[exact (wcm_root_keep _ _ _ Root Keep)|].
      repeat split;first [apply KC;assumption|exact Hj|apply Keep;assumption|apply KC,KR,Hr]. }
    pose proof (wcmm_slot_event _ _ _ _ r j alloc Ready ltac:(lia) ltac:(lia) Frame Present Exec) as First.
    destruct First as [a1 [P1 [[last [L1 [H1 C1]]] F1]]] eqn:FirstE.
    assert (Frame':subgroup_unchanged_inputs out (wf_event_after event) snap)
      by (intros other D;rewrite F1 by exact D;apply Frame,D).
    specialize (IH last Captures' Bounds' Frame' L1).
    cbn [rev]. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
    eapply wcmm_writes_trans;[exact First|exact IH].
Qed.

Lemma wcmm_cover events :
  wcmm_slots_cover ->
  map (fun event=>(wf_event_row event,wf_event_column event)) events=
  flat_map (fun row=>map (fun column=>(row,column)) (half_dot_iteration_indices 0 (Z.to_nat slots)))
    (half_dot_iteration_indices 0 (Z.to_nat rows)) ->
  forall o,In o (flat_map (fun e=>wcmm_event_outputs (wf_event_row e) (wf_event_column e)) (rev events)) <->
    In o wcmm_outputs.
Proof.
  intros SlotsCover Coordinates o.
  destruct Sizes as [Rows [Big [Below [Pairs Cands]]]].
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_out_plane_positive s Shape) as Plane0. pose proof (tgs_oc _ Shape) as OcR.
  unfold tg_channel_limit in OcR.
  assert (Oc0:0<oc) by (unfold oc;lia). assert (P0:0<plane) by (unfold plane;lia).
  destruct (wcmm_source_fields _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [SP _]]]]]]]]]]]]]]].
  pose proof (wf_event_bounds events rows slots Rows ltac:(lia) Coordinates) as Bounds.
  unfold wcmm_outputs,wcmm_pairs. rewrite in_app_iff,in_flat_map. split.
  - intros [e [Member Out]]. apply in_rev in Member.
    destruct (proj1 (Forall_forall _ _) Bounds e Member) as [RB JB].
    set (r:=wf_event_row e) in *. set (j:=wf_event_column e) in *.
    unfold wcmm_event_outputs in Out. rewrite in_app_iff in Out. destruct Out as [Pair|Y].
    + right. apply in_flat_map. exists (Z.to_nat r). split;[apply in_seq;lia|]. apply in_flat_map. exists (Z.to_nat j).
      split;[apply in_seq;lia|]. rewrite !Z2Nat.id by lia.
      destruct Pair as [E|[E|[]]];subst o;[right;left|left];reflexivity.
    + left. apply in_rev in Y. unfold wcmm_ys in Y. apply in_map_iff in Y as [k [E K]]. subst o. apply in_seq.
      set (x:=64*Z.of_nat (wcmm_tile r j)+Z.of_nat k).
      assert (M:0<=x mod plane<plane) by (apply Z.mod_pos_bound;lia).
      assert (RP:(r+1)*plane<=rows*plane) by (apply Z.mul_le_mono_nonneg_r;lia).
      assert (0<=r*plane) by (apply Z.mul_nonneg_nonneg;lia). lia.
  - rewrite in_flat_map. intros [Y|[r' [R' Pair]]].
    + apply in_seq in Y as [_ Y]. cbn [Nat.add] in Y.
      set (i:=Z.of_nat o). assert (I:0<=i<rows*plane) by (unfold i;lia).
      set (r:=i/plane). set (p:=i mod plane).
      assert (Ip:i=r*plane+p) by (unfold r,p;rewrite Z.mul_comm;apply Z.div_mod;lia).
      assert (Pp:0<=p<plane) by (apply Z.mod_pos_bound;lia).
      assert (R:0<=r<rows) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
      set (image:=r/oc*plane).
      assert (Im0:0<=image) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos|];lia).
      pose proof (SlotsCover r R) as Cov. fold image in Cov. rewrite Z.mul_add_distr_r,Z.mul_1_l in Cov. fold image in Cov.
      set (j:=(image+p)/64-image/64).
      assert (Lo:image/64<=(image+p)/64) by (apply Z.div_le_mono;lia).
      assert (Hi:(image+p)/64<image/64+slots) by (apply Z.div_lt_upper_bound;lia).
      assert (J:0<=j<slots) by (unfold j;lia).
      assert (Pair:In (r,j) (map (fun event=>(wf_event_row event,wf_event_column event)) events)).
      { rewrite Coordinates. apply in_flat_map. exists r. split;[apply wcmm_indices_member;lia|].
        apply in_map_iff. exists j. split;[reflexivity|apply wcmm_indices_member;lia]. }
      apply in_map_iff in Pair as [e [E Member]]. injection E as Er Ej.
      exists e. split;[apply (proj1 (in_rev _ _));exact Member|]. rewrite Er,Ej. unfold wcmm_event_outputs. apply in_app_iff;right.
      apply (proj1 (in_rev _ _)). unfold wcmm_ys. apply in_map_iff.
      assert (I64:0<=image/64) by (apply Z.div_pos;lia).
      assert (T:Z.of_nat (wcmm_tile r j)=(image+p)/64)
        by (unfold wcmm_tile;fold image;rewrite Z2Nat.id by lia;unfold j;lia).
      pose proof (Z.mul_div_le (image+p) 64 ltac:(lia)) as Dl.
      pose proof (Z.mod_pos_bound (image+p) 64 ltac:(lia)) as Dm. pose proof (Z.div_mod (image+p) 64 ltac:(lia)) as Dd.
      exists (Z.to_nat (image+p-64*((image+p)/64))). split.
      * rewrite T,Z2Nat.id by lia. replace (64*((image+p)/64)+(image+p-64*((image+p)/64))) with (image+p) by lia.
        unfold image. replace ((r/oc*plane+p) mod plane) with p by (apply Z.mod_unique with (q:=r/oc);lia).
        rewrite <-Ip. unfold i. rewrite Nat2Z.id. reflexivity.
      * apply in_seq. lia.
    + apply in_seq in R'. apply in_flat_map in Pair as [j' [J' Pair]]. apply in_seq in J'.
      set (r:=Z.of_nat r') in *. set (j:=Z.of_nat j') in *.
      assert (PairC:In (r,j) (map (fun event=>(wf_event_row event,wf_event_column event)) events)).
      { rewrite Coordinates. apply in_flat_map. exists r. split;[apply wcmm_indices_member;lia|].
        apply in_map_iff. exists j. split;[reflexivity|apply wcmm_indices_member;lia]. }
      apply in_map_iff in PairC as [e [E Member]]. injection E as Er Ej.
      exists e. split;[apply (proj1 (in_rev _ _));exact Member|]. rewrite Er,Ej. unfold wcmm_event_outputs. apply in_app_iff;left.
      destruct Pair as [E|[E|[]]];subst o;[right;left|left];reflexivity.
Qed.

Theorem wcmm_source_kernel_bytes env fuel returned final alloc :
  wcmm_slots_cover ->
  env (wf_rows c)=Some (ScalarBinding (Bits Index rows)) ->
  env (tid_input base)=Some (FloatingMemrefBinding Binary32 xv) ->
  env (tid_weight base)=Some (FloatingMemrefBinding Binary32 wv) ->
  env (wmi_anchor ids)=Some (FloatingMemrefBinding Binary32 av) ->
  env (wf_view c)=Some (FloatingMemrefBinding Binary32 ov) ->
  snap out=Some alloc ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wcmm_kernel l) env snap=Returned (returned,final) ->
  returned=[] /\ byte_memory_equiv final (subgroup_output_memory snap out alloc
    (warp_fold_reference_cells wcmm_payload wcmm_outputs (allocation_cells alloc))).
Proof.
  intros SlotsCover RowsArg X W A O Present Run.
  rewrite wcmm_kernel_owner in Run. unfold wf_kernel_with in Run.
  pose proof (tgf_root _ _ _ Facts) as Constants.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ Constants) Run)
    as [remaining [root [Prefix Tail]]].
  assert (Root:wcm_root_bound (wf_root c) root) by exact (tc_root_prefix _ _ _ _ Context Constants Prefix).
  pose proof (tc_pure_keeps _ _ _ _ Prefix) as Keep.
  pose proof (wcmm_root_index _ Root) as Ix.
  pose proof Sizes as [Rows [Big [_ [_ Cands]]]].
  destruct (wcmm_source_fields _ _ _ _ _ _ Check) as [_ [NF [Setup [_ [_ [_ [_ [_ [_ [_ [_ [SlotsC [_ [_ [SP _]]]]]]]]]]]]]]].
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_out_plane_positive s Shape) as Plane0.
  assert (N3:rows*1<=rows*plane) by (apply Z.mul_le_mono_nonneg_l;unfold plane;lia).
  assert (S3:slots*1<=slots*plane) by (apply Z.mul_le_mono_nonneg_l;unfold plane;lia).
  assert (Pure:forallb pure_prefix_instruction (wf_row_prefix wcmm_owner_syntax)=true).
  { change (forallb pure_prefix_instruction (wf_row_prefix c++wcmm_setup l)=true).
    assert (Erase:forall li,forallb pure_prefix_instruction (map tc_erase li)=forallb pure_prefix_instruction li).
    { induction li as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite forallb_app,<-Erase,<-(Erase (wcmm_setup l)),(tgf_row _ _ _ Facts),Setup. reflexivity. }
  destruct (wf_kernel_tail_events_with (fun _=>wcmm_slot_region l) wcmm_owner_syntax cfg context root remaining snap
    returned final rows slots Context Pure
    (Ix _ _ (tgf_zero _ _ _ Facts) ltac:(lia)) (Ix _ _ (tgf_one _ _ _ Facts) ltac:(lia)) (Keep _ _ RowsArg)
    ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
    (Ix _ _ SlotsC ltac:(lia)) ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) Tail)
    as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds events rows slots Rows ltac:(lia) Coordinates) as Bounds.
  pose proof (wcmm_events_chain events snap final alloc Chain root Root (Keep _ _ X) (Keep _ _ W) (Keep _ _ A)
    (Keep _ _ O) Captures Bounds ltac:(intros other D;reflexivity) Present) as Writes.
  split;[exact Returned|].
  apply (wcmm_writes_equiv _ _ _ _ _ _ _ wcmm_payload_length Present Writes).
  apply wcmm_cover;assumption.
Qed.
End Run.
End Kernel.
