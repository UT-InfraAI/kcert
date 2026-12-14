(** The complete batched product source kernel (#1688): the caller memory with output word [b*SC + m*N + n] of every
    active batch replaced by its declared chain over the caller's initial A and B words, and nothing else changed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCoverage SubgroupSourceKernel I32SubgroupMemory SubgroupCallerViews SubgroupContractInputs
 SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage SerialOutputFoldSourceFocus.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourceFacts
 GemmSourcePrefix GemmSourceEvent GemmSourceKernel.
From Kcert.Analyses.tf32bmm Require Import BmmSourceTemplate BmmSourceValues BmmSourceLeaf.
Import ListNotations.
Open Scope Z_scope.

(** ** Output effects: a list of positions written with their payload, in order *)
Definition bm_effect output payload (outputs:list nat) (before after:byte_memory) :=
  forall allocation,before output=Some allocation ->
  exists last,after output=Some last /\ allocation_header last=allocation_header allocation /\
  (forall address,allocation_cells last address=warp_fold_reference_cells payload (rev outputs) (allocation_cells allocation) address) /\
  forall other,other<>output -> after other=before other.
Lemma bm_effect_nil : forall output payload memory,bm_effect output payload [] memory memory.
Proof. intros output payload memory allocation Present;exists allocation;repeat split;exact Present. Qed.
Lemma bm_reference_cells_same : forall payload outputs first second,(forall address,first address=second address) ->
  forall address,warp_fold_reference_cells payload outputs first address=warp_fold_reference_cells payload outputs second address.
Proof.
  intros payload outputs;induction outputs as [|head rest IH];intros first second Same address;[apply Same|].
  cbn [warp_fold_reference_cells];unfold write_bytes;rewrite (IH first second Same address);reflexivity.
Qed.
Lemma bm_effect_app : forall output payload first second before middle after,
  bm_effect output payload first before middle -> bm_effect output payload second middle after ->
  bm_effect output payload (first++second) before after.
Proof.
  intros output payload first second before middle after First Second allocation Present.
  destruct (First _ Present) as [mid [Mid [Header1 [Cells1 Frame1]]]].
  destruct (Second _ Mid) as [last [Last [Header2 [Cells2 Frame2]]]].
  exists last;split;[exact Last|split;[congruence|split]].
  - intros address;rewrite Cells2,rev_app_distr,wf_reference_cells_append.
    apply bm_reference_cells_same;exact Cells1.
  - intros other Different;rewrite (Frame2 _ Different);apply Frame1;exact Different.
Qed.

(** ** Output positions *)
Definition bm_position d (idx:nat) : nat :=
  let slice:=bd_m d*bd_n d in Z.to_nat (Z.of_nat idx/slice*bd_sc d+Z.of_nat idx mod slice).
(** The word at position [p]: the batch, row and column are recovered from [p]. *)
Definition bm_word_at d arith (a bw:Z->Z) (p:nat) :=
  let z:=Z.of_nat p in let slot:=z mod bd_sc d in bm_chain d arith a bw (z/bd_sc d) (slot/bd_n d) (slot mod bd_n d).
Lemma bm_split_position : forall d b m n,0<=b -> 0<=m<bd_m d -> 0<=n<bd_n d -> bd_m d*bd_n d<=bd_sc d ->
  let p:=bd_c_index d b m n in p/bd_sc d=b /\ p mod bd_sc d=m*bd_n d+n /\ (m*bd_n d+n)/bd_n d=m /\ (m*bd_n d+n) mod bd_n d=n.
Proof.
  intros d b m n B M N Sc p;pose proof (bd_flat_range d m n M N) as Flat;unfold p,bd_c_index.
  split;[symmetry;apply Z.div_unique with (r:=m*bd_n d+n);lia|].
  split;[symmetry;apply Z.mod_unique with (q:=b);lia|].
  split;[symmetry;apply Z.div_unique with (r:=n);lia|symmetry;apply Z.mod_unique with (q:=m);lia].
Qed.
Lemma bm_word_at_index : forall d arith a bw b m n,0<=b -> 0<=m<bd_m d -> 0<=n<bd_n d -> bd_m d*bd_n d<=bd_sc d ->
  bm_word_at d arith a bw (Z.to_nat (bd_c_index d b m n))=bm_chain d arith a bw b m n.
Proof.
  intros d arith a bw b m n B M N Sc;destruct (bm_split_position d b m n B M N Sc) as [Pb [Ps [Pm Pn]]].
  pose proof (bd_flat_range d m n M N) as Flat.
  assert (0<=b*bd_sc d) by (apply Z.mul_nonneg_nonneg;lia).
  assert (P0:0<=bd_c_index d b m n) by (unfold bd_c_index;lia).
  unfold bm_word_at;cbv zeta;rewrite (Z2Nat.id _ P0),Pb,Ps,Pm,Pn;reflexivity.
Qed.
Lemma bm_chain_ext : forall d arith a bw a' bw' b m n,(forall i,a i=a' i) -> (forall i,bw i=bw' i) ->
  bm_chain d arith a bw b m n=bm_chain d arith a' bw' b m n.
Proof. intros d arith a bw a' bw' b m n A B;unfold bm_chain;apply tc_zfold_ext;intros t acc;unfold bm_step;rewrite A,B;reflexivity. Qed.

(** The positions of one event of the two outer loops. *)
Definition bm_event_outputs nest d (b j:Z) : list nat := match bn_inner nest with
  | None=>[Z.to_nat (b*bd_sc d+j)]
  | Some _=>map (fun n=>Z.to_nat (b*bd_sc d+(j*bd_n d+Z.of_nat n))) (seq 0 (Z.to_nat (bd_n d))) end.
Definition bm_outer_columns nest d := match bn_inner nest with None=>bd_m d*bd_n d | Some _=>bd_m d end.

Lemma bm_flat_map_ext_in : forall (A B:Type) (f h:A->list B) xs,(forall x,In x xs -> f x=h x) -> flat_map f xs=flat_map h xs.
Proof. intros A B f h xs;induction xs;intros Same;[reflexivity|cbn].
  rewrite (Same a (or_introl eq_refl)),IHxs by (intros x Member;apply Same;right;exact Member);reflexivity.
Qed.
Lemma bm_flat_map_nested : forall (A B C:Type) (f:B->list C) (h:A->list B) xs,flat_map f (flat_map h xs)=flat_map (fun x=>flat_map f (h x)) xs.
Proof. intros A B C f h xs;induction xs;[reflexivity|cbn;rewrite flat_map_app,IHxs;reflexivity]. Qed.
Lemma bm_position_slot : forall d (b slot:nat),0<bd_m d -> 0<bd_n d -> Z.of_nat slot<bd_m d*bd_n d ->
  bm_position d (b*(Z.to_nat (bd_m d)*Z.to_nat (bd_n d))+slot)=Z.to_nat (Z.of_nat b*bd_sc d+Z.of_nat slot).
Proof.
  intros d b slot M N Slot;unfold bm_position;cbv zeta.
  rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,!Z2Nat.id by lia.
  rewrite Z.div_add_l,(Z.div_small (Z.of_nat slot)),Z.add_0_r by lia.
  replace ((Z.of_nat b*(bd_m d*bd_n d)+Z.of_nat slot) mod (bd_m d*bd_n d)) with (Z.of_nat slot);[reflexivity|].
  apply Z.mod_unique with (q:=Z.of_nat b);lia.
Qed.
(** The two outer loops visit exactly the positions of [0 .. batches*M*N - 1]. *)
Lemma bm_coverage : forall nest d batches,0<=batches -> 0<bd_m d -> 0<bd_n d ->
  flat_map (fun p=>bm_event_outputs nest d (fst p) (snd p))
    (flat_map (fun b=>map (fun j=>(b,j)) (half_dot_iteration_indices 0 (Z.to_nat (bm_outer_columns nest d))))
      (half_dot_iteration_indices 0 (Z.to_nat batches)))=
  map (bm_position d) (seq 0 (Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d))).
Proof.
  intros nest d batches B M N.
  change 0 with (Z.of_nat 0);rewrite !subgroup_source_z_indices,bm_flat_map_nested,subgroup_flat_map_map.
  rewrite <-Nat.mul_assoc;change 0%nat with (0*(Z.to_nat (bd_m d)*Z.to_nat (bd_n d)))%nat at 3.
  rewrite <-subgroup_flat_rectangle_seq,subgroup_map_flat_map.
  apply flat_map_ext;intros b;rewrite map_map,subgroup_flat_map_map,map_map;cbn [fst snd].
  unfold bm_event_outputs,bm_outer_columns;destruct (bn_inner nest).
  - change 0%nat with (0*Z.to_nat (bd_n d))%nat at 3.
    rewrite <-subgroup_flat_rectangle_seq,subgroup_map_flat_map.
    apply bm_flat_map_ext_in;intros m Hm;apply in_seq in Hm;rewrite map_map;apply map_ext_in;intros n Hn;apply in_seq in Hn.
    assert (Z.of_nat m*bd_n d<=(bd_m d-1)*bd_n d) by (apply Z.mul_le_mono_nonneg_r;lia).
    rewrite bm_position_slot by lia;f_equal;f_equal;lia.
  - rewrite Z2Nat.inj_mul by lia.
    assert (Single:forall xs,(forall x,In x xs -> (x<Z.to_nat (bd_m d)*Z.to_nat (bd_n d))%nat) ->
      flat_map (fun j=>[Z.to_nat (Z.of_nat b*bd_sc d+Z.of_nat j)]) xs=
      map (fun j=>bm_position d (b*(Z.to_nat (bd_m d)*Z.to_nat (bd_n d))+j)%nat) xs).
    { induction xs as [|x xs IH];intros Small;[reflexivity|cbn [flat_map map app]].
      rewrite IH by (intros;apply Small;right;assumption);f_equal;symmetry;apply bm_position_slot;[lia|lia|].
      specialize (Small x (or_introl eq_refl));nia. }
    apply Single;intros x Hx;apply in_seq in Hx;lia.
Qed.

Section Kernel.
Variable nest:bm_nest.
Variable body:bm_body.
Variable arith:gt_arithmetic.
Variable d:bm_dims.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable cap ea eb ec:Z.
Hypothesis Facts:bm_facts nest body arith d.
Hypothesis Sizes:bd_sizes d cap ea eb ec.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Hypothesis AView:subgroup_caller_fp32_viewb parameters (bb_a body)=true.
Hypothesis BView:subgroup_caller_fp32_viewb parameters (bb_b body)=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view (bn_syntax nest))=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position [bb_a body;bb_b body]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view (bn_syntax nest),ty).
Let cols:=bd_n d.
Let g:=bd_g d.

Definition bm_source_payload snapshot aview bview (p:nat) := encode_integer (config_byte_order cfg) Store32
  (bm_word_at d arith (tc_load_word cfg context snapshot aview) (tc_load_word cfg context snapshot bview) p).

(** What the root environment provides to every later environment. *)
Record bm_root_ready snapshot aview bview oview (root:runtime_environment) : Prop := {
  brr_syms:forall b m n k,bs_ok g (bm_root_syms nest cols g) b m n k root;
  brr_initial:forall init,wf_initial (bn_syntax nest)=[init] -> root init=Some (FloatingBinding (FloatBits Binary32 0));
  brr_words:gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split (bm_arith_ids body))) root;
  brr_a:root (bb_a body)=Some (FloatingMemrefBinding Binary32 aview);
  brr_b:root (bb_b body)=Some (FloatingMemrefBinding Binary32 bview);
  brr_c:root (wf_view (bn_syntax nest))=Some (FloatingMemrefBinding Binary32 oview);
  brr_element:view_element oview=Store32;brr_offset:view_offset oview=0;brr_strides:view_strides oview=[1];
  brr_a_apart:view_allocation aview<>view_allocation oview;brr_b_apart:view_allocation bview<>view_allocation oview;
  brr_present:exists allocation,(snapshot:byte_memory) (view_allocation oview)=Some allocation}.

Lemma bm_leaf_effect : forall snapshot aview bview oview root parent fuel memory after b m n,
  bm_root_ready snapshot aview bview oview root -> tc_keeps root parent ->
  0<=b<cap -> 0<=m<bd_m d -> 0<=n<bd_n d ->
  bs_ok g (bm_entry_syms nest cols g) b m n 0 parent ->
  subgroup_unchanged_inputs (view_allocation oview) memory snapshot ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region (bn_syntax nest)) parent memory=Returned ([],after) ->
  bm_effect (view_allocation oview) (bm_source_payload snapshot aview bview) [Z.to_nat (bd_c_index d b m n)] memory after /\
  subgroup_unchanged_inputs (view_allocation oview) after snapshot.
Proof.
  intros snapshot aview bview oview root parent fuel memory after b m n Ready Keep B M N Ok Frame Run;destruct Ready.
  destruct (bm_leaf_store nest body arith d cfg context cap ea eb ec Facts Sizes Context parent fuel memory after b m n aview bview oview
    B M N Ok (bs_ok_keeps _ _ _ _ _ _ _ _ (brr_syms0 b m n 0) Keep) (fun init E=>Keep _ _ (brr_initial0 init E))
    (fun E=>tc_word_constants_keep _ _ _ (brr_words0 E) Keep) (Keep _ _ brr_a0) (Keep _ _ brr_b0) (Keep _ _ brr_c0)
    brr_element0 brr_offset0 brr_strides0 Run) as [allocation [Present Written]].
  split.
  - intros actual Actual;rewrite Present in Actual;injection Actual as <-.
    eexists;split;[rewrite Written;apply replace_allocation_same|split;[reflexivity|split]].
    + intros address;cbn [rev app warp_fold_reference_cells allocation_cells with_cells].
      rewrite Z2Nat.id by (pose proof (bd_c_index_range _ _ _ _ _ _ _ _ Sizes B M N);lia).
      unfold bm_source_payload;rewrite bm_word_at_index by (destruct Sizes;lia).
      erewrite (bm_chain_ext d arith (tc_load_word cfg context memory aview) (tc_load_word cfg context memory bview));[reflexivity| |];
        intros i;apply tc_load_word_frame,Frame;assumption.
    + intros other Different;rewrite Written;apply replace_allocation_other;exact Different.
  - intros other Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
    apply Frame;exact Different.
Qed.

(** The column loop of the four-loop form. *)
Lemma bm_inner_effect : forall snapshot aview bview oview root inner local fuel b m lower upper memory entries final,
  bn_inner nest=Some inner -> bm_root_ready snapshot aview bview oview root -> tc_keeps root local ->
  0<=b<cap -> 0<=m<bd_m d -> 0<=lower -> upper<=bd_n d ->
  (forall n,bs_ok g (bs_run cols g (bm_column_syms nest cols g) (bi_prefix inner)) b m n 0 local) ->
  subgroup_unchanged_inputs (view_allocation oview) memory snapshot ->
  empty_source_loop_trace Index64 (empty_source_region_body fuel Index64 cfg context local (bi_column inner)
    (wf_column_region (bn_syntax nest))) lower upper memory entries final ->
  bm_effect (view_allocation oview) (bm_source_payload snapshot aview bview)
    (map (fun n=>Z.to_nat (bd_c_index d b m n)) (map source_entry_index entries)) memory final /\
  subgroup_unchanged_inputs (view_allocation oview) final snapshot.
Proof.
  intros snapshot aview bview oview root inner local fuel b m lower upper memory entries final Inner Ready Keep B M Lower Upper Ok Frame Trace.
  revert Lower Upper Frame.
  induction Trace as [lower upper memory Inactive|lower upper memory next following final Active Range Run Trace IH];intros Lower Upper Frame.
  - split;[apply bm_effect_nil|exact Frame].
  - assert (N:0<=lower<bd_n d) by lia.
    unfold empty_source_region_body in Run;cbn [bind_runtime_values] in Run.
    destruct (bind_fresh local (bi_column inner) (ScalarBinding (make_bits Index64 Index lower))) as [parent| | | |] eqn:Bound;
      cbn [bind_execution bind_runtime_values] in Run;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Bound) as KB.
    assert (OkEntry:bs_ok g (bm_entry_syms nest cols g) b m lower 0 parent).
    { unfold bm_entry_syms;rewrite Inner;apply bs_ok_cons;[exact (bs_ok_keeps _ _ _ _ _ _ _ _ (Ok lower) KB)|].
      rewrite (tc_fresh _ _ _ _ Bound);unfold bm_bits,bl_value,bl_col;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];do 3 f_equal;ring. }
    destruct (bm_leaf_effect snapshot aview bview oview root parent fuel memory next b m lower Ready
      (tc_keeps_trans _ _ _ Keep KB) B M N OkEntry Frame Run) as [First FrameNext].
    destruct (IH ltac:(lia) Upper FrameNext) as [Rest FrameFinal].
    split;[|exact FrameFinal].
    cbn [map source_entry_index].
    exact (bm_effect_app _ _ [_] _ _ _ _ First Rest).
Qed.

(** One event of the two outer loops. *)
Lemma bm_event_effect : forall snapshot aview bview oview root event,
  bm_root_ready snapshot aview bview oview root -> wf_event_capture (bn_syntax nest) context root event ->
  0<=wf_event_row event<cap -> 0<=wf_event_column event<bm_outer_columns nest d ->
  subgroup_unchanged_inputs (view_allocation oview) (wf_event_before event) snapshot ->
  wf_event_exec_with (bm_output_region (bn_inner nest)) (bn_syntax nest) cfg context event ->
  bm_effect (view_allocation oview) (bm_source_payload snapshot aview bview)
    (bm_event_outputs nest d (wf_event_row event) (wf_event_column event)) (wf_event_before event) (wf_event_after event) /\
  subgroup_unchanged_inputs (view_allocation oview) (wf_event_after event) snapshot.
Proof.
  intros snapshot aview bview oview root event Ready Capture B J Frame Run.
  unfold wf_event_capture,wf_column_capture in Capture;set (b:=wf_event_row event) in *;set (j:=wf_event_column event) in *.
  destruct (bind_fresh root (wf_row (bn_syntax nest)) (ScalarBinding (make_bits Index64 Index b))) as [entered| | | |] eqn:Entered;
    cbn [bind_execution] in Capture;try discriminate.
  destruct (eval_pure_prefix Index64 context (wf_row_prefix (bn_syntax nest)) entered) as [rowenv| | | |] eqn:RowEnv;
    cbn [bind_execution] in Capture;try discriminate.
  set (parent:=wf_event_env event) in *.
  pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE;pose proof (tc_pure_keeps _ _ _ _ RowEnv) as KR;
    pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
  assert (Keep:tc_keeps root parent) by (intros id value Known;apply KC,KR,KE,Known).
  assert (Origin:bm_atoms_ok cols g b 0 0) by (apply (bm_atoms_of _ _ _ _ _ b 0 0 Sizes B);destruct Sizes;lia).
  assert (OkRow:forall m n,bs_ok g (bm_row_syms nest cols g) b m n 0 rowenv).
  { intros m n;apply (bs_frozen_ok bl_batchb g _ b 0 0 0 b m n 0 rowenv (bmf_row_frozen _ _ _ _ Facts)
      ltac:(intros x E;apply bl_batchb_value;exact E)).
    unfold bm_row_syms;refine (bs_run_ok _ _ _ _ _ _ _ _ _ _ _ Context Origin _ RowEnv).
    apply bs_ok_cons;[exact (bs_ok_keeps _ _ _ _ _ _ _ _ (brr_syms _ _ _ _ _ Ready b 0 0 0) KE)|].
    rewrite (tc_fresh _ _ _ _ Entered);unfold bm_bits,bl_value,bl_batch;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];do 3 f_equal;ring. }
  unfold wf_event_exec_with in Run;fold parent in Run;unfold bm_outer_columns in J;unfold bm_event_outputs.
  destruct (bn_inner nest) as [inner|] eqn:Inner;cbn [bm_output_region] in Run.
  - (* a row event: its prefix, then the column loop *)
    pose proof (bmf_inner _ _ _ _ Facts) as InnerFacts;unfold bm_inner_facts in InnerFacts;cbv zeta in InnerFacts;rewrite Inner in InnerFacts.
    destruct InnerFacts as [Scalars [_ [Columns Frozen]]].
    destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (bm_scalars_pure _ Scalars) Run) as [f1 [local [Local Loop]]];clear Run.
    pose proof (tc_pure_keeps _ _ _ _ Local) as KL.
    assert (Row:bm_atoms_ok cols g b j 0) by (apply (bm_atoms_of _ _ _ _ _ b j 0 Sizes B J);destruct Sizes;lia).
    assert (OkLocal:forall n,bs_ok g (bs_run cols g (bm_column_syms nest cols g) (bi_prefix inner)) b j n 0 local).
    { intros n;apply (bs_frozen_ok bl_rowb g _ b j 0 0 b j n 0 local Frozen ltac:(intros x E;apply bl_rowb_value;exact E)).
      refine (bs_run_ok _ _ _ _ _ _ _ _ _ _ _ Context Row _ Local).
      unfold bm_column_syms;rewrite Inner;apply bs_ok_cons;[exact (bs_ok_keeps _ _ _ _ _ _ _ _ (OkRow j 0) KC)|].
      rewrite (tc_fresh _ _ _ _ Capture);unfold bm_bits,bl_value,bl_row;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];do 3 f_equal;ring. }
    assert (KRL:tc_keeps root local) by exact (tc_keeps_trans _ _ _ Keep KL).
    assert (Constant:forall id c,In (id,bl_const c) (bm_root_syms nest cols g) -> 0<=c<bd_limit ->
      local id=Some (ScalarBinding (Bits Index c))).
    { intros id c Member Range;apply KRL;rewrite (brr_syms _ _ _ _ _ Ready 0 0 0 0 _ _ Member).
      unfold bl_value,bl_const;cbn [bl_b bl_q bl_m bl_n bl_k bl_c].
      replace (0*0+0*(0/g)+0*0+0*0+0*0+c) with c by ring;rewrite bm_bits_small by exact Range;reflexivity. }
    assert (NR:0<cols<bd_limit) by (destruct Origin;lia).
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Loop) as [f2 [after [state [_ [For End]]]]];clear Loop.
    destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ Memory];subst state.
    pose proof (subgroup_source_bounds_known local _ _ _ cols (Constant _ _ (bmf_zero _ _ _ _ Facts) ltac:(unfold bd_limit;lia))
      (Constant _ _ Columns ltac:(lia)) (Constant _ _ (bmf_one _ _ _ _ Facts) ltac:(unfold bd_limit;lia))
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold bd_limit in NR;lia)) as Bounds.
    destruct (subgroup_source_unit_for_run Index64 cfg context f2 local (wf_event_before event) _ _ _ _ [] [] [] [] []
      _ 0 cols after (wf_event_after event) Bounds eq_refl For) as [out [Runtime _]].
    destruct (collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime) as [_ [entries Collected]].
    destruct (collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected) as [_ [Trace Indices]].
    destruct (bm_inner_effect snapshot aview bview oview root inner local f2 b j 0 cols (wf_event_before event) entries (wf_event_after event)
      Inner Ready KRL B J ltac:(lia) ltac:(unfold cols;lia) OkLocal Frame Trace) as [Effect FrameFinal].
    split;[|exact FrameFinal].
    rewrite Indices,Z.sub_0_r in Effect;change 0 with (Z.of_nat 0) in Effect at 1;rewrite subgroup_source_z_indices,map_map in Effect.
    exact Effect.
  - (* a flattened event *)
    assert (N0:0<bd_n d) by (destruct Sizes;lia).
    pose proof (Z.div_mod j (bd_n d) ltac:(lia)) as Split;pose proof (Z.mod_pos_bound j (bd_n d) N0) as ModRange.
    assert (DivRange:0<=j/bd_n d<bd_m d) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
    assert (Ok:bs_ok g (bm_entry_syms nest cols g) b (j/bd_n d) (j mod bd_n d) 0 parent).
    { unfold bm_entry_syms,bm_column_syms;rewrite Inner;apply bs_ok_cons;[exact (bs_ok_keeps _ _ _ _ _ _ _ _ (OkRow _ _) KC)|].
      rewrite (tc_fresh _ _ _ _ Capture);unfold bm_bits,bl_value,bl_flat;cbn [bl_b bl_q bl_m bl_n bl_k bl_c];do 3 f_equal.
      unfold cols;lia. }
    destruct (bm_leaf_effect snapshot aview bview oview root parent _ _ _ b (j/bd_n d) (j mod bd_n d) Ready Keep B DivRange ModRange Ok Frame Run)
      as [Effect FrameFinal].
    split;[|exact FrameFinal].
    replace (b*bd_sc d+j) with (bd_c_index d b (j/bd_n d) (j mod bd_n d)) by (unfold bd_c_index;lia);exact Effect.
Qed.

Lemma bm_chain_effect : forall snapshot aview bview oview root events memory final,
  bm_root_ready snapshot aview bview oview root ->
  wf_chain_with (bm_output_region (bn_inner nest)) (bn_syntax nest) cfg context memory events final ->
  Forall (wf_event_capture (bn_syntax nest) context root) events ->
  Forall (fun event=>0<=wf_event_row event<cap /\ 0<=wf_event_column event<bm_outer_columns nest d) events ->
  subgroup_unchanged_inputs (view_allocation oview) memory snapshot ->
  bm_effect (view_allocation oview) (bm_source_payload snapshot aview bview)
    (flat_map (fun event=>bm_event_outputs nest d (wf_event_row event) (wf_event_column event)) events) memory final.
Proof.
  intros snapshot aview bview oview root events memory final Ready Chain.
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Frame;[apply bm_effect_nil|].
  inversion Captures as [|? ? Capture TailCaptures];subst;inversion Bounds as [|? ? [RowBound ColumnBound] TailBounds];subst.
  destruct (bm_event_effect snapshot aview bview oview root event Ready Capture RowBound ColumnBound Frame Execute) as [First Next].
  cbn [flat_map];exact (bm_effect_app _ _ _ _ _ _ _ First (IH TailCaptures TailBounds Next)).
Qed.

(** The batch bound: a caller scalar or a root constant. *)
Definition bm_batches_known (env:runtime_environment) batches :=
  env (wf_rows (bn_syntax nest))=Some (ScalarBinding (Bits Index batches)) \/
  In (wf_rows (bn_syntax nest),bl_const batches) (bm_root_syms nest cols g).

Theorem bm_source_kernel_bytes : forall env schema values entries output_view aview bview batches fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  env (bb_a body)=Some (FloatingMemrefBinding Binary32 aview) -> env (bb_b body)=Some (FloatingMemrefBinding Binary32 bview) ->
  bm_batches_known env batches -> 0<=batches<=cap ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (bm_kernel nest) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (bm_source_payload (listed_memory entries) aview bview)
      (map (bm_position d) (seq 0 (Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d)))) (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view aview bview batches fuel returned final Contract Noalias Parameters Output Ha Hb
    Batches Range Run.
  unfold bm_kernel,wf_kernel_with in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (gm_root_constants_pure _ (bmf_root _ _ _ _ Facts)) Run)
    as [remaining [root [Root Tail]]];clear Run.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract RootParameters OutputView)
    as [actual [RootView [Width [Offset Strides]]]].
  assert (SameOutput:actual=output_view).
  { destruct OutputAt as [ty At].
    destruct (RootParameters _ _ _ At) as [binding [Value Known]].
    rewrite RootView in Known;injection Known as <-.
    unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
  subst actual.
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  assert (Apart:forall id view,In id [bb_a body;bb_b body] -> env id=Some (FloatingMemrefBinding Binary32 view) ->
    view_allocation view<>view_allocation output_view).
  { intros id view Member Known.
    exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
      id _ view Member Known eq_refl). }
  assert (Ready:bm_root_ready (listed_memory entries) aview bview output_view root).
  { constructor.
    - intros b m n k;apply (bs_frozen_ok bl_rootb g _ 0 0 0 0 b m n k root (bmf_root_frozen _ _ _ _ Facts)
        ltac:(intros x E;apply bl_rootb_value;exact E)).
      refine (bs_run_ok _ _ _ _ _ _ _ _ _ _ _ Context _ _ Root);[|intros id form []].
      apply (bm_atoms_of _ _ _ _ _ 0 0 0 Sizes);destruct Sizes;lia.
    - intros init Init;destruct (bmf_initial _ _ _ _ Facts) as [init' [Init' Zero]].
      rewrite Init' in Init;injection Init as <-.
      exact (tc_root_prefix _ _ _ _ Context (bmf_root _ _ _ _ Facts) Root _ init' _ (tc_root_float_zero_member _ _ Zero) eq_refl).
    - intros Rounded;pose proof (bmf_split _ _ _ _ Facts) as Checked.
      assert (Checked':let sp:=gid_split (bm_arith_ids body) in let root:=wf_root (bn_syntax nest) in
        tc_constant_is root (gs_mag sp) (Integer W32) 2147483647 && tc_constant_is root (gs_inf sp) (Integer W32) 2139095040 &&
        tc_constant_is root (gs_half sp) (Integer W32) 4096 && tc_constant_is root (gs_keep sp) (Integer W32) 4294959104 &&
        tc_constant_is root (gs_nan sp) (Integer W32) 2143289344=true)
        by (destruct arith;try discriminate;exact Checked).
      clear Checked;rename Checked' into Checked;cbv zeta in Checked.
      repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[[[Mag Inf] Half] Keep] Nan].
      assert (Word:forall id value,tc_constant_is (wf_root (bn_syntax nest)) id (Integer W32) value=true -> 0<=value<4294967296 ->
        root id=Some (ScalarBinding (Bits (Integer W32) value))).
      { intros id value Is Small;unfold tc_constant_is in Is.
        destruct (tc_root_constant (wf_root (bn_syntax nest)) id (Integer W32)) as [found|] eqn:Found;[|discriminate].
        apply Z.eqb_eq in Is;subst found.
        destruct (tc_root_constant_member _ _ _ _ (bmf_root _ _ _ _ Facts) Found) as [instruction [Member Binding]].
        rewrite (tc_root_prefix _ _ _ _ Context (bmf_root _ _ _ _ Facts) Root _ _ _ Member Binding).
        rewrite tc_make_word_small by lia;reflexivity. }
      constructor;cbn [gm_word_ids tid_mag tid_inf tid_half tid_keep tid_nan];apply Word;first [assumption|lia].
    - exact (RootKept _ _ Ha).
    - exact (RootKept _ _ Hb).
    - exact RootView.
    - exact Width.
    - exact Offset.
    - exact Strides.
    - exact (Apart _ _ (or_introl eq_refl) Ha).
    - exact (Apart _ _ (or_intror (or_introl eq_refl)) Hb).
    - exists allocation;exact Present. }
  assert (Constant:forall id c,In (id,bl_const c) (bm_root_syms nest cols g) -> 0<=c<bd_limit ->
    root id=Some (ScalarBinding (Bits Index c))).
  { intros id c Member Small;rewrite (brr_syms _ _ _ _ _ Ready 0 0 0 0 _ _ Member).
    unfold bl_value,bl_const;cbn [bl_b bl_q bl_m bl_n bl_k bl_c].
    replace (0*0+0*(0/g)+0*0+0*0+0*0+c) with c by ring;rewrite bm_bits_small by exact Small;reflexivity. }
  assert (CapLimit:cap<bd_limit) by (destruct Sizes;lia).
  assert (RootBatches:root (wf_rows (bn_syntax nest))=Some (ScalarBinding (Bits Index batches)))
    by (destruct Batches as [Known|Known];[exact (RootKept _ _ Known)|apply Constant;[exact Known|lia]]).
  assert (M0:0<bd_m d) by (destruct Sizes;lia);assert (N0:0<bd_n d) by (destruct Sizes;lia).
  assert (Slice:0<bd_m d*bd_n d<bd_limit) by (destruct Sizes;assert (0<=(cap-1)*bd_sc d) by nia;nia).
  assert (OuterRange:0<bm_outer_columns nest d<bd_limit) by (unfold bm_outer_columns;destruct (bn_inner nest);nia).
  assert (Columns:root (wf_columns (bn_syntax nest))=Some (ScalarBinding (Bits Index (bm_outer_columns nest d)))).
  { apply Constant;[|lia].
    pose proof (bmf_inner _ _ _ _ Facts) as Inner;unfold bm_inner_facts in Inner;cbv zeta in Inner;unfold bm_outer_columns.
    destruct (bn_inner nest) as [i|];[exact (proj1 (proj2 Inner))|exact Inner]. }
  destruct (wf_kernel_tail_events_with (bm_output_region (bn_inner nest)) (bn_syntax nest) cfg context root remaining (listed_memory entries)
    returned final batches (bm_outer_columns nest d) Context (bm_scalars_pure _ (bmf_row _ _ _ _ Facts))
    (Constant _ _ (bmf_zero _ _ _ _ Facts) ltac:(unfold bd_limit;lia)) (Constant _ _ (bmf_one _ _ _ _ Facts) ltac:(unfold bd_limit;lia))
    RootBatches ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold bd_limit in CapLimit;lia)
    Columns ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold bd_limit in OuterRange;lia) Tail)
    as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ (ltac:(lia):0<=batches) (ltac:(lia):0<=bm_outer_columns nest d) Coordinates) as Bounds.
  assert (Bounds':Forall (fun event=>0<=wf_event_row event<cap /\ 0<=wf_event_column event<bm_outer_columns nest d) events)
    by (eapply Forall_impl;[|exact Bounds];cbv beta;intros event H;lia).
  pose proof (bm_chain_effect (listed_memory entries) aview bview output_view root events (listed_memory entries) final Ready Chain
    Captures Bounds' ltac:(intros id Different;reflexivity)) as Effect.
  destruct (Effect _ Present) as [last [Last [Header [Cells Frame]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  assert (Coverage:flat_map (fun event=>bm_event_outputs nest d (wf_event_row event) (wf_event_column event)) events=
    map (bm_position d) (seq 0 (Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d)))).
  { transitivity (flat_map (fun p=>bm_event_outputs nest d (fst p) (snd p)) (map (fun event=>(wf_event_row event,wf_event_column event)) events));
      [rewrite subgroup_flat_map_map;reflexivity|].
    rewrite Coordinates;apply bm_coverage;lia. }
  intros id;unfold subgroup_output_memory.
  destruct (Nat.eq_dec id (view_allocation output_view)) as [->|Different].
  - rewrite Last,replace_allocation_same;split;[exact Header|].
    intros address;cbn [allocation_cells with_cells];rewrite Cells.
    apply warp_fold_reference_cells_permutation;[intros;apply encode_integer_length|].
    rewrite Coverage;apply Permutation_sym,Permutation_rev.
  - rewrite (Frame id Different),replace_allocation_other by exact Different.
    destruct (listed_memory entries id);[apply allocation_equiv_refl|exact I].
Qed.
End Kernel.
