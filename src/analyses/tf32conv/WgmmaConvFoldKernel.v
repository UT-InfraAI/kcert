(** Complete-memory semantics of the fused source. Only the image and
    spatial loops own stores. Both nested folds read the caller snapshot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured StructuredIR FloatingBits RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence
  Tf32ConvContraction.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory SubgroupContractInputs.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix Tf32SourceKernel.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvBody Tf32ConvEvent
  WgmmaConvFoldRecipe WgmmaConvFoldEvent.
Import ListNotations.
Open Scope Z_scope.

Lemma wcm_prefix_mul context instr result a b env local x y :
  check_execution_context Index64 context=Returned tt ->
  tc_erase instr=ScalarInstruction result (tc_index_op Mul) [a;b] ->
  env a=Some (ScalarBinding (Bits Index x)) -> env b=Some (ScalarBinding (Bits Index y)) ->
  0<=x*y<scalar_half Index64 Index ->
  eval_pure_instruction Index64 context instr env=Returned local ->
  local result=Some (ScalarBinding (Bits Index (x*y))) /\ tc_keeps env local.
Proof.
  intros Context Erase X Y Range Run.
  destruct (tc_erase_scalar_inv _ _ _ _ Erase) as [op [-> [Op Ty]]].
  destruct (tc_pure_scalar _ _ _ _ _ _ Context Run) as [vs [v [Args [Val Bind]]]].
  cbn [lookup_scalars] in Args; rewrite X,Y in Args; injection Args as <-.
  apply (tc_eval_binary _ _ Mul) in Val; [|exact Op|cbn;tauto].
  rewrite Ty in Val. cbn [tc_binary_value tc_index_op tc_op scalar_result] in Val.
  rewrite tc_index_value in Val by exact Range. subst v. split;[eapply tc_fresh|eapply tc_keeps_fresh];eassumption.
Qed.

Section Kernel.
Variable loops:wcm_loops.
Let t:=wcm_terms loops.
Let o:=wcm_owners loops.
Let ids:=tg_propose t.
Let base:=tgi_base ids.
Variable s:tg_shape.
Variable lane:wcm_lane_ids.
Variable kind:wcm_kind.
Variable body:structured_region.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Hypothesis Check:wcm_source_checkb body loops ids s lane=true.
Hypothesis Kind:wcm_kind_of (wf_root t) lane=Some kind.
Hypothesis Facts:tg_source_facts t ids s.
Let plane:=Z.of_nat (tg_out_plane s).
Let groups:=Z.of_nat (wcm_groups loops).
Let gplane:=groups*plane.
Let stride:=Z.of_nat (tg_in_channels s*tg_plane s).
Let half:=scalar_half Index64 Index.
Variable (images:Z) (xv wv bv ov:memref_descriptor).
Hypothesis Sizes:wcm_sizes s (wcm_groups loops) images.
Hypothesis ApartX:view_allocation xv<>view_allocation ov.
Hypothesis ApartW:view_allocation wv<>view_allocation ov.
Hypothesis ApartB:view_allocation bv<>view_allocation ov.
Hypothesis Element:view_element ov=Store32.
Hypothesis Offset:view_offset ov=0.
Hypothesis Strides:view_strides ov=[1].

(** Output word [idx]: image [idx / (n*OP)], word [idx mod (n*OP)] of the image. *)
Definition wcm_payload snapshot idx := encode_integer (config_byte_order cfg) Store32
  (wcm_pixel_word loops s kind cfg context snapshot xv wv bv (Z.of_nat idx/gplane) (Z.of_nat idx mod gplane)).

Lemma wcm_snapshot_pixel before snapshot b p :
  subgroup_unchanged_inputs (view_allocation ov) before snapshot ->
  wcm_pixel_word loops s kind cfg context before xv wv bv b p =
  wcm_pixel_word loops s kind cfg context snapshot xv wv bv b p.
Proof.
  intros Frame. unfold wcm_pixel_word;apply tc_zfold_ext;intros k acc. unfold wcm_channel_step.
  rewrite (tc_load_word_frame _ _ _ _ bv _ (Frame _ ApartB)).
  match goal with |- context [tg_event_chain ?i ?shape ?c ?ctx before ?vx ?vw ?bb ?ww ?j] =>
    assert (Dot:tg_event_chain i shape c ctx before vx vw bb ww j=tg_event_chain i shape c ctx snapshot vx vw bb ww j) end.
  { unfold tg_event_chain;apply tc_zfold_ext;intros n a. unfold tg_event_step.
    rewrite (tc_load_word_frame _ _ _ _ wv _ (Frame _ ApartW)),(tc_load_word_frame _ _ _ _ xv _ (Frame _ ApartX)).
    reflexivity. }
  rewrite Dot;reflexivity.
Qed.

(** The owner setup: the input base [b*stride] and the output base [b*(n*OP)], in either form. *)
Lemma wcm_owner_eval root entered rowenv b :
  wcm_root_bound (wf_root t) root -> tc_keeps root entered ->
  entered (tid_batch base)=Some (ScalarBinding (Bits Index b)) -> 0<=b<images ->
  eval_pure_prefix Index64 context (wcm_owner_setup loops) entered=Returned rowenv ->
  rowenv (tid_base base)=Some (ScalarBinding (Bits Index (b*stride))) /\
  rowenv (wcm_obase loops)=Some (ScalarBinding (Bits Index (b*gplane))) /\ tc_keeps entered rowenv.
Proof.
  intros Root KE Batch B Row.
  pose proof Sizes as Caps. destruct Caps as [Images [Stride [Plane [_ [_ [_ [InCap [GP OutCap]]]]]]]].
  change (0<=images<half) in Images. change (0<=stride<half) in Stride. change (0<plane<half) in Plane.
  change (images*stride<half) in InCap. change (0<gplane<half) in GP. change (images*gplane<half) in OutCap.
  assert (Gpos:0<groups) by (unfold gplane in GP;nia).
  pose proof (wcm_root_integer _ _ (tgf_root _ _ _ Facts) Root) as Integer.
  assert (InStride:entered (tid_bstride base)=Some (ScalarBinding (Bits Index stride))).
  { apply KE. unfold base. rewrite (Integer _ _ _ (tgf_bstride _ _ _ Facts)),tc_index_value by exact Stride;reflexivity. }
  assert (OutStride:entered (wf_columns t)=Some (ScalarBinding (Bits Index plane))).
  { apply KE. rewrite (Integer _ _ _ (tgf_columns _ _ _ Facts)),tc_index_value by (change (0<=plane<half);lia);reflexivity. }
  destruct (wcm_source_fields _ _ _ _ _ Check Kind) as [_ [_ [Forms _]]].
  destruct Forms as [[G [Setup _]]|[pos [par [gb [_ [_ [_ [Gid [_ [_ [Setup _]]]]]]]]]]].
  - unfold wcm_plain_setup in Setup. unfold wcm_obase.
    destruct (wcm_owner_setup loops) as [|i0 [|i1 [|i2 rest]]];cbn [map] in Setup;try discriminate.
    injection Setup as E0 E1. cbn [eval_pure_prefix] in Row.
    destruct (eval_pure_instruction Index64 context i0 entered) as [e1| | | |] eqn:I0;cbn [bind_execution] in Row;try discriminate.
    destruct (eval_pure_instruction Index64 context i1 e1) as [e2| | | |] eqn:I1;cbn [bind_execution] in Row;try discriminate.
    injection Row as <-.
    destruct (wcm_prefix_mul _ _ _ _ _ _ _ _ _ Context E0 Batch InStride ltac:(change (0<=b*stride<half);nia) I0)
      as [Base K0].
    destruct (wcm_prefix_mul _ _ _ _ _ _ _ _ _ Context E1 (K0 _ _ Batch) (K0 _ _ OutStride)
      ltac:(change (0<=b*plane<half);unfold gplane,groups in *;rewrite G in *;nia) I1) as [Obase K1].
    assert (Gp:gplane=plane) by (unfold gplane,groups;rewrite G;lia).
    destruct (tc_erase_scalar_inv _ _ _ _ E1) as [? [Hi1 _]]. rewrite Hi1. cbn [last tc_result]. rewrite Gp.
    split;[exact (K1 _ _ Base)|split;[exact Obase|]].
    intros ? ? H;apply K1,K0,H.
  - unfold wcm_grouped_setup in Setup. unfold wcm_obase in *.
    destruct (wcm_owner_setup loops) as [|i0 [|i1 [|i2 [|i3 rest]]]];cbn [map] in Setup;try discriminate.
    cbn [last] in Setup|-*. injection Setup as E0 E1 E2. cbn [eval_pure_prefix] in Row.
    destruct (eval_pure_instruction Index64 context i0 entered) as [e1| | | |] eqn:I0;cbn [bind_execution] in Row;try discriminate.
    destruct (eval_pure_instruction Index64 context i1 e1) as [e2| | | |] eqn:I1;cbn [bind_execution] in Row;try discriminate.
    destruct (eval_pure_instruction Index64 context i2 e2) as [e3| | | |] eqn:I2;cbn [bind_execution] in Row;try discriminate.
    injection Row as <-.
    assert (GidV:entered (tc_operand pos 1)=Some (ScalarBinding (Bits Index groups))).
    { apply KE. rewrite (Integer _ _ _ Gid),tc_index_value by (change (0<=groups<half);unfold gplane in GP;nia);reflexivity. }
    destruct (wcm_prefix_mul _ _ _ _ _ _ _ _ _ Context E0 Batch InStride ltac:(change (0<=b*stride<half);nia) I0)
      as [Base K0].
    destruct (wcm_prefix_mul _ _ _ _ _ _ _ _ _ Context E1 (K0 _ _ Batch) (K0 _ _ OutStride)
      ltac:(change (0<=b*plane<half);unfold gplane in *;nia) I1) as [Obase0 K1].
    destruct (wcm_prefix_mul _ _ _ _ _ _ _ _ _ Context E2 Obase0 (K1 _ _ (K0 _ _ GidV))
      ltac:(change (0<=b*plane*groups<half);unfold gplane in *;nia) I2) as [Obase K2].
    replace (b*plane*groups) with (b*gplane) in Obase by (unfold gplane;ring).
    split;[exact (K2 _ _ (K1 _ _ Base))|split;[exact Obase|]]. intros ? ? H;apply K2,K1,K0,H.
Qed.

Section Events.
Variable root:runtime_environment.
Hypothesis Root:wcm_root_bound (wf_root t) root.
Hypothesis X:root (tid_input base)=Some (FloatingMemrefBinding Binary32 xv).
Hypothesis W:root (tid_weight base)=Some (FloatingMemrefBinding Binary32 wv).
Hypothesis B:root (wcml_bias lane)=Some (FloatingMemrefBinding Binary32 bv).
Hypothesis O:root (wf_view t)=Some (FloatingMemrefBinding Binary32 ov).

Lemma wcm_event_writes snapshot events before final :
  wf_chain o cfg context before events final ->
  Forall (wf_event_capture o context root) events ->
  Forall (fun e=>0<=wf_event_row e<images /\ 0<=wf_event_column e<gplane) events ->
  subgroup_unchanged_inputs (view_allocation ov) before snapshot ->
  Forall (wf_event_write (view_allocation ov) gplane (wcm_payload snapshot)) events.
Proof.
  intros Chain; induction Chain as [before|event tail final Run Tail IH]; intros Captures Bounds Frame;[constructor|].
  inversion Captures as [|? ? Capture Capt];subst. inversion Bounds as [|? ? [Image P] Bds];subst.
  set (b:=wf_event_row event) in *. set (p:=wf_event_column event) in *.
  pose proof Sizes as Caps. destruct Caps as [Images [Stride [Plane [_ [_ [_ [InCap [GP OutCap]]]]]]]].
  change (0<=images<half) in Images. change (0<gplane<half) in GP. change (images*gplane<half) in OutCap.
  unfold wf_event_capture,wf_column_capture in Capture;fold b p in Capture.
  destruct (bind_fresh root (wf_row o) (ScalarBinding (make_bits Index64 Index b))) as [entered| | | |] eqn:Enter;
    cbn [bind_execution] in Capture;try discriminate.
  destruct (eval_pure_prefix Index64 context (wf_row_prefix o) entered) as [rowenv| | | |] eqn:Row;
    cbn [bind_execution] in Capture;try discriminate.
  pose proof (tc_keeps_fresh _ _ _ _ Enter) as KE.
  pose proof (tc_fresh _ _ _ _ Enter) as Batch. rewrite tc_index_value in Batch by (change (0<=b<half);lia).
  pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
  pose proof (tc_fresh _ _ _ _ Capture) as Pixel. rewrite tc_index_value in Pixel by (change (0<=p<half);lia).
  pose proof (tc_pure_keeps _ _ _ _ Row) as KR.
  assert (Keep:tc_keeps root (wf_event_env event)) by (intros id v Known;apply KC,KR,KE,Known).
  change (eval_pure_prefix Index64 context (wcm_owner_setup loops) entered=Returned rowenv) in Row.
  destruct (wcm_owner_eval root entered rowenv b Root KE Batch Image Row) as [Base [Obase _]].
  destruct (wcm_pixel_store loops s lane kind body cfg context Context Check Kind Facts
    _ _ _ _ images b p xv wv bv ov (wcm_root_keep _ _ _ Root Keep)
    (KC _ _ Base) (KC _ _ Obase) Pixel (Keep _ _ X) (Keep _ _ W) (Keep _ _ B) (Keep _ _ O)
    Element Offset Strides Sizes Image P Run) as [alloc [Present Write]].
  constructor.
  - exists alloc;split;[exact Present|]. rewrite Write. unfold wf_event_output,wcm_payload;fold b p.
    rewrite Z2Nat.id by nia. fold groups plane gplane.
    replace ((b*gplane+p)/gplane) with b by (apply Z.div_unique with (r:=p);lia).
    replace ((b*gplane+p) mod gplane) with p by (apply Z.mod_unique with (q:=b);lia).
    rewrite (wcm_snapshot_pixel _ _ _ _ Frame);reflexivity.
  - apply IH; try assumption. intros id Diff. rewrite Write;unfold subgroup_output_memory.
    rewrite replace_allocation_other by exact Diff;apply Frame,Diff.
Qed.
End Events.

Theorem wcm_source_kernel_bytes env memory fuel returned final allocation :
  env (wf_rows t)=Some (ScalarBinding (Bits Index images)) ->
  env (tid_input base)=Some (FloatingMemrefBinding Binary32 xv) ->
  env (tid_weight base)=Some (FloatingMemrefBinding Binary32 wv) ->
  env (wcml_bias lane)=Some (FloatingMemrefBinding Binary32 bv) ->
  env (wf_view t)=Some (FloatingMemrefBinding Binary32 ov) ->
  memory (view_allocation ov)=Some allocation ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel o) env memory=Returned (returned,final) ->
  returned=[] /\ byte_memory_equiv final (subgroup_output_memory memory (view_allocation ov) allocation
    (warp_fold_reference_cells (wcm_payload memory) (seq 0 (Z.to_nat (images*gplane))) (allocation_cells allocation))).
Proof.
  intros ImagesArg X W B O Present Run. unfold wf_kernel in Run.
  pose proof (tgf_root _ _ _ Facts) as Constants.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ Constants) Run)
    as [remaining [root [Prefix Tail]]].
  assert (Root:wcm_root_bound (wf_root t) root) by exact (tc_root_prefix _ _ _ _ Context Constants Prefix).
  pose proof (tc_pure_keeps _ _ _ _ Prefix) as Keep.
  pose proof (wcm_root_integer _ _ Constants Root) as Integer.
  pose proof Sizes as [Images [_ [Plane [_ [_ [_ [_ [GP _]]]]]]]]. change (0<plane<half) in Plane.
  change (0<gplane<half) in GP.
  assert (Zero:root (wf_zero t)=Some (ScalarBinding (Bits Index 0)))
    by (rewrite (Integer _ _ _ (tgf_zero _ _ _ Facts));reflexivity).
  assert (One:root (wf_one t)=Some (ScalarBinding (Bits Index 1)))
    by (rewrite (Integer _ _ _ (tgf_one _ _ _ Facts));reflexivity).
  destruct (wcm_source_fields _ _ _ _ _ Check Kind) as [_ [_ [Forms _]]].
  assert (Columns:root (wf_columns o)=Some (ScalarBinding (Bits Index gplane))).
  { change (root (wcm_columns loops)=Some (ScalarBinding (Bits Index gplane))).
    destruct Forms as [[G [_ [Cols _]]]|[pos [par [gb [_ [_ [_ [_ [_ [Cols _]]]]]]]]]].
    - assert (Gp:gplane=plane) by (unfold gplane,groups;rewrite G;lia). rewrite Cols,Gp.
      pose proof (Integer _ _ _ (tgf_columns _ _ _ Facts)) as H.
      rewrite tc_index_value in H by (change (0<=plane<half);lia). exact H.
    - pose proof (Integer _ _ _ Cols) as H. rewrite Nat2Z.inj_mul in H.
      rewrite tc_index_value in H by (change (0<=gplane<half);lia). exact H. }
  assert (Pure:forallb pure_prefix_instruction (wf_row_prefix o)=true).
  { change (forallb pure_prefix_instruction (wcm_owner_setup loops)=true).
    assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    destruct Forms as [[_ [Setup _]]|[pos [par [gb [_ [_ [_ [_ [_ [_ [Setup _]]]]]]]]]]];
      rewrite <-Erase,Setup;reflexivity. }
  destruct (wf_kernel_tail_events o cfg context root remaining memory returned final images gplane Context
    Pure Zero One (Keep _ _ ImagesArg) Images Columns ltac:(lia) Tail)
    as [Returned [events [Chain [Capture Coordinates]]]].
  pose proof (wf_event_bounds events images gplane (proj1 Images) (Z.lt_le_incl _ _ (proj1 GP)) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete events images gplane (proj1 Images) (Z.lt_le_incl _ _ (proj1 GP)) Coordinates) as Coverage.
  pose proof (wcm_event_writes root Root (Keep _ _ X) (Keep _ _ W) (Keep _ _ B) (Keep _ _ O)
    memory events memory final Chain Capture Bounds ltac:(intros id Apart;reflexivity)) as Writes.
  split;[exact Returned|]. eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.
