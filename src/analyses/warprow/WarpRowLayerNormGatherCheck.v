(** Boolean checks for the gathered LayerNorm lane folds and tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR StaticStructured StaticTypes FloatingValue FloatingOps RuntimeBinding NormalizedOrderedTree.
From Kcert.Spec.machine Require Import OrderedWarpRow AddressBinding.
From Kcert.Analyses.execution Require Import StructuredEquality RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldSyntax WarpFoldPlan WarpFoldCheck.
From Kcert.Analyses.warprow Require Import WarpRowSingleFold WarpRowSingleTail WarpRowSingleCheck WarpRowLayerNormFold WarpRowTail WarpRowTailRun WarpRowCheck WarpRowLayerNormFinish
 WarpRowLayerNormCheck WarpRowLayerNormGatherElement WarpRowLayerNormGatherFold WarpRowLayerNormGatherFinish.
Import ListNotations.
Definition rlgf_fold_checkb kind multiply maximum element syntax s comps:=
 wf_instructions_eqb(wf_body syntax)(rlgf_body_code kind multiply maximum s comps)&&
 Nat.eqb(ws_induction s)(wf_induction syntax)&&
 list_equalb Nat.eqb(wf_arguments syntax)(map gfc_carry comps)&&
 list_equalb Nat.eqb(wf_yields syntax)(map gfc_result comps)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(List.length comps))&&
 wrs_mul_indexb(ws_mul s)&&wrs_add_indexb(ws_base_add s)&&forallb(fun c=>wrs_add_indexb(gfc_add c))comps&&
 forallb(fun c=>rlge_copyb element(gfc_code c)(gfc_index c)(gfc_value c))comps&&
 match kind with RlnSum=>true|RlnSquares=>negb(floating_operation_hardware multiply)&&
  wrs_f32_typeb(floating_operation_result multiply)end&&
 readonly_prefix_checkb(wf_body syntax)&&rlge_views_withinb element(wf_body syntax).
Theorem rlgf_fold_checkb_sound:forall kind multiply maximum element syntax s comps,
 rlgf_fold_checkb kind multiply maximum element syntax s comps=true->rlgf_fold_facts kind multiply maximum element syntax s comps.
Proof.
 intros kind multiply maximum element syntax s comps Checked;unfold rlgf_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[Body Induction]Arguments]Yields]Types]Mul]Add]Adds]Copies]Kind]Readonly]Views].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Body.
 - apply Nat.eqb_eq;exact Induction.
 - apply wf_nat_list_equalb;exact Arguments.
 - apply wf_nat_list_equalb;exact Yields.
 - apply(list_equalb_spec _ _ runtime_type_eqb_spec);exact Types.
 - apply wrs_mul_indexb_sound;exact Mul.
 - apply wrs_add_indexb_sound;exact Add.
 - apply Forall_forall;intros c Member;rewrite forallb_forall in Adds;apply wrs_add_indexb_sound,Adds,Member.
 - apply Forall_forall;intros c Member;rewrite forallb_forall in Copies;apply Copies,Member.
 - intros ->;apply Bool.andb_true_iff in Kind as[Software Result];split;
   [apply Bool.negb_true_iff;exact Software|apply wrs_f32_typeb_sound;exact Result].
 - exact Readonly.
 - exact Views.
Qed.



(** The tail checks. *)
Section TailCheck.
Variable levels:nat.
Variable sum_nodes:list ordered_float_node.
Variable max_root sum_root:nat.
Variable finish rest:list structured_instruction.
Variable head:rlgt_head.
Variable value:nat.
Variable root_ids first_results mid_ids second_results:list nat.
Variable tail:list structured_instruction.
Notation stats:=(map ordered_node_instruction sum_nodes).
Notation finish_ids:=(wr_finish_ids finish).
Notation numerator:=(gh_difference head).
Notation head_ids:=(runtime_prefix_result_ids(rlgt_head_code max_root head)).
Definition rlgtc_outsideb id:=negb(wf_inb id first_results)&&negb(wf_inb id mid_ids)&&negb(wf_inb id second_results)&&
 negb(wf_inb id(runtime_prefix_result_ids stats)).
Definition rlgtc_tail_checkb:=
 wf_instructions_eqb tail(stats++finish++rlgt_head_code max_root head++rest)&&
 Nat.eqb(List.length second_results)(warp_row_width levels)&&
 wr_tree_rootb levels second_results sum_nodes sum_root&&
 wrs_add_indexb(gh_add head)&&rlge_canonicalb(rlgt_element head)&&
 rlge_copyb(rlgt_element head)(gh_code head)(gh_index head)(gh_value head)&&forallb wr_f32_instructionb finish&&
 forallb(fun id=>wf_inb id finish_ids||Nat.eqb id max_root||Nat.eqb id sum_root||wf_inb id root_ids)(wf_segment_names finish)&&
 readonly_prefix_checkb rest&&forallb warp_fold_straightb rest&&
 forallb(fun id=>wf_inb id(runtime_prefix_result_ids rest)||wf_inb id finish_ids||Nat.eqb id max_root||Nat.eqb id sum_root||
  Nat.eqb id numerator||(rlgtc_outsideb id&&negb(wf_inb id head_ids)))(wf_segment_names rest)&&
 mapping_ids_distinctb(max_root::sum_root::finish_ids++[numerator])&&
 (wf_inb max_root first_results||wf_inb max_root mid_ids)&&
 (wf_inb sum_root second_results||wf_inb sum_root(runtime_prefix_result_ids stats))&&
 forallb(fun id=>rlgtc_outsideb id&&negb(wf_inb id root_ids))finish_ids&&
 rlgtc_outsideb numerator&&negb(wf_inb numerator root_ids)&&
 wf_inb value(runtime_prefix_result_ids rest).
Lemma rlgtc_outsideb_sound:forall id,rlgtc_outsideb id=true->
 ~In id first_results /\~In id mid_ids /\~In id second_results /\~In id(runtime_prefix_result_ids stats).
Proof.
 intros id Checked;unfold rlgtc_outsideb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[First Mid]Second]Stat].
 repeat split;apply wf_inb_false,Bool.negb_true_iff;assumption.
Qed.
Theorem rlgtc_tail_checkb_sound:rlgtc_tail_checkb=true->
 rlgt_tail_facts levels sum_nodes max_root sum_root finish rest head value root_ids first_results mid_ids second_results tail.
Proof.
 intros Checked;unfold rlgtc_tail_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[Split Results] SumTree] HeadAdd] Canonical] Self] FinishF32] FinishSupport] RestReadonly] RestStraight] RestSupport] Distinct] MaxDefined] SumDefined] FinishFresh] NumOutside] NumRoot] Value].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Split.
 - apply Nat.eqb_eq;exact Results.
 - exact SumTree.
 - apply wrs_add_indexb_sound;exact HeadAdd.
 - apply rlge_canonicalb_sound;exact Canonical.
 - exact Self.
 - exact FinishF32.
 - intros id Member;rewrite forallb_forall in FinishSupport;specialize(FinishSupport id Member).
   repeat rewrite Bool.orb_true_iff in FinishSupport.
   destruct FinishSupport as[[[Finish|Max]|Sum]|Root];
   [left;apply wf_inb_spec;exact Finish|right;left;apply Nat.eqb_eq;exact Max|
    right;right;left;apply Nat.eqb_eq;exact Sum|right;right;right;apply wf_inb_spec;exact Root].
 - exact RestReadonly.
 - exact RestStraight.
 - intros id Member;rewrite forallb_forall in RestSupport;specialize(RestSupport id Member).
   repeat rewrite Bool.orb_true_iff in RestSupport.
   destruct RestSupport as[[[[[Result'|Finish]|Max]|Sum]|Num]|Other].
   + left;apply wf_inb_spec;exact Result'.
   + right;left;apply wf_inb_spec;exact Finish.
   + right;right;left;apply Nat.eqb_eq;exact Max.
   + right;right;right;left;apply Nat.eqb_eq;exact Sum.
   + right;right;right;right;left;apply Nat.eqb_eq;exact Num.
   + right;right;right;right;right;apply Bool.andb_true_iff in Other as[Outside NotHead].
     destruct(rlgtc_outsideb_sound _ Outside)as[A[B[C D]]].
     repeat split;try assumption;apply wf_inb_false,Bool.negb_true_iff;exact NotHead.
 - apply mapping_ids_distinctb_spec;exact Distinct.
 - apply Bool.orb_true_iff in MaxDefined as[First|Mid];[left|right];apply wf_inb_spec;assumption.
 - apply Bool.orb_true_iff in SumDefined as[Second|Stat];[left|right];apply wf_inb_spec;assumption.
 - intros id Member;rewrite forallb_forall in FinishFresh;specialize(FinishFresh id Member).
   apply Bool.andb_true_iff in FinishFresh as[Outside NotRoot].
   destruct(rlgtc_outsideb_sound _ Outside)as[A[B[C D]]].
   repeat split;try assumption;apply wf_inb_false,Bool.negb_true_iff;exact NotRoot.
 - destruct(rlgtc_outsideb_sound _ NumOutside)as[A[B[C D]]].
   repeat split;try assumption;apply wf_inb_false,Bool.negb_true_iff;exact NumRoot.
 - apply wf_inb_spec;exact Value.
Qed.
End TailCheck.
