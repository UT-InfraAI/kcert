(** The direct-to-Winograd pass in the v2 caller contract. The source
    observation is its decoded FP32 word at [idx]. The candidate observation
    is a word actually published by a run of the existing native machine. *)
From Stdlib Require Import Reals.Reals Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import NormalizedInvocation FiniteMemory WinogradConv Tf32ConvContraction.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.numerics Require Import FloatingExpInput.
From Kcert.Framework Require Import SourceSubgroupAdmission.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseRecipe OrderedPhaseKernel.
From Kcert.Analyses.tf32mma Require Import Tf32SourceValues.
From Kcert.Analyses.winograd Require Import WinogradRuns DirectShape.
From Kcert.Forms.winograd_f2x2_3x3 Require Import Extension.
From Kcert.Numerics.output Require Import DirectWinogradRefinement.
Open Scope nat_scope.

Definition winograd_caller_images x w input xview wview :=
  argument_view (input_values input) x=Some xview /\ argument_view (input_values input) w=Some wview.

Theorem winograd_gather_contract : forall target original selector schema initial premises
    (c:winograd_candidate target original selector schema initial premises) x w y r geometry grid idx,
  wc_layout _ _ _ _ _ _ c=WinogradTransposed -> wc_roles _ _ _ _ _ _ c=(x,w,y,r) ->
  source_contract_index target=Index64 -> wg_geometry_validb geometry=true -> 0<grid ->
  let s:=wc_shape _ _ _ _ _ _ c in let kernel:=winograd_serial_kernel _ _ _ _ initial in
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in
  exists syntax ids shape,xq_source_recipe kernel=Some (syntax,ids,shape,(x,w,y,r)) /\
    value_premised_numerical_refines target premises (launch_caller_contract target kernel schema)
      (fun input expected=>exists xv wv,winograd_caller_images x w input xv wv /\
        expected=xq_source_word syntax ids shape cfg ctx (listed_memory (input_caller input)) xv wv idx)
      (fun input actual=>exists xv wv rows actions state,
        winograd_caller_images x w input xv wv /\
        nth_error (input_values input) r=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
        wg_run s geometry rows grid (tc_view_words cfg ctx (listed_memory (input_caller input)) wv)
          (tc_view_words cfg ctx (listed_memory (input_caller input)) xv) actions tg_initial state /\
        wg_finished s geometry rows grid state /\ In (idx,actual) (tg_log state))
      (fun input expected actual=>exists xv wv,winograd_caller_images x w input xv wv /\
        (Rabs (fp32_word_real actual-fp32_word_real expected)<=winograd_pixel_budget s
          (tc_view_words cfg ctx (listed_memory (input_caller input)) wv)
          (tc_view_words cfg ctx (listed_memory (input_caller input)) xv) idx)%R).
Proof.
  intros * Layout Roles Index64Target Geo Grid s kernel cfg ctx.
  destruct (winograd_prepared_gather_outputs _ _ _ _ _ _ c x w y r Layout Roles)
    as [syntax [ids [shape [Recipe Bound]]]]. exists syntax,ids,shape;split;[exact Recipe|].
  pose proof (wc_original _ _ _ _ _ _ c) as Origin;rewrite Layout,Roles in Origin.
  unfold winograd_original_recipe in Origin. destruct (Validator.winograd_direct_recipe _) as [[other pos]|reason] eqn:Direct.
  2:{ destruct reason;try discriminate;destruct (Validator.winograd_forward_recipe _);discriminate. }
  injection Origin as Sh Po. unfold Validator.winograd_direct_recipe in Direct. rewrite Recipe in Direct.
  destruct (winograd_check_shape _ _) as [found|why] eqn:Shape;[|discriminate]. injection Direct as <- _.
  destruct (winograd_check_shape_sound _ _ _ Shape) as [_ [_ [Valid _]]]. rewrite Sh in Valid;fold s in Valid.
  intros input actual Domain Premises [xv [wv [rows [actions [state [[X W] [Rows [Run [Done InLog]]]]]]]]].
  rewrite Index64Target in Premises.
  exists (xq_source_word syntax ids shape cfg ctx (listed_memory (input_caller input)) xv wv idx).
  split.
  { exists xv,wv;split;[split;assumption|reflexivity]. }
  exists xv,wv;split;[split;assumption|].
  apply (Bound cfg ctx (listed_memory (input_caller input)) (input_values input) xv wv rows state Premises X W).
  - eapply wg_finished_outputs_source;try eassumption.
    eapply (wg_run_inv_preserved s geometry rows grid);try eassumption. apply wg_initial_inv;assumption.
  - exact InLog.
Qed.

From Stdlib Require Import Logic.FunctionalExtensionality.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits StructuredIR RuntimeStructured RuntimeMemory NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref LaunchContext ByteEncoding.
From Kcert.Analyses.tf32mma Require Import Tf32SourceKernel.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.ordered_conv Require Import ConvRecipe ConvSourceKernel.
From Kcert.Analyses.ordered_conv Require Import ConvSourceFacts.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Spec.machine Require Import MemoryEquivalence.
From Kcert.Analyses.winograd Require Import WinogradRecipe WinogradFacts.
From Kcert.Forms.winograd_f2x2_3x3 Require Import WeightPack.
Import ListNotations.

Lemma winograd_private_frame : forall entries scratch id, id<>entry_identity scratch ->
  listed_memory (entries++[scratch]) id=listed_memory entries id.
Proof.
  induction entries as [|entry rest IH];intros scratch id Apart;unfold listed_memory;cbn.
  - apply Nat.eqb_neq in Apart;rewrite Apart;reflexivity.
  - destruct (id =? entry_identity entry)%nat;[reflexivity|apply IH,Apart].
Qed.

Lemma winograd_private_premises : forall iw cfg ctx entries scratch values premises,
  (forall pos v,argument_view values pos=Some v -> view_allocation v<>entry_identity scratch) ->
  value_premises_valid iw cfg ctx (listed_memory entries) values premises ->
  value_premises_valid iw cfg ctx (listed_memory (entries++[scratch])) values premises.
Proof.
  intros * Fresh Valid. induction Valid as [|p ps [v [View Words]] Rest IH];constructor;try assumption.
  exists v;split;[exact View|]. intros i raw Load;apply (Words i raw).
  unfold premise_word in *. rewrite (runtime_load_one_allocation iw cfg ctx (listed_memory entries)
    (listed_memory (entries++[scratch])));[exact Load|].
  intros actual Layout;cbn in Layout;injection Layout as <-. unfold one_allocation_agreement.
  rewrite winograd_private_frame by (eapply Fresh;exact View).
  destruct (listed_memory entries (view_allocation v));[apply allocation_equiv_refl|exact I].
Qed.

(** The forward observation records the packed words with the numerical
    output. The producer runs with one fresh scratch allocation appended to the
    public caller. The source word and range premises use the original memory. *)
Definition winograd_packed_run cfg ctx s producer x w r geo grid idx input
    (observation:(nat->Z)*Z) :=
  let '(P,word):=observation in
  let ni:=Z.of_nat (wg_ic s) in let no:=Z.of_nat (wg_oc s) in
  exists scratch xv wv dst values env fuel returned final rows actions state,
    let entries:=input_caller input++[scratch] in
    winograd_caller_images x w input xv wv /\
    ~In (entry_identity scratch) (map entry_identity (input_caller input)) /\
    (forall pos v,argument_view (input_values input) pos=Some v -> view_allocation v<>entry_identity scratch) /\
    view_allocation dst=entry_identity scratch /\
    nth_error (input_values input) r=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
    input_contract_valid Index64 cfg (map snd (decoded_function_parameters producer)) winograd_pack_schema values entries /\
    parameter_environment (decoded_function_parameters producer) values env /\ check_execution_context Index64 ctx=Returned tt /\
    eval_region_in_context fuel Index64 cfg ctx ReturnExit [] (decoded_body (decoded_function_region producer))
      env (listed_memory entries)=Returned (returned,final) /\
    env 0=Some (FloatingMemrefBinding Binary32 wv) /\ env 1=Some (FloatingMemrefBinding Binary32 dst) /\
    view_allocation xv<>view_allocation dst /\ view_offset dst=0%Z /\ view_strides dst=[1%Z] /\
    view_extents dst=[(ni*no*9)%Z] /\ view_element dst=Store32 /\
    (forall i,(0<=i<ni*no*9)%Z -> exists v,eval_runtime_memref_load Index64 cfg (execution_access_context ctx) final
       (FloatingMemrefBinding Binary32 dst) [Bits Index i]=Returned v) /\
    P=tc_view_words cfg ctx final dst /\ wg_run s geo rows grid P (tc_view_words cfg ctx final xv) actions tg_initial state /\
    wg_finished s geo rows grid state /\ In (idx,word) (tg_log state).

Theorem winograd_forward_contract : forall target original selector schema initial premises
    (c:winograd_candidate target original selector schema initial premises) x w y r geometry grid idx,
  wc_layout _ _ _ _ _ _ c=WinogradForward -> wc_roles _ _ _ _ _ _ c=(x,w,y,r) ->
  source_contract_index target=Index64 -> wg_geometry_validb geometry=true -> 0<grid ->
  let s:=wc_shape _ _ _ _ _ _ c in let kernel:=winograd_serial_kernel _ _ _ _ initial in
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in
  exists syntax ids shape producer,cs_source_recipe kernel=Some (syntax,ids,shape,(x,w,y,r)) /\
    decode_normalized_function Index64 (winograd_pack_function (Z.of_nat (wg_ic s)) (Z.of_nat (wg_oc s)))=Some producer /\
    value_premised_numerical_refines target premises (launch_caller_contract target kernel schema)
      (fun input expected=>exists xv wv,winograd_caller_images x w input xv wv /\
        expected=cs_source_word ids shape cfg ctx (listed_memory (input_caller input)) xv wv idx)
      (winograd_packed_run cfg ctx s producer x w r geometry grid idx)
      (fun input expected '(packed,word)=>exists xv wv,winograd_caller_images x w input xv wv /\
        (Rabs (fp32_word_real word-fp32_word_real expected)<=winograd_pixel_budget s packed
          (tc_view_words cfg ctx (listed_memory (input_caller input)) xv) idx)%R).
Proof.
  intros * Layout Roles Width Geo Grid s kernel cfg ctx.
  destruct (winograd_prepared_forward_outputs _ _ _ _ _ _ c x w y r Layout Roles)
    as [syntax [ids [shape [producer [Recipe [Decoded Stage]]]]]].
  exists syntax,ids,shape,producer;split;[exact Recipe|];split;[exact Decoded|].
  destruct (wc_consumer _ _ _ _ _ _ c) as [sy [id Consumer]]. rewrite Roles in Consumer.
  destruct (wg_source_recipe_sound _ _ _ _ _ _ _ _ Consumer) as [_ [_ [_ [Checked _]]]].
  pose proof (wsf_shape _ _ _ (wg_source_checkb_sound _ _ _ Checked)) as Valid. fold s in Valid.
  intros input [P word] Domain Premises (scratch & xv & wv & dst & values & env & fuel & returned & final & rows & actions & state & RunData).
  destruct RunData as ([X W] & _ & Fresh & Scratch & Rows & Contract & Env & Ctx & Run & Src & Dst & Apart & Off & Str & Ext & Kind & Loads & -> & Native & Finished & InLog).
  destruct (Stage cfg ctx _ values env fuel returned final Contract Env Ctx Run) as [src [out [Src' [Dst' [Frame Bound]]]]].
  rewrite Src in Src';injection Src' as <-. rewrite Dst in Dst';injection Dst' as <-.
  rewrite Width in Premises.
  exists (cs_source_word ids shape cfg ctx (listed_memory (input_caller input)) xv wv idx).
  split;exists xv,wv;split;try exact (conj X W).
  - reflexivity.
  - set (public_memory:=listed_memory (input_caller input)).
    set (extended:=listed_memory (input_caller input++[scratch])).
    assert (Public:forall pos v,argument_view (input_values input) pos=Some v ->
      tc_view_words cfg ctx public_memory v=tc_view_words cfg ctx extended v).
    { intros pos v View. apply functional_extensionality;intro i;apply tc_load_word_frame.
      symmetry;apply winograd_private_frame;exact (Fresh pos v View). }
    assert (Image:tc_view_words cfg ctx extended xv=tc_view_words cfg ctx final xv).
    { apply functional_extensionality;intro i;apply tc_load_word_frame;symmetry;apply Frame,Apart. }
    assert (Direct:cs_source_word ids shape cfg ctx public_memory xv wv idx=cs_source_word ids shape cfg ctx extended xv wv idx).
    { destruct (cs_source_recipe_sound _ _ _ _ _ _ _ _ Recipe) as [_ [_ [_ [Source _]]]].
      rewrite !(cs_source_word_value _ _ _ _ _ _ _ _ _ (cs_source_checkb_sound _ _ _ Source)),
        (Public _ _ X),(Public _ _ W);reflexivity. }
    rewrite Direct,(Public _ _ X),Image.
    apply (Bound _ xv rows state (winograd_private_premises _ _ _ _ _ _ _ Fresh Premises) X W Apart Off Str Ext Kind Loads).
    + eapply wg_finished_outputs_source;try eassumption. eapply (wg_run_inv_preserved s geometry rows grid);try eassumption.
      apply wg_initial_inv;assumption.
    + exact InLog.
Qed.
