(** * The async-sync-proved TF32 GEMM composite on the opt-in schedule route (KCert #1697, #1706 Wave 1)

    For a stage whose recipe names a schedule, this printer prints the composite term of
    analyses/staged/Tf32MmaComposite.v of the scheduled plan: guard-free where the value premises select the
    guard-free kernel ([tmf_native_plan_of_schedule], [tmef_native_plan_of_schedule]), guarded otherwise
    ([tm_native_plan_of_schedule], [tme_native_plan_of_schedule]), with the source's epilogue at its stores for an
    epilogue stage (emit/Tf32MmaEpilogueCompositePrinter.v), when the plan is one the composite covers and the term
    passes its gate ([tmc_gateb]). Every other stage is refused: no text ([print_tf32_schedule_composite_module_legacy];
    the legacy schedule kernels of the retired emit/Tf32MmaGemmPremisedPrinter.v are gone, #1706 Wave 1 PR F). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding NormalizedTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import Tf32MmaGemm EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncVxKernel.
From Kcert.Analyses.staged Require Tf32MmaLayout Tf32MmaComposite.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter Tf32MmaCompositePrinter Tf32MmaEpilogueCompositePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** The selection: the composite of a scheduled GEMM, guard-free or guarded, with or without its epilogue
    (#1706 Wave 1 PR F: the guarded and epilogue kernels print their composites; a stage the composite refuses
    gets no text). *)
Definition tmsc_function_selected schedule (epilogue:bool) premises origin bits flags sites prefix function
  : tmc_label * option string :=
  let labelled:=fun text=>match text with Some text=>(TmcAsyncSyncProved,Some text) | None=>(TmcLegacy,None) end in
  if epilogue then
    match tmef_native_plan_of_schedule schedule premises origin bits flags sites function with
    | Some plan=>labelled (tmec_function_text origin flags prefix plan function)
    | None=>match tme_native_plan_of_schedule schedule origin bits flags sites function with
      | Some plan=>labelled (tmec_guarded_function_text origin flags prefix plan function)
      | None=>(TmcLegacy,None) end end
  else
    match tmf_native_plan_of_schedule schedule premises origin bits flags sites function with
    | Some plan=>labelled (tmc_function_text origin flags prefix plan function)
    | None=>match tm_native_plan_of_schedule schedule origin bits flags sites function with
      | Some plan=>labelled (tmc_guarded_function_text origin flags prefix plan function)
      | None=>(TmcLegacy,None) end end.

Theorem tmsc_function_selected_legacy : forall schedule epilogue premises origin bits flags sites prefix function out,
  tmsc_function_selected schedule epilogue premises origin bits flags sites prefix function=(TmcLegacy,out) -> out=None.
Proof.
  intros schedule epilogue premises origin bits flags sites prefix function out Selected.
  unfold tmsc_function_selected in Selected.
  destruct epilogue;
  repeat match type of Selected with
  | context[match ?x with Some _=>_ | None=>_ end]=>destruct x
  end;
  first [discriminate|injection Selected as <-;reflexivity].
Qed.

(** The configurations of a scheduled stage's composite: the GEMM's or the epilogue GEMM's. *)
Definition tmsc_cfgs (header:list (nat*normalized_type)) (c:Tf32MmaLayout.tcc) : Prop :=
  (exists plan, tmc_cfgs plan header c) \/ (exists plan, tmec_cfgs plan header c).

Theorem tmsc_function_selected_proved : forall schedule epilogue premises origin bits flags sites prefix function out,
  tmsc_function_selected schedule epilogue premises origin bits flags sites prefix function=(TmcAsyncSyncProved,out) ->
  exists header body c text,
    function_body function=NormalizedRegion header body /\
    tmsc_cfgs (normalized_block_arguments header) c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\ out=Some text /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros schedule epilogue premises origin bits flags sites prefix function out Selected.
  unfold tmsc_function_selected in Selected.
  destruct epilogue.
  - destruct (tmef_native_plan_of_schedule _ _ _ _ _ _ _) as [plan|].
    + destruct (tmec_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
      injection Selected as <-.
      destruct (tmc_text_proved (tmec_cfg_of plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
      exists header,body,c,text. split;[exact Fb|]. split;[right;exists plan;left;exact Cfg|].
      split;[exact Gate|]. split;[reflexivity|exact Role].
    + destruct (tme_native_plan_of_schedule _ _ _ _ _ _) as [plan|];[|discriminate].
      destruct (tmec_guarded_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
      injection Selected as <-.
      destruct (tmc_text_proved (tmec_guarded_cfg plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
      exists header,body,c,text. split;[exact Fb|]. split;[right;exists plan;right;exact Cfg|].
      split;[exact Gate|]. split;[reflexivity|exact Role].
  - destruct (tmf_native_plan_of_schedule _ _ _ _ _ _ _) as [plan|].
    + destruct (tmc_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
      injection Selected as <-.
      destruct (tmc_text_proved (tmc_cfg_of plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
      exists header,body,c,text. split;[exact Fb|]. split;[left;exists plan;left;exact Cfg|].
      split;[exact Gate|]. split;[reflexivity|exact Role].
    + destruct (tm_native_plan_of_schedule _ _ _ _ _ _) as [plan|];[|discriminate].
      destruct (tmc_guarded_function_text origin flags prefix plan function) as [text|] eqn:Text;[|discriminate].
      injection Selected as <-.
      destruct (tmc_text_proved (tmc_guarded_cfg plan) origin flags prefix function text Text) as (header & body & c & Fb & Cfg & Gate & Role).
      exists header,body,c,text. split;[exact Fb|]. split;[left;exists plan;right;exact Cfg|].
      split;[exact Gate|]. split;[reflexivity|exact Role].
Qed.

(** ** The module: one function, its composite or no text *)
Definition tmsc_module_labelled schedule epilogue premises origin bits flags sites prefix source : tmc_label * option string :=
  if normalized_distinct_naturalsb (normalized_macro_module_bases source) then
  if normalized_int4_module_checkedb Index64 source then
  match tmc_one_function source with
  | Some function=>let r:=tmsc_function_selected schedule epilogue premises origin bits flags sites prefix function in
    (fst r,print_normalized_module_scoped_packets_using_function (fun _=>snd r) source)
  | None=>(TmcLegacy,None) end
  else (TmcLegacy,None) else (TmcLegacy,None).

Definition print_tf32_schedule_composite_module schedule (epilogue:bool) premises origin bits (iw:index_width)
  (include_noalias:bool) (parameters:list (nat*runtime_type)) schema source : tmc_label * option string :=
  if cache_module_contract_checkedb schema source then
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>
    let flags:=if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters in
    tmsc_module_labelled schedule epilogue premises origin bits flags sites (native_bound_plan_text sites++native_alignment_plan_text aligned) source
  | _,_=>(TmcLegacy,None) end else (TmcLegacy,None).

(** A legacy label prints nothing: the stage is refused (#1706 Wave 1 PR F). *)
Theorem print_tf32_schedule_composite_module_legacy :
  forall schedule epilogue premises origin bits iw include_noalias parameters schema source out,
  print_tf32_schedule_composite_module schedule epilogue premises origin bits iw include_noalias parameters schema source
    =(TmcLegacy,out) -> out=None.
Proof.
  intros schedule epilogue premises origin bits iw include_noalias parameters schema source out Labelled.
  unfold print_tf32_schedule_composite_module,tmsc_module_labelled in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|injection Labelled as <-;reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|injection Labelled as <-;reflexivity].
  destruct (normalized_distinct_naturalsb _);[|injection Labelled as <-;reflexivity].
  destruct (normalized_int4_module_checkedb _ _);[|injection Labelled as <-;reflexivity].
  destruct (tmc_one_function source) as [function|] eqn:One;[|injection Labelled as <-;reflexivity].
  match type of Labelled with context[tmsc_function_selected ?sc ?e ?p ?o ?b ?f ?s ?x function] =>
    destruct (tmsc_function_selected sc e p o b f s x function) as [label r] eqn:Selected end.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  rewrite (tmsc_function_selected_legacy _ _ _ _ _ _ _ _ _ _ Selected).
  exact (tmc_module_render_none source).
Qed.

(** A proved label: the module prints around the composite text of its one function, whose term passed the gate,
    so its one-role trace is bridge-safe and settled. *)
Theorem print_tf32_schedule_composite_module_proved :
  forall schedule epilogue premises origin bits iw include_noalias parameters schema source out,
  print_tf32_schedule_composite_module schedule epilogue premises origin bits iw include_noalias parameters schema source
    =(TmcAsyncSyncProved,out) ->
  exists function header body c text,
    tmc_one_function source=Some function /\ function_body function=NormalizedRegion header body /\
    tmsc_cfgs (normalized_block_arguments header) c /\ tmc_gateb c (Tf32MmaComposite.tc_kernel c)=true /\
    out=print_normalized_module_scoped_packets_using_function (fun _=>Some text) source /\
    (forall bo tc, bridge_safe (ring_st0g (S (2*(Tf32MmaComposite.tc_ns c))) (Tf32MmaLayout.tc_nt c)) (solo (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))) /\
      thread_settled (vk_trace (Tf32MmaComposite.tc_ns c) (Tf32MmaLayout.tc_nt c) bo tc (Tf32MmaComposite.tc_kernel c))).
Proof.
  intros schedule epilogue premises origin bits iw include_noalias parameters schema source out Labelled.
  unfold print_tf32_schedule_composite_module,tmsc_module_labelled in Labelled.
  destruct (cache_module_contract_checkedb _ _);[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|];[|discriminate].
  destruct (normalized_distinct_naturalsb _);[|discriminate].
  destruct (normalized_int4_module_checkedb _ _);[|discriminate].
  destruct (tmc_one_function source) as [function|] eqn:One;[|discriminate].
  match type of Labelled with context[tmsc_function_selected ?sc ?e ?p ?o ?b ?f ?s ?x function] =>
    destruct (tmsc_function_selected sc e p o b f s x function) as [label r] eqn:Selected end.
  cbn [fst snd] in Labelled;injection Labelled as -> <-.
  destruct (tmsc_function_selected_proved _ _ _ _ _ _ _ _ _ _ Selected)
    as (header & body & c & text & Fb & Cfg & Gate & Out & Role).
  subst r.
  exists function,header,body,c,text.
  split;[first [exact One|reflexivity]|]. split;[exact Fb|]. split;[exact Cfg|]. split;[exact Gate|]. split;[reflexivity|]. exact Role.
Qed.
