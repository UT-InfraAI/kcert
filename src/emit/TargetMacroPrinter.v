(** Target-gated macro emission with existing caller-derived metadata, and the
    native selector of the warp stages (#1701). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Floating.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.warprow Require Import WarpRowNative.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter.
Import ListNotations.
Open Scope string_scope.
Definition selected_macro_arithmetic floating:=match floating with
 |Some capabilities=>floating_packed_half_enabled capabilities|None=>false end.
Definition print_normalized_module_checked_with_contract_floating bits capabilities floating schema source:=
 if cache_module_contract_checkedb schema source then
 print_normalized_module_checked_with_macros bits capabilities(selected_macro_arithmetic floating)
 (normalized_module_false_argument_mask source)""source else None.
Definition print_normalized_module_checked_with_floating bits capabilities floating source:=
 print_normalized_module_checked_with_contract_floating bits capabilities floating
 {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}source.
Definition print_contract_module_checked_with_macros bits capabilities floating parameters schema source:=
 if cache_module_contract_checkedb schema source then
 print_normalized_module_checked_with_macros bits capabilities(selected_macro_arithmetic floating)
 (native_noalias_mask parameters schema)""source else None.
(** The combined native selector, in the order of the plans: gathered,
    shifted and contiguous LayerNorm rows, packet, gathered and [single] warp
    rows, warp rows, warp folds, i32 subgroups. No plan has a hand printer
    any more (#1701): a stage of any plan gets no text here, and its only
    native text is the proved warp program of core/WarpSymbolicEmission.v or
    core/WarpSubgroupEmission.v, which extract/public/public_source.ml tries
    first, so a refused program refuses the emission
    ([wf_print_function_refuses_layernorm_rows],
    [wf_print_function_refuses_gathered_rows],
    [wf_print_function_refuses_single_rows],
    [wf_print_function_refuses_warp_rows],
    [wf_print_function_refuses_proved_stages]). The packet and plain row
    printers were deleted at the parity rule of docs/TRUST_BOUNDARY.md
    (ci/printer_parity.json); the [single] row printer was retired as
    selector-unreachable
    (docs/validation/printer_parity/1701-single-unreachable.json). Every
    other function gets the normalized printer's text. *)
Definition wf_print_function origin bits capabilities enabled flags sites prefix function:=
 match rlgb_native_plan_of origin bits flags sites function with
 | Some _=>None
 | None=>match rlnhb_native_plan_of origin bits flags sites function with
 | Some _=>None
 | None=>match rlnb_native_plan_of origin bits flags sites function with
 | Some _=>None
 | None=>match wrp_native_plan_of origin bits flags sites function with
 | Some _=>None
 | None=>match wrgb_native_plan_of origin bits flags sites function with
 | Some _=>None
 | None=>match wrs_native_plan_of origin bits flags sites function with
 | Some _=>None
 | None=>match wr_native_plan_of origin bits flags sites function with
 | Some _=>None
 | None=>match wf_native_plan_of origin bits flags sites function,
   subgroup_selected_native_plan origin bits capabilities enabled flags sites function with
   | None,None=>normalized_print_function_with_int4_fma bits capabilities enabled flags prefix function
   | _,_=>None end end end end end end end end.
Definition print_normalized_module_with_native origin bits capabilities enabled flags sites prefix source:=
 if normalized_distinct_naturalsb(normalized_macro_module_bases source)then
 if normalized_int4_module_checkedb Index64 source then
 print_normalized_module_scoped_packets_using_function
  (wf_print_function origin bits capabilities enabled flags sites prefix)source else None else None.
Theorem wf_print_function_refuses_layernorm_rows:forall origin bits capabilities enabled flags sites prefix function,
 (rlgb_native_plan_of origin bits flags sites function<>None\/rlnhb_native_plan_of origin bits flags sites function<>None\/
  rlnb_native_plan_of origin bits flags sites function<>None)->
 wf_print_function origin bits capabilities enabled flags sites prefix function=None.
Proof.
 intros origin bits capabilities enabled flags sites prefix function Planned;unfold wf_print_function.
 destruct(rlgb_native_plan_of origin bits flags sites function)eqn:Gather;[reflexivity|].
 destruct(rlnhb_native_plan_of origin bits flags sites function)eqn:Shifted;[reflexivity|].
 destruct(rlnb_native_plan_of origin bits flags sites function)eqn:LayerNorm;[reflexivity|].
 exfalso;destruct Planned as[Planned|[Planned|Planned]];apply Planned;(assumption||reflexivity).
Qed.
Theorem wf_print_function_refuses_gathered_rows:forall origin bits capabilities enabled flags sites prefix function,
 rlgb_native_plan_of origin bits flags sites function=None->rlnhb_native_plan_of origin bits flags sites function=None->
 rlnb_native_plan_of origin bits flags sites function=None->wrp_native_plan_of origin bits flags sites function=None->
 wrgb_native_plan_of origin bits flags sites function<>None->
 wf_print_function origin bits capabilities enabled flags sites prefix function=None.
Proof.
 intros origin bits capabilities enabled flags sites prefix function Gather Shifted LayerNorm Packet Planned.
 unfold wf_print_function;rewrite Gather,Shifted,LayerNorm,Packet.
 destruct(wrgb_native_plan_of origin bits flags sites function)eqn:Gathered;[reflexivity|].
 exfalso;apply Planned;(assumption||reflexivity).
Qed.
Theorem wf_print_function_refuses_single_rows:forall origin bits capabilities enabled flags sites prefix function,
 rlgb_native_plan_of origin bits flags sites function=None->rlnhb_native_plan_of origin bits flags sites function=None->
 rlnb_native_plan_of origin bits flags sites function=None->wrp_native_plan_of origin bits flags sites function=None->
 wrgb_native_plan_of origin bits flags sites function=None->
 wrs_native_plan_of origin bits flags sites function<>None->
 wf_print_function origin bits capabilities enabled flags sites prefix function=None.
Proof.
 intros origin bits capabilities enabled flags sites prefix function Gather Shifted LayerNorm Packet Gathered Planned.
 unfold wf_print_function;rewrite Gather,Shifted,LayerNorm,Packet,Gathered.
 destruct(wrs_native_plan_of origin bits flags sites function)eqn:Single;[reflexivity|].
 exfalso;apply Planned;(assumption||reflexivity).
Qed.
Theorem wf_print_function_refuses_warp_rows:forall origin bits capabilities enabled flags sites prefix function,
 rlgb_native_plan_of origin bits flags sites function=None->rlnhb_native_plan_of origin bits flags sites function=None->
 rlnb_native_plan_of origin bits flags sites function=None->
 (wrp_native_plan_of origin bits flags sites function<>None\/
  (wrgb_native_plan_of origin bits flags sites function=None/\wrs_native_plan_of origin bits flags sites function=None/\
   wr_native_plan_of origin bits flags sites function<>None))->
 wf_print_function origin bits capabilities enabled flags sites prefix function=None.
Proof.
 intros origin bits capabilities enabled flags sites prefix function Gather Shifted LayerNorm Planned.
 unfold wf_print_function;rewrite Gather,Shifted,LayerNorm.
 destruct(wrp_native_plan_of origin bits flags sites function)eqn:Packet;[reflexivity|].
 destruct Planned as[Planned|[Gathered[Single Planned]]];[exfalso;apply Planned;reflexivity|].
 rewrite Gathered,Single.
 destruct(wr_native_plan_of origin bits flags sites function)eqn:Row;[reflexivity|].
 exfalso;apply Planned;reflexivity.
Qed.
Theorem wf_print_function_refuses_proved_stages:forall origin bits capabilities enabled flags sites prefix function,
 rlgb_native_plan_of origin bits flags sites function=None->rlnhb_native_plan_of origin bits flags sites function=None->
 rlnb_native_plan_of origin bits flags sites function=None->wrp_native_plan_of origin bits flags sites function=None->
 wrgb_native_plan_of origin bits flags sites function=None->wrs_native_plan_of origin bits flags sites function=None->
 wr_native_plan_of origin bits flags sites function=None->
 (wf_native_plan_of origin bits flags sites function<>None\/
  subgroup_selected_native_plan origin bits capabilities enabled flags sites function<>None)->
 wf_print_function origin bits capabilities enabled flags sites prefix function=None.
Proof.
 intros origin bits capabilities enabled flags sites prefix function Gather Shifted LayerNorm Packet Gathered Single Row Planned.
 unfold wf_print_function;rewrite Gather,Shifted,LayerNorm,Packet,Gathered,Single,Row.
 destruct(wf_native_plan_of origin bits flags sites function)as[fold|]eqn:Fold;[reflexivity|].
 destruct(subgroup_selected_native_plan origin bits capabilities enabled flags sites function)as[plan|]eqn:Subgroup;[reflexivity|].
 exfalso;destruct Planned as[Planned|Planned];apply Planned;(assumption||reflexivity).
Qed.
Definition print_contract_bounds_module_checked_with_native_origin origin bits capabilities floating iw(include_noalias:bool)
 (parameters:list(nat*runtime_type))schema source:=
 if cache_module_contract_checkedb schema source then
 match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
 |Some sites,Some aligned=>print_normalized_module_with_native origin bits capabilities(selected_macro_arithmetic floating)
 (if include_noalias then native_noalias_mask(map snd parameters)schema else map(fun _=>false)parameters)
 sites
 (native_bound_plan_text sites++native_alignment_plan_text aligned)source|_,_=>None end else None.
Definition print_contract_bounds_module_checked_with_macros:=
 print_contract_bounds_module_checked_with_native_origin None.
Theorem contract_cache_emission_requires_checked_inputs :
 forall bits capabilities floating parameters schema source text,
 print_contract_module_checked_with_macros bits capabilities floating parameters schema source=Some text ->
 cache_module_contract_checkedb schema source=true.
Proof.
 intros bits capabilities floating parameters schema source text Printed.
 unfold print_contract_module_checked_with_macros in Printed.
 destruct(cache_module_contract_checkedb schema source)eqn:Checked;[reflexivity|discriminate].
Qed.
Theorem contract_bound_cache_emission_requires_checked_inputs :
 forall origin bits capabilities floating iw include_noalias parameters schema source text,
 print_contract_bounds_module_checked_with_native_origin origin bits capabilities floating iw include_noalias parameters schema source=Some text ->
 cache_module_contract_checkedb schema source=true.
Proof.
 intros origin bits capabilities floating iw include_noalias parameters schema source text Printed.
 unfold print_contract_bounds_module_checked_with_native_origin in Printed.
 destruct(cache_module_contract_checkedb schema source)eqn:Checked;[reflexivity|discriminate].
Qed.
Theorem selected_macro_arithmetic_requires_floating:forall floating,
 selected_macro_arithmetic floating=true->exists capabilities,floating=Some capabilities/\floating_packed_half_enabled capabilities=true.
Proof. intros[capabilities|]Enabled;[exists capabilities;auto|discriminate]. Qed.
Theorem native_bound_macro_names_fresh:forall position base role,
 native_bound_name position<>normalized_macro_name base role/\native_bound_predicate_name position<>normalized_macro_name base role.
Proof. intros;unfold native_bound_name,native_bound_predicate_name,normalized_macro_name;split;discriminate. Qed.
Theorem target_macro_emission_admitted:forall bits capabilities floating source text,
 print_normalized_module_checked_with_floating bits capabilities floating source=Some text->
 exists decoded,decode_normalized_module Index64 source=Some decoded/\normalized_module_corresponds Index64 source decoded/\
 NoDup(normalized_macro_module_bases source).
Proof.
 intros bits capabilities floating source text Printed.
 unfold print_normalized_module_checked_with_floating,print_normalized_module_checked_with_contract_floating in Printed.
 destruct(cache_module_contract_checkedb _ source);[|discriminate].
 eapply normalized_macro_emission_admitted;exact Printed.
Qed.
