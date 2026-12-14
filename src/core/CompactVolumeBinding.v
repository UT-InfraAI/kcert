(** Bind the eight compact convolutions and their channel consumer to the
    same checked pipeline caller. Each producer's shape determines which
    ordinal of the finish it may occupy. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref KernelArguments Tf32ConvContraction.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactVolumeSource.
From Kcert.Analyses.rewrite Require Import NormalizedFunctionBody.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Emit Require Import NormalizedPrinter WgmmaPhaseStorePrinter ContractBoundsPrinter WgmmaConvPrinter CompactVolumePlan CompactVolumeChannelGate.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi SourcePipeline.
From Kcert.Forms.tf32_wgmma Require Import Extension.
From Kcert.Core Require Import Tf32NativeEmission MixedSourcePipeline WgmmaRnaGroupNormSource CompactVolumeChannelNwpEmission.
Import ListNotations.
Local Open Scope nat_scope.

Lemma cvb_mark_preserves_parameters : forall value function next,
  wgt_mark_value_function value function=Some next -> function_parameters next=function_parameters function.
Proof.
  intros value function next Mark. unfold wgt_mark_value_function in Mark.
  destruct (function_body function) as [header body].
  destruct (wf_take_primitives body) as [prefix tail].
  destruct tail as [ending|head following|transport following|packet following|macro following];try discriminate.
  destruct head as [primitive|branch yes no|loop body'|unsupported];try discriminate.
  destruct (String.eqb (primitive_name loop) "scf.for"%string && no_attributes (primitive_attributes loop));[|discriminate].
  injection Mark as <-. reflexivity.
Qed.

Lemma cvb_mark_preserves_caller_plans : forall value source next width parameters schema,
  wgt_mark_value_source value source=Some next ->
  contract_native_bound_plan width parameters schema next=contract_native_bound_plan width parameters schema source /\
  contract_native_alignment_plan parameters schema next=contract_native_alignment_plan parameters schema source.
Proof.
  intros value source next width parameters schema Mark. unfold wgt_mark_value_source in Mark.
  destruct (module_items source) as [|item rest] eqn:Items;[discriminate|].
  destruct item as [reference|gpu|unsupported];try discriminate.
  destruct rest;[|discriminate].
  destruct (gpu_module_functions gpu) as [|function rest] eqn:Functions;[discriminate|].
  destruct rest;[|discriminate].
  destruct (wgt_mark_value_function value function) as [changed|] eqn:Marked;[|discriminate].
  injection Mark as <-. unfold contract_native_bound_plan,contract_native_alignment_plan.
  rewrite Items,Functions. cbn [module_items gpu_module_functions].
  now rewrite (cvb_mark_preserves_parameters _ _ _ Marked).
Qed.

Record cvb_phase := {
  cvb_phase_source : normalized_module;
  cvb_phase_plan : wc_print_plan;
  cvb_phase_input : nat;
  cvb_phase_weight : nat;
  cvb_phase_output : nat;
  cvb_phase_rows : source_pipeline_argument
}.

Definition cvb_phase_number shape := 4*tg_pad_d shape+2*tg_pad_h shape+tg_pad_w shape/32.

Definition cvb_recognize_phase target (component:source_pipeline_component target) number : option cvb_phase :=
  let session:=pipeline_session _ component in
  let schema:=session_schema _ session in
  let origin:=source_api_native_origin target session in
  let parameters:=subgroup_origin_parameters origin in
  let bindings:=pipeline_arguments _ component in
  match wgt_mark_value_source 1%Z (session_original _ session) with
  | Some source=>
    match wcv_module_plan (Some origin) 64%Z Index64 parameters schema (132,320)%Z source with
    | Some (_,_,_,plan,_)=>
      if Nat.eqb (cvb_phase_number (wcp_shape plan)) number then
        match wgn_pointer_arg bindings (wcp_input_position plan),wgn_pointer_arg bindings (wcp_weight_position plan),
          wgn_pointer_arg bindings (wcp_output_position plan),nth_error bindings (wcp_rows_position plan) with
        | Some input,Some weight,Some output,Some rows=>Some {| cvb_phase_source:=source;cvb_phase_plan:=plan;
            cvb_phase_input:=input;cvb_phase_weight:=weight;cvb_phase_output:=output;cvb_phase_rows:=rows |}
        | _,_,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Fixpoint cvb_recognize_phases target (stages:list (source_pipeline_component target)) (numbers:list nat) : option (list cvb_phase) :=
  match stages,numbers with
  | [],[]=>Some []
  | first::rest,n::ns=>match cvb_recognize_phase target first n,cvb_recognize_phases target rest ns with
    | Some phase,Some phases=>Some (phase::phases) | _,_=>None end
  | _,_=>None end.

Definition cvb_argument_eqb first second :=
  match first,second with
  | PipelineArgument a,PipelineArgument b=>Nat.eqb a b
  | PipelineIndex a,PipelineIndex b=>Z.eqb a b
  | _,_=>false end.

Definition cvb_common_input first next :=
  Nat.eqb (cvb_phase_input first) (cvb_phase_input next) && cvb_argument_eqb (cvb_phase_rows first) (cvb_phase_rows next).

Lemma cvb_common_input_sound : forall first next,
  cvb_common_input first next=true ->
  cvb_phase_input first=cvb_phase_input next /\ cvb_phase_rows first=cvb_phase_rows next.
Proof.
  intros first next Same. unfold cvb_common_input in Same. apply andb_true_iff in Same as [I R].
  apply Nat.eqb_eq in I. split;[exact I|]. unfold cvb_argument_eqb in R.
  destruct (cvb_phase_rows first), (cvb_phase_rows next); try discriminate.
  - apply Nat.eqb_eq in R. now subst.
  - apply Z.eqb_eq in R. now subst.
Qed.

Record cvb_finish := {
  cvb_finish_source : normalized_module;
  cvb_finish_bias : nat;
  cvb_finish_output : nat;
  cvb_finish_batches : source_pipeline_argument
}.

Definition cvb_recognize_finish target (stage:source_pipeline_component target) phases : option cvb_finish :=
  let session:=pipeline_session _ stage in let source:=session_original _ session in
  let schema:=session_schema _ session in
  let parameters:=subgroup_origin_parameters (source_api_native_origin target session) in
  let bindings:=pipeline_arguments _ stage in
  match normalized_single_function source,contract_native_bound_plan Index64 parameters schema source,
    wgn_pointer_arg bindings 8,wgn_pointer_arg bindings 9,nth_error bindings 10 with
  | Some function,Some sites,Some bias,Some output,Some batches=>
    if vcc_source_gateb 64%Z (native_noalias_mask (map snd parameters) schema) sites function &&
      forallb (fun '(index,phase)=>match wgn_pointer_arg bindings index with
        | Some arg=>Nat.eqb arg (cvb_phase_output phase) | None=>false end) (combine (seq 0 8) phases)
    then Some {| cvb_finish_source:=source;cvb_finish_bias:=bias;cvb_finish_output:=output;cvb_finish_batches:=batches |}
    else None
  | _,_,_,_,_=>None end.

Record cvb_volume_binding := {
  cvb_phases : list cvb_phase;
  cvb_finish_plan : cvb_finish;
  cvb_inputs : list nat;
  cvb_rows : source_pipeline_argument
}.

Definition cvb_bind_volume target phases finish : option cvb_volume_binding :=
  if wci_targetb target && Z.eqb (wci_address_bits target) 64%Z then
    match cvb_recognize_phases target phases (seq 0 8) with
    | Some ((first::rest) as ready)=>
      match cvb_recognize_finish target finish ready with
      | Some tail=>
        let views:=cvb_phase_input first::(map cvb_phase_weight ready++map cvb_phase_output ready++
          [cvb_finish_bias tail;cvb_finish_output tail]) in
        if forallb (cvb_common_input first) rest && normalized_distinct_naturalsb views
        then Some {| cvb_phases:=ready;cvb_finish_plan:=tail;cvb_inputs:=views;cvb_rows:=cvb_phase_rows first |}
        else None
      | None=>None end
    | _=>None end
  else None.

Definition cvb_emit_finish target (component:source_pipeline_component target) finish :=
  let session:=pipeline_session _ component in
  let origin:=source_api_native_origin target session in
  vcc_nwp_emit_separate_module 64%Z Index64 true (subgroup_origin_parameters origin)
    (session_schema _ session) (cvb_finish_source finish).

Definition cvb_active_check (rows batches:Z) :=
  (0<=?rows)%Z && (rows<=?1024)%Z && (0<=?batches)%Z && (batches<=?16)%Z && (batches*64<=?rows)%Z.

Lemma cvb_active_check_sound : forall rows batches, cvb_active_check rows batches=true ->
  (0<=rows<=1024 /\ 0<=batches<=16 /\ batches*64<=rows)%Z.
Proof.
  intros rows batches B. unfold cvb_active_check in B. repeat rewrite andb_true_iff in B.
  destruct B as [[[[RowsLow RowsHigh] BatchesLow] BatchesHigh] Complete].
  apply Z.leb_le in RowsLow,RowsHigh,BatchesLow,BatchesHigh,Complete. lia.
Qed.

Fixpoint cvb_allocation_ids values views : option (list nat) :=
  match views with
  | []=>Some []
  | position::rest=>match argument_view values position,cvb_allocation_ids values rest with
    | Some view,Some allocations=>Some (view_allocation view::allocations)
    | _,_=>None end
  end.

Definition cvb_tma_input_ranges binding values entries :=
  wgn_pointer_ranges entries values (firstn 9 (cvb_inputs binding))
    (8388608::map (fun phase=>Z.to_nat (wcp_weight_extent (cvb_phase_plan phase))) (cvb_phases binding)).

Definition cvb_caller_check binding values entries :=
  match wgn_bound_index values (cvb_rows binding),wgn_bound_index values (cvb_finish_batches (cvb_finish_plan binding)),
    cvb_allocation_ids values (cvb_inputs binding),cvb_tma_input_ranges binding values entries with
  | Some rows,Some batches,Some allocations,Some _=>cvb_active_check rows batches && normalized_distinct_naturalsb allocations
  | _,_,_,_=>false end.

Lemma cvb_recognize_phases_count : forall target stages numbers phases,
  cvb_recognize_phases target stages numbers=Some phases ->
  List.length phases=List.length numbers /\ List.length phases=List.length stages.
Proof.
  intros target stages. induction stages as [|head rest IH];intros [|number numbers] phases Check;
    cbn [cvb_recognize_phases] in Check;try discriminate.
  - injection Check as <-. auto.
  - destruct (cvb_recognize_phase target head number);[|discriminate].
    destruct (cvb_recognize_phases target rest numbers) as [found|] eqn:Found;[|discriminate].
    injection Check as <-. destruct (IH _ _ Found). cbn. auto.
Qed.

Lemma cvb_caller_check_active : forall binding values entries,
  cvb_caller_check binding values entries=true ->
  exists rows batches, wgn_bound_index values (cvb_rows binding)=Some rows /\
    wgn_bound_index values (cvb_finish_batches (cvb_finish_plan binding))=Some batches /\
    (0<=rows<=1024 /\ 0<=batches<=16 /\ batches*64<=rows)%Z.
Proof.
  intros binding values entries Check. unfold cvb_caller_check in Check.
  destruct (wgn_bound_index values (cvb_rows binding)) as [rows|] eqn:Rows;[|discriminate].
  destruct (wgn_bound_index values (cvb_finish_batches (cvb_finish_plan binding))) as [batches|] eqn:Batches;[|discriminate].
  destruct (cvb_allocation_ids values (cvb_inputs binding));[|discriminate].
  destruct (cvb_tma_input_ranges binding values entries);[|discriminate].
  apply andb_true_iff in Check as [Active _]. exists rows,batches.
  split;[reflexivity|]. split;[reflexivity|]. now apply cvb_active_check_sound.
Qed.

Lemma cvb_caller_check_tma : forall binding values entries,
  cvb_caller_check binding values entries=true ->
  exists ranges,cvb_tma_input_ranges binding values entries=Some ranges.
Proof.
  intros binding values entries Check. unfold cvb_caller_check in Check.
  destruct (wgn_bound_index _ _) as [rows|];[|discriminate].
  destruct (wgn_bound_index _ _) as [batches|];[|discriminate].
  destruct (cvb_allocation_ids _ _) as [allocations|];[|discriminate].
  destruct (cvb_tma_input_ranges _ _ _) as [ranges|];[|discriminate].
  now exists ranges.
Qed.

Lemma cvb_caller_check_allocations : forall binding values entries,
  cvb_caller_check binding values entries=true ->
  exists allocations,cvb_allocation_ids values (cvb_inputs binding)=Some allocations /\ NoDup allocations.
Proof.
  intros binding values entries Check. unfold cvb_caller_check in Check.
  destruct (wgn_bound_index _ _) as [rows|];[|discriminate].
  destruct (wgn_bound_index _ _) as [batches|];[|discriminate].
  destruct (cvb_allocation_ids _ _) as [allocations|];[|discriminate].
  destruct (cvb_tma_input_ranges _ _ _) as [ranges|];[|discriminate].
  apply andb_true_iff in Check as [_ Allocations].
  exists allocations. split;[reflexivity|now apply normalized_distinct_naturalsb_spec].
Qed.

Lemma cvb_bind_volume_sound : forall target phases finish binding,
  cvb_bind_volume target phases finish=Some binding ->
  wci_targetb target=true /\ wci_address_bits target=64%Z /\
  cvb_recognize_phases target phases (seq 0 8)=Some (cvb_phases binding) /\
  cvb_recognize_finish target finish (cvb_phases binding)=Some (cvb_finish_plan binding) /\
  NoDup (cvb_inputs binding) /\
  exists first rest,cvb_phases binding=first::rest /\ cvb_rows binding=cvb_phase_rows first /\
    forall p,In p (cvb_phases binding) ->
      cvb_phase_input p=cvb_phase_input first /\ cvb_phase_rows p=cvb_rows binding.
Proof.
  intros target phases finish binding Bound. unfold cvb_bind_volume in Bound.
  destruct (wci_targetb target && Z.eqb (wci_address_bits target) 64%Z) eqn:Target;[|discriminate].
  apply andb_true_iff in Target as [Device Width]. apply Z.eqb_eq in Width.
  destruct (cvb_recognize_phases target phases (seq 0 8)) as [[|first rest]|] eqn:Phases;try discriminate.
  destruct (cvb_recognize_finish target finish (first::rest)) as [tail|] eqn:Finish;[|discriminate].
  destruct (_ && _) eqn:Checked;[|discriminate]. injection Bound as <-.
  apply andb_true_iff in Checked as [Common Distinct].
  cbn [cvb_phases cvb_finish_plan cvb_inputs cvb_rows].
  split;[exact Device|]. split;[exact Width|]. split;[reflexivity|]. split;[exact Finish|].
  split;[now apply normalized_distinct_naturalsb_spec|].
  exists first,rest. split;[reflexivity|]. split;[reflexivity|].
  intros phase [<-|Member]; [easy|].
  apply forallb_forall with (x:=phase) in Common;[|exact Member].
  destruct (cvb_common_input_sound _ _ Common) as [Input Rows]. auto.
Qed.

Lemma cvb_bind_volume_input_list : forall target phases finish binding,
  cvb_bind_volume target phases finish=Some binding ->
  exists input,cvb_inputs binding=input::map cvb_phase_weight (cvb_phases binding)++map cvb_phase_output (cvb_phases binding)++
    [cvb_finish_bias (cvb_finish_plan binding);cvb_finish_output (cvb_finish_plan binding)].
Proof.
  intros target phases finish binding Bound. unfold cvb_bind_volume in Bound.
  destruct (wci_targetb target && Z.eqb (wci_address_bits target) 64%Z);[|discriminate].
  destruct (cvb_recognize_phases target phases (seq 0 8)) as [[|first rest]|];try discriminate.
  destruct (cvb_recognize_finish target finish (first::rest)) as [tail|];[|discriminate].
  destruct (_ && _);[|discriminate]. injection Bound as <-. now exists (cvb_phase_input first).
Qed.

Lemma cvb_recognize_phase_source : forall target (component:source_pipeline_component target) number phase,
  cvb_recognize_phase target component number=Some phase ->
  let session:=pipeline_session _ component in
  let schema:=session_schema _ session in
  let origin:=source_api_native_origin target session in
  let parameters:=subgroup_origin_parameters origin in
  let bindings:=pipeline_arguments _ component in
  exists virtual sites aligned recipe,
    wcv_module_plan (Some origin) 64%Z Index64 parameters schema (132,320)%Z (cvb_phase_source phase)=
      Some (virtual,sites,aligned,cvb_phase_plan phase,recipe) /\
    contract_native_bound_plan Index64 parameters schema (session_original _ session)=Some sites /\
    contract_native_alignment_plan parameters schema (session_original _ session)=Some aligned /\
    cvb_phase_number (wcp_shape (cvb_phase_plan phase))=number /\
    wgn_pointer_arg bindings (wcp_output_position (cvb_phase_plan phase))=Some (cvb_phase_output phase) /\
    nth_error bindings (wcp_rows_position (cvb_phase_plan phase))=Some (cvb_phase_rows phase).
Proof.
  intros target component number phase Check session schema origin parameters bindings.
  unfold cvb_recognize_phase in Check. fold session schema origin parameters bindings in Check.
  destruct (wgt_mark_value_source 1%Z (session_original _ session)) as [source|] eqn:Marked;[|discriminate].
  destruct (wcv_module_plan (Some origin) 64%Z Index64 parameters schema (132,320)%Z source)
    as [[[[[virtual sites] aligned] plan] recipe]|] eqn:Planned;[|discriminate].
  destruct (Nat.eqb (cvb_phase_number (wcp_shape plan)) number) eqn:Number;[|discriminate].
  destruct (wgn_pointer_arg bindings (wcp_input_position plan)) as [input|];[|discriminate].
  destruct (wgn_pointer_arg bindings (wcp_weight_position plan)) as [weight|];[|discriminate].
  destruct (wgn_pointer_arg bindings (wcp_output_position plan)) as [output|] eqn:Output;[|discriminate].
  destruct (nth_error bindings (wcp_rows_position plan)) as [rows|] eqn:Rows;[|discriminate].
  injection Check as <-. cbv zeta. exists virtual,sites,aligned,recipe.
  split;[exact Planned|].
  destruct (cvb_mark_preserves_caller_plans _ _ _ Index64 parameters schema Marked) as [Bounds Alignment].
  rewrite <-Bounds,<-Alignment.
  unfold wcv_module_plan in Planned.
  destruct (wci_scheduled_module (132,320)%Z source) as [candidate|];[|discriminate].
  destruct (contract_native_bound_plan Index64 parameters schema source) as [actual_bounds|];[|discriminate].
  destruct (contract_native_alignment_plan parameters schema source) as [actual_alignment|];[|discriminate].
  destruct (module_items candidate) as [|item rest];[discriminate|].
  destruct item as [reference|gpu|unsupported];[discriminate| |discriminate].
  destruct rest as [|first rest];[|discriminate].
  destruct (gpu_module_functions gpu) as [|function rest];[discriminate|].
  destruct rest as [|first rest];[|discriminate].
  destruct (wcv_native_plan_of _ _ _ _ _ _) as [[p r]|];[|discriminate].
  injection Planned as _ <- <- _ _. split;[reflexivity|]. split;[reflexivity|].
  split;[now apply Nat.eqb_eq in Number|split;[exact Output|exact Rows]].
Qed.

Lemma cvb_numbered_member : forall (A:Type) (values:list A) start count index value,
  index<count -> nth_error values index=Some value ->
  In (start+index,value) (combine (seq start count) values).
Proof.
  intros A values. induction values as [|head rest IH];intros start [|count] [|index] value Range At;
    try discriminate; try lia; cbn [combine seq nth_error] in *.
  - injection At as <-. left. now rewrite Nat.add_0_r.
  - right. replace (start+S index) with (S start+index) by lia. apply IH;[lia|exact At].
Qed.

Lemma cvb_recognize_finish_reads_phase : forall target (stage:source_pipeline_component target) phases finish index phase,
  cvb_recognize_finish target stage phases=Some finish ->
  index<8 -> nth_error phases index=Some phase ->
  wgn_pointer_arg (pipeline_arguments _ stage) index=Some (cvb_phase_output phase).
Proof.
  intros target stage phases finish index phase Recognized Position At. unfold cvb_recognize_finish in Recognized.
  destruct (normalized_single_function _) as [function|];[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|];[|discriminate].
  destruct (wgn_pointer_arg _ 8) as [bias|];[|discriminate].
  destruct (wgn_pointer_arg _ 9) as [output|];[|discriminate].
  destruct (nth_error _ 10) as [batches|];[|discriminate].
  destruct (_ && _) eqn:Guard;[|discriminate]. apply andb_true_iff in Guard as [_ Ready].
  pose proof (cvb_numbered_member _ phases 0 8 index phase Position At) as Member. cbn [Nat.add] in Member.
  apply forallb_forall with (x:=(index,phase)) in Ready;[|exact Member].
  cbv beta iota in Ready. destruct (wgn_pointer_arg (pipeline_arguments _ stage) index) as [address|];[|discriminate].
  apply Nat.eqb_eq in Ready. now subst address.
Qed.

Lemma cvb_recognize_finish_source : forall target (stage:source_pipeline_component target) phases finish,
  cvb_recognize_finish target stage phases=Some finish ->
  let session:=pipeline_session _ stage in
  let schema:=session_schema _ session in
  let parameters:=subgroup_origin_parameters (source_api_native_origin target session) in
  let bindings:=pipeline_arguments _ stage in
  cvb_finish_source finish=session_original _ session /\
  wgn_pointer_arg bindings 8=Some (cvb_finish_bias finish) /\
  wgn_pointer_arg bindings 9=Some (cvb_finish_output finish) /\
  nth_error bindings 10=Some (cvb_finish_batches finish) /\
  exists function sites,
    normalized_single_function (cvb_finish_source finish)=Some function /\
    contract_native_bound_plan Index64 parameters schema (cvb_finish_source finish)=Some sites /\
    vcc_source_gateb 64%Z (native_noalias_mask (map snd parameters) schema) sites function=true.
Proof.
  intros target stage phases finish Checked session schema parameters bindings.
  unfold cvb_recognize_finish in Checked. fold session schema parameters bindings in Checked.
  destruct (normalized_single_function _) as [function|] eqn:Function;[|discriminate].
  destruct (contract_native_bound_plan _ _ _ _) as [sites|] eqn:Sites;[|discriminate].
  destruct (wgn_pointer_arg _ 8) as [bias|] eqn:Bias;[|discriminate].
  destruct (wgn_pointer_arg _ 9) as [output|] eqn:Output;[|discriminate].
  destruct (nth_error _ 10) as [batches|] eqn:Batches;[|discriminate].
  destruct (_ && _) eqn:Gate;[|discriminate]. injection Checked as <-.
  apply andb_true_iff in Gate as [Graph _].
  cbv zeta. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  exists function,sites. split;[exact Function|]. split;[exact Sites|exact Graph].
Qed.
