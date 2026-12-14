(** * The staged candidate creates no views.
    Every instruction of the candidate body is admitted by the barrier-tolerant
    fixed-view invariant, and flat FP32 views have injective layouts. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep RankedLayout PhaseAdmission FixedViews.
From Kcert.Analyses.phases Require Import PhaseRun PhaseViews ViewAccess.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured.
Import ListNotations.
Open Scope Z_scope.

Lemma block_views : forall instructions ending,
  phase_fixed_views_region (s_block instructions ending)=forallb phase_fixed_views_instruction instructions && phase_fixed_views_region ending.
Proof. unfold s_block;induction instructions as [|instruction instructions IH];intros ending;[reflexivity|cbn [fold_right phase_fixed_views_region forallb];rewrite IH,Bool.andb_assoc;reflexivity]. Qed.
Lemma forallb_flat_map : forall (A B:Type) (p:B->bool) (f:A->list B) items,
  forallb p (flat_map f items)=forallb (fun item=>forallb p (f item)) items.
Proof. intros A B p f items;induction items as [|item items IH];[reflexivity|cbn;rewrite forallb_app,IH;reflexivity]. Qed.
Lemma forallb_map : forall (A B:Type) (p:B->bool) (f:A->B) items,forallb p (map f items)=forallb (fun item=>p (f item)) items.
Proof. intros A B p f items;induction items as [|item items IH];[reflexivity|cbn;rewrite IH;reflexivity]. Qed.
Lemma forallb_always : forall (A:Type) (p:A->bool) items,(forall item,p item=true) -> forallb p items=true.
Proof. intros A p items All;apply forallb_forall;intros item _;apply All. Qed.

Lemma prefix_views : forall shape,forallb phase_fixed_views_instruction (s_prefix shape)=true.
Proof.
  intros shape;unfold s_prefix,s_base_prefix,s_masked;rewrite !forallb_app,!forallb_flat_map,forallb_map.
  destruct (shape_masked shape);[unfold s_mask_prefix;rewrite !forallb_app,!forallb_flat_map,forallb_map|].
  all:repeat rewrite Bool.andb_true_iff;repeat split;try reflexivity;apply forallb_always;intros;reflexivity.
Qed.
Lemma element_views : forall shape,forallb phase_fixed_views_instruction (s_element shape)=true.
Proof. intros shape;unfold s_element,s_masked;destruct (shape_masked shape);reflexivity. Qed.
Lemma scan_views : forall shape,phase_fixed_views_instruction (s_scan shape)=true.
Proof.
  intros shape;unfold s_scan;cbn [phase_fixed_views_instruction];unfold s_scan_body;rewrite block_views,!forallb_app,element_views.
  reflexivity.
Qed.
Lemma copy_views : forall shape member,phase_fixed_views_instruction (s_copy_in shape member)=true.
Proof.
  intros shape member;unfold s_copy_in;cbn [phase_fixed_views_instruction];rewrite block_views.
  rewrite Bool.andb_true_r;apply Bool.andb_true_iff;split;[|reflexivity].
  apply forallb_forall;intros x Hit;apply in_app_or in Hit as [Hit|Hit];[apply in_map_iff in Hit as [c [<- _]];reflexivity|].
  unfold s_masked in Hit;destruct (shape_masked shape);[unfold s_word_stores in Hit;apply in_map_iff in Hit as [c [<- _]];reflexivity|
    contradiction].
Qed.
Lemma out_views : forall shape member,phase_fixed_views_instruction (s_copy_out shape member)=true.
Proof.
  intros shape member;unfold s_copy_out;cbn [phase_fixed_views_instruction];rewrite block_views,forallb_flat_map.
  rewrite forallb_always;reflexivity.
Qed.
Lemma tile_body_views : forall shape,phase_fixed_views_region (s_tile_body shape)=true.
Proof.
  intros shape;unfold s_tile_body;rewrite block_views;rewrite Bool.andb_true_iff;split;[|reflexivity].
  apply forallb_forall;intros x Hit.
  unfold s_phase_copy,s_phase_scan,s_phase_out in Hit.
  repeat (apply in_app_or in Hit as [Hit|Hit]).
  - apply in_map_iff in Hit as [m [<- _]];apply copy_views.
  - destruct Hit as [<-|[]];reflexivity.
  - destruct Hit as [<-|[<-|[]]];reflexivity.
  - unfold s_masked in Hit;destruct (shape_masked shape);[destruct Hit as [<-|[]];reflexivity|contradiction].
  - apply in_map_iff in Hit as [m [<- _]];reflexivity.
  - apply in_flat_map in Hit as [pair [_ Hit]];destruct Hit as [<-|[<-|[]]];reflexivity.
  - unfold s_masked in Hit;destruct (shape_masked shape);[|contradiction].
    apply in_flat_map in Hit as [pair [_ Hit]];destruct Hit as [<-|[<-|[]]];reflexivity.
  - destruct Hit as [<-|[]];apply scan_views.
  - destruct Hit as [<-|[]];reflexivity.
  - apply in_map_iff in Hit as [m [<- _]];apply out_views.
  - destruct Hit as [<-|[]];reflexivity.
Qed.
Theorem staged_body_views : forall shape,phase_fixed_views_region (s_staged_body shape)=true.
Proof.
  intros shape;unfold s_staged_body;rewrite block_views,forallb_app,prefix_views;cbn [forallb phase_fixed_views_region andb].
  unfold s_tile_loop;cbn [phase_fixed_views_instruction];rewrite tile_body_views;reflexivity.
Qed.

Lemma flat_injective : forall descriptor extent,flat_view descriptor extent -> descriptor_injective descriptor.
Proof.
  intros descriptor extent [_ [Offset [Extents Strides]]];apply identity_descriptor_injective.
  unfold row_major_layout;rewrite Offset,Extents,Strides;split;reflexivity.
Qed.

Theorem phase_run_views : forall P iw cfg context control memory steps next next_memory,
  phase_run iw cfg context control memory steps next next_memory ->
  phase_control_views P control -> phase_control_views P next.
Proof.
  intros P iw cfg context control memory steps next next_memory Run;induction Run;intros Views;[exact Views|].
  apply IHRun;eapply phase_step_thread_views;eassumption.
Qed.
