(** Assemble the eleven-view RNN layout from the runtime's actual participant
    table, its private reservations, and the eight standard schema buffer facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext Interleaving Barrier FiniteMemory StaticScratch StaticAttributions NormalizedInvocation.
From Kcert.Spec.target Require Import Launch Baseline GridBarrier.
From Kcert.Spec.problem Require Import GridSourceRefinement.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.grid Require Import GridInit.
From Kcert.Analyses.phases Require Import WordMemory ViewAccess.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnPhaseThread RnnFootPairs RnnFinalLaunch RnnLaunchInit
 RnnPreparedCaller RnnScratchRebase RnnRebasedLaunch RnnLaunchApart.
From Kcert.Forms.rnn_persistent Require Import RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Theorem rnn_actual_launch_layout : forall target source selector input kernel ps init aligned counter dims dirs,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 rnn_rebased_memory init aligned -> source_contract_index target=Index64 -> rnn_natural_alignment (source_contract_memory target) ->
 map fst (decoded_function_parameters kernel)=global_ids ->
 map attribution_identity (decoded_function_attributions kernel)=shared_ids ->
 let l:=grid_source_launch target kernel ps input counter in let s:=grid_launch_settings l in
 let cap:=grid_launch_capabilities l in let shape:=input_shape input in
 let ext:=rnn_ext dims dirs in let bound:=z dirs*z (rd_hidden dims/rd_units dims) in
 let vd:=rnn_prepared_view (input_values input) (input_instances input) ext in
 let dom:=fun b k=>rnn_prepared_domain aligned (vd b k) in let base:=fun b k=>rnn_prepared_base aligned (vd b k) in
 grid_runtime_contract l init -> launch_ready s cap ps ->
 dim_x (launch_block shape)=z (rd_threads dims) -> 0<z (rd_threads dims) ->
 dim_y (launch_block shape)=1 -> dim_z (launch_block shape)=1 -> dim_x (launch_grid shape)=bound ->
 (forall k,In k shared_ids -> In (rnn_shared_attribution k (ext k)) (decoded_function_attributions kernel) /\
 4*ext k<scalar_half Index64 Index) ->
 (forall k,In k global_ids -> nth_error (input_values input) k=Some (FloatingMemrefBinding Binary32 (vd 0 k)) /\
 exists a,listed_memory (input_caller input) (view_allocation (vd 0 k))=Some a) ->
 (forall k h,In k global_ids -> In h global_ids -> k<>h -> view_allocation (vd 0 k)<>view_allocation (vd 0 h)) ->
 (forall k,In k global_ids -> dom 0 k=GlobalDomain /\ rnn_view_placement aligned (vd 0 k) (ext k) (dom 0 k) (base 0 k)) ->
 (forall k owner mode,In k global_ids -> rnn_slot_access (rd_lstm dims) k mode=true ->
 dom 0 k=GlobalDomain /\ view_at Index64 (source_contract_memory target) owner mode aligned (vd 0 k) (ext k) (dom 0 k) (base 0 k)) ->
 rnn_launch_ok dims dirs s cap ps aligned vd dom base.
Proof.
 intros target source selector input kernel ps init aligned counter dims dirs Prep Rel Width Align IDs Attrs
 l s cap shape ext bound vd dom base Runtime Ready BlockX Positive BY BZ GX Shared Globals Separate GlobalPlace GlobalViews.
 pose proof (contract_grid_y _ _ Runtime) as GY;pose proof (contract_grid_z _ _ Runtime) as GZ.
 change (dim_y (launch_grid shape)=1) in GY;change (dim_z (launch_grid shape)=1) in GZ.
 assert (Coordinates:forall p,In p ps -> context_block (physical_access_context (participant_context p))=
                          Z.to_N (gpu_identity_value (participant_context p) GpuBlockId AxisX)).
 { intros p Member;exact (proj1 (participant_block_x s cap ps Ready BY BZ GY GZ p Member)). }
 assert (Cover:forall b,0<=b<bound -> exists p,In p ps /\ gpu_identity_value (participant_context p) GpuBlockId AxisX=b).
 { intros b B. destruct (participants_cover s cap ps Ready BY BZ GY GZ (contract_full_grid _ _ Runtime) b 0
   ltac:(change (0<=b<dim_x (launch_grid shape));lia) ltac:(change (0<=0<dim_x (launch_block shape));lia)) as [i[p[At[E _]]]].
   exists p;split;[eapply nth_error_In;exact At|exact E]. }
 assert (Sub:forall b k,0<=b<bound -> In k shared_ids -> exists ins,
  lookup_instance (input_instances input) (k,WorkgroupDomain (Z.to_N b))=Some ins /\
  view_allocation (vd b k)=scratch_identity (instance_reservation ins)).
 { intros b k B K;destruct (Cover b B) as [p[M Block]];destruct (Shared _ K) as [Decl Half].
   eapply rnn_actual_scratch_key;[exact Prep|exact Rel|exact Align|exact M|eapply rnn_shared_large;exact K|
    rewrite <-Block;apply Coordinates;exact M|exact Decl|rewrite Width;exact Half]. }
 assert (Distinct:forall b d k h,0<=b<bound -> 0<=d<bound -> In k view_ids -> In h view_ids ->
  (k<>h \/ (In k shared_ids /\ b<>d)) -> view_allocation (vd b k)<>view_allocation (vd d h)).
 { eapply rnn_actual_views_distinct;[exact Prep|intros k K;exact (proj2 (Globals k K))|exact Separate|exact Sub]. }
 assert (Const:forall b k,In k global_ids -> vd b k=vd 0 k) by (intros;apply rnn_global_view_constant;assumption).
 assert (Placed:forall p k,In p ps -> In k view_ids ->
  let b:=gpu_identity_value (participant_context p) GpuBlockId AxisX in
  rnn_view_placement aligned (vd b k) (ext k) (dom b k) (base b k)).
 { intros p k M K b;destruct (proj1 (rnn_views_decompose _) K) as [G|S].
   - unfold dom,base;rewrite (Const b k G);exact (proj2 (GlobalPlace k G)).
   - destruct (Shared _ S) as [Decl Half].
     destruct (rnn_prepared_shared_view _ _ _ _ _ _ _ _ ext Prep Rel Align _ _ b M (rnn_shared_large _ S)
       (Coordinates _ M) Decl ltac:(rewrite Width;exact Half)) as [_[_ ForMode]].
     apply (rnn_placement_ready _ _ _ _ _ _ _ _ _ (ForMode ReadAccess)). }
 assert (ReadWrite:forall p k mode,In p ps -> In k view_ids -> rnn_slot_access (rd_lstm dims) k mode=true ->
  let b:=gpu_identity_value (participant_context p) GpuBlockId AxisX in
  view_at Index64 (source_contract_memory target) (physical_access_context (participant_context p)) mode aligned (vd b k)
   (ext k) (dom b k) (base b k)).
 { intros p k mode M K Can b;destruct (proj1 (rnn_views_decompose _) K) as [G|S].
   - unfold dom,base;rewrite (Const b k G);exact (proj2 (GlobalViews k _ mode G Can)).
   - destruct (Shared _ S) as [Decl Half].
     destruct (rnn_prepared_shared_view _ _ _ _ _ _ _ _ ext Prep Rel Align _ _ b M (rnn_shared_large _ S)
       (Coordinates _ M) Decl ltac:(rewrite Width;exact Half)) as [_[_ ForMode]].
     specialize (ForMode mode);rewrite Width in ForMode;exact ForMode. }
 constructor.
 - exact Ready.
 - exact Width.
 - auto.
 - auto.
 - intros p M;split;[eapply rnn_prepared_environment_fresh;eassumption|];intros k K.
   destruct (proj1 (rnn_views_decompose _) K) as [G|S].
   + rewrite (Const _ _ G). exact (proj1 (rnn_prepared_global_binding _ _ _ _ _ _ _ ext Prep IDs p k 0 (vd 0 k) M
      (proj1 (rnn_global_small _) G) (proj1 (Globals _ G)))).
   + destruct (Shared _ S) as [Decl Half].
     exact (proj1 (rnn_prepared_shared_view _ _ _ _ _ _ _ _ ext Prep Rel Align p k _ M
      (rnn_shared_large _ S) (Coordinates _ M) Decl ltac:(rewrite Width;exact Half))).
 - intros;apply rnn_global_view_constant;assumption.
 - intros p M k K;exact (Placed p k M K).
 - intros;apply ReadWrite;auto.
 - intros p M k K Can;apply ReadWrite;auto. change (In k (global_ids++shared_ids));apply in_or_app.
   unfold written_ids in K;cbn [In] in K;destruct K as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbv;intuition.
 - intros b d k h x y B D K H X Y Different Domain.
   destruct (Cover _ B) as [p[M E]];destruct (Cover _ D) as [q[N F]].
   pose proof (Placed p k M K) as V1.
   pose proof (Placed q h N H) as V2.
   cbn zeta in V1,V2;rewrite E in V1;rewrite F in V2;rewrite <-Domain in V2.
   eapply rnn_prepared_views_apart;[exact Prep|exact Rel|exact V1|exact V2|apply Distinct;assumption|exact X|exact Y].
 - intros b d k G;unfold dom,base;rewrite (Const b k G),(Const d k G);auto.
 - intros b k G;unfold dom;rewrite (Const b k G);
   exact (proj1 (GlobalPlace k G)).
Qed.
