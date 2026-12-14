(** Source-relative refinement of an RNN grid with a checked serial prefix.
    The checks about the two decoded modules, their schema and launch shape
    are static. All memory and execution facts are derived from the outcome. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline GridBarrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence Memref FiniteMemory KernelArguments LaunchContext
 Interleaving Barrier StaticAttributions StaticScratch NormalizedInvocation SourceInitialization SerialInvocation Invocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource GridSourceRefinement.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.grid Require Import GridInit GridStructure RnnStep RnnSourceRun RnnSourcePhases RnnSerialTemplate.
From Kcert.Analyses.phases Require Import WordMemory ViewAccess.
From Kcert.Framework Require Import SourceFamily SourceLaunch.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnRun2 RnnFootPairs RnnPhaseThread RnnValue RnnFinalLaunch RnnLaunchInit RnnPassSerial
 RnnSourceRename RnnScratchRebase RnnRebasedLaunch RnnActualLaunch RnnActualCaller RnnLaunchApart RnnLaunchAssembly
 RnnStageSchema RnnSchemaInvocation RnnSerialGridOutcome RnnPreparedCaller.
From Kcert.Forms.rnn_persistent Require Import RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_serial_extent sd k : nat :=
 let D:=rn_dirs sd in let N:=rn_rows sd in let H:=rn_hidden sd in let T:=rn_steps sd in let B:=rn_batch sd in
 match k with 0=>D*N*H | 1=>D*N | 2=>T*B*D*N | 5=>T*B*D*H | _=>D*B*H end%nat.
Definition rnn_serial_argument_ids ids := [si_w ids;si_bias ids;si_gx ids;si_h0 ids;si_c0 ids;si_out ids;si_cn ids;si_hn ids].

(** The target's grid premise ([grid_premise], h100's at sm_90a, a100's otherwise) is P1 itself. *)
Lemma grid_premise_conformance : forall target device,grid_premise target device -> grid_barrier_conformance device.
Proof.
 intros target device Premise;unfold grid_premise in Premise.
 destruct (String.eqb _ _);exact Premise.
Qed.

Theorem rnn_mapped_grid_stage_refines : forall target first second selector schema
 (before:checked_serial_source target first selector schema) plan p spec decoded grid renamed,
 let sk:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before) in
 let kd:=rnn_serial_dims p in let sd:=rsp_sd p in let dirs:=rn_dirs sd in let ext:=rnn_ext kd dirs in
 let shape:=source_plan_shape plan in
 rnn_body_transport (decoded_body (decoded_function_region sk)) renamed ->
 rnn_serial_pass p renamed=Some spec ->
 decode_normalized_module (source_contract_index target) second=Some decoded ->
 select_decoded_kernel decoded selector=Some grid -> decoded_body (decoded_function_region grid)=persistent_body spec ->
 source_contract_index target=Index64 -> rnn_natural_alignment (source_contract_memory target) ->
 map fst (decoded_function_parameters sk)=global_ids ->
 map fst (decoded_function_parameters grid)=global_ids ->
 rnn_serial_argument_ids (rsp_ids p)=global_ids ->
 map attribution_identity (decoded_function_attributions grid)=shared_ids ->
 rnn_stage_schema_check true (map snd (decoded_function_parameters sk)) schema ext=true ->
 (forall k,In k global_ids -> ext k=Z.of_nat (rnn_serial_extent sd k)) ->
 (forall k,In k shared_ids -> In (rnn_shared_attribution k (ext k)) (decoded_function_attributions grid) /\
 4*ext k<scalar_half Index64 Index) ->
 dim_x (launch_block shape)=z (rd_threads kd) -> 0<z (rd_threads kd) ->
 dim_y (launch_block shape)=1 -> dim_z (launch_block shape)=1 ->
 dim_x (launch_grid shape)=z dirs*z (rd_hidden kd/rd_units kd) ->
 grid_stage_refines target first second selector schema sk
 (source_stage_launch _ _ _ _ (SerialSourceStage before)) plan.
Proof.
 intros target first second selector schema before plan p spec decoded grid renamed sk kd sd dirs ext shape Transport Pass Decode Select
 Body Width Align IDs GridIDs SerialIDs Attrs Schema Sizes Shared BlockX Positive BY BZ GX.
 intros device Premise input memory Contract Outcome.
 pose proof (grid_premise_conformance _ _ Premise) as P1;clear Premise.
 apply (proj1 (source_stage_outcome_spec _ _ _ _ (SerialSourceStage before) _ _)).
 eapply rnn_serial_grid_outcome;[|exact Contract|exact Outcome].
 clear input memory Contract Outcome.
 intros values entries args sf instances kernel ps init counter final input invocation launch Contract Globals Attach Exec Prep Runtime Device.
 fold sk in Contract,Attach,Exec.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [m[ga[Dec[Sel _]]]].
 rewrite Decode in Dec;injection Dec as <-;rewrite Select in Sel;injection Sel as <-.
 set (aligned:=rnn_launch_memory init).
 destruct (rnn_actual_launch_run _ P1 _ _ _ Pass launch init final Body Align Runtime Device) as [Rel[AR[Ready Machine]]].
 fold aligned in Rel,AR,Machine.
 set (vd:=rnn_prepared_view values instances ext);set (dom:=fun b k=>rnn_prepared_domain aligned (vd b k));
 set (base:=fun b k=>rnn_prepared_base aligned (vd b k)).
 set (cfg:=source_contract_memory target).
 set (ctx:=PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context).
 set (m0:=listed_memory entries).
 set (word:=fun k=>rnn_input_word cfg m0 (vd 0 k)).
 assert (Inputs:input_contract_valid Index64 cfg (map snd (decoded_function_parameters sk)) schema values entries).
 { unfold decoded_input_contract in Contract;rewrite Width in Contract;exact Contract. }
 assert (Cfg:config_alignment cfg Store32=4) by apply Align.
 pose proof (fun k mode owner (K:In k global_ids) Can =>
  rnn_schema_caller_data _ _ _ _ _ _ _ _ _ _ _ ext true Prep Rel Inputs Schema Cfg k ctx owner mode K Can) as Slot.
 change (forall k mode owner,In k global_ids -> rnn_slot_access true k mode=true ->
 nth_error values k=Some (FloatingMemrefBinding Binary32 (vd 0 k)) /\ dom 0 k=GlobalDomain /\
 view_at Index64 cfg owner mode aligned (vd 0 k) (ext k) (dom 0 k) (base 0 k) /\ rs_view cfg ctx mode m0 (vd 0 k) (ext k) /\
 (exists a,m0 (view_allocation (vd 0 k))=Some a) /\
 (forall n,rnn_initialized_slot true k=true -> ext k=Z.of_nat n ->
  (forall i,word_valid (word k i)) /\ rk_words cfg m0 (vd 0 k) n (word k) /\ words_at cfg aligned (view_allocation (vd 0 k)) n (word k))) in Slot.
 set (owner:=physical_access_context serial_launch_context).
 pose proof (rnn_schema_caller_placement _ _ _ _ _ _ _ _ _ _ _ ext true Prep Rel Inputs Schema) as Placement.
 assert (Global:forall k,In k global_ids -> nth_error values k=Some (FloatingMemrefBinding Binary32 (vd 0 k)) /\
 exists a,m0 (view_allocation (vd 0 k))=Some a).
 { intros k K;destruct (Placement k K) as [Val[Found _]];split;assumption. }
 assert (Distinct:forall k h,In k global_ids -> In h global_ids -> k<>h ->
    view_allocation (vd 0 k)<>view_allocation (vd 0 h)).
 { intros k h K H Ne;destruct (rnn_schema_slot _ _ _ _ Schema _ K) as [_[_[_ Pairs]]].
   eapply rnn_actual_global_separation;[exact Inputs|apply rnn_global_small;exact K|apply rnn_global_small;exact H|
     exact (proj1 (Global _ K))|exact (proj1 (Global _ H))|apply Pairs;assumption]. }
 assert (Layout:rnn_launch_ok kd dirs (grid_launch_settings launch) (grid_launch_capabilities launch) ps aligned vd dom base).
 { eapply (rnn_actual_launch_layout _ _ _ _ _ _ _ _ counter kd dirs Prep Rel Width Align GridIDs Attrs Runtime Ready
   BlockX Positive BY BZ GX Shared Global Distinct).
   - intros k K;exact (proj2 (proj2 (Placement k K))).
   - intros k own mode K Can.
     destruct (Slot k mode own K Can) as [_ [D[A _]]];split;assumption. }
 assert (Binding:forall k,In k global_ids -> argument_environment args k=Some (FloatingMemrefBinding Binary32 (vd 0 k))).
 { intros k K;eapply rnn_argument_lookup_at;[exact Attach|exact IDs|exact (proj1 (Global _ K))]. }
 assert (View:forall k mode, In k global_ids -> rnn_slot_access true k mode=true ->
  rs_view cfg ctx mode m0 (vd 0 k) (Z.of_nat (rnn_serial_extent sd k))).
 { intros k mode K Can;rewrite <-(Sizes k K);exact (proj1 (proj2 (proj2 (proj2 (Slot k mode owner K Can))))). }
 assert (Words:forall k,In k global_ids -> rnn_initialized_slot true k=true ->
  (forall i,word_valid (word k i)) /\ rk_words cfg m0 (vd 0 k) (rnn_serial_extent sd k) (word k) /\
  words_at cfg aligned (view_allocation (vd 0 k)) (rnn_serial_extent sd k) (word k)).
 { intros k K First;destruct (Slot k ReadAccess owner K ltac:(unfold rnn_initialized_slot in First;apply Bool.andb_true_iff in First;exact (proj2 First))) as [_[_[_[_[_ W]]]]].
   exact (W _ First (Sizes k K)). }
 assert (Origins:forall id,existsb (fun e=>Nat.eqb id (entry_identity e)) entries=true ->
  m0 id=aligned id /\ exists a,aligned id=Some a /\ allocation_domain a=GlobalDomain).
 { intros id Listed;destruct (rnn_listed_caller_present _ _ Listed) as [a Found].
   destruct (rnn_rebased_caller_lookup _ _ _ _ _ _ _ _ _ _ Prep Rel Found) as [At D].
   unfold m0;rewrite Found,At;split;[reflexivity|exists a;auto]. }
 assert (Scratch:forall id,existsb (fun e=>Nat.eqb id (entry_identity e)) entries=true -> forall b k,
  0<=b<z dirs*z (rd_hidden kd/rd_units kd) -> In k shared_ids -> view_allocation (vd b k)<>id).
 { intros id Listed b k B K;destruct (rnn_listed_caller_present _ _ Listed) as [a Found].
   pose proof (contract_grid_y _ _ Runtime) as GY;pose proof (contract_grid_z _ _ Runtime) as GZ.
   change (dim_y (launch_grid shape)=1) in GY;change (dim_z (launch_grid shape)=1) in GZ.
   destruct (participants_cover _ _ _ Ready BY BZ GY GZ (contract_full_grid _ _ Runtime) b 0
    ltac:(change (0<=b<dim_x (launch_grid shape));lia) ltac:(change (0<=0<dim_x (launch_block shape));lia)) as [i[q[At[Block _]]]].
   pose proof (nth_error_In _ _ At) as Member.
   destruct (Shared _ K) as [Decl Half].
   destruct (rnn_actual_scratch_key _ _ _ _ _ _ _ _ ext Prep Rel Align q k b Member (rnn_shared_large _ K)
    ltac:(rewrite <-Block;apply (proj1 (participant_block_x _ _ _ Ready BY BZ GY GZ q Member)))
    Decl ltac:(rewrite Width;exact Half)) as [ins[L Eq]].
   change (view_allocation (vd b k)=scratch_identity (instance_reservation ins)) in Eq;rewrite Eq;eapply rnn_prepared_scratch_not_caller;[exact Prep|exact L|exact Found]. }
 assert (Context:check_execution_context Index64 ctx=Returned tt).
 { destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before)) as [_[_[_[_[_[_[_[_[Launch _]]]]]]]]].
   rewrite <-Width;apply serial_execution_context_checked;exact Launch. }
 unfold rnn_serial_argument_ids,global_ids in SerialIDs.
 injection SerialIDs as IW IB IG IH IC IO ICN IHN.
 assert (Outputs: NoDup [view_allocation (vd 0 id_out);view_allocation (vd 0 id_cn);view_allocation (vd 0 id_hn)]).
 { apply NoDup_cons.
   - intros [E|[E|[]]].
     + exact (Distinct id_cn id_out ltac:(cbn;auto 10) ltac:(cbn;auto 10) ltac:(discriminate) E).
     + exact (Distinct id_hn id_out ltac:(cbn;auto 10) ltac:(cbn;auto 10) ltac:(discriminate) E).
   - apply NoDup_cons.
     + intros [E|[]];exact (Distinct id_hn id_cn ltac:(cbn;auto 10) ltac:(cbn;auto 10) ltac:(discriminate) E).
     + apply NoDup_cons;[intros []|apply NoDup_nil]. }
 assert (IOSeparate:forall x, In x [view_allocation (vd 0 id_whh);view_allocation (vd 0 id_bhh);view_allocation (vd 0 id_gx);
   view_allocation (vd 0 id_h0);view_allocation (vd 0 id_c0)] ->
   ~In x [view_allocation (vd 0 id_out);view_allocation (vd 0 id_cn);view_allocation (vd 0 id_hn)]).
 { intros x X E;cbn [In] in X,E;repeat destruct X as [<-|X];try contradiction;
   repeat destruct E as [E|E];try contradiction;
   contradict E;apply Distinct. all: first [apply rnn_global_small;cbv;lia | discriminate]. }
 assert (Vw:=Words id_whh (proj2 (rnn_global_small id_whh) ltac:(cbv;lia)) eq_refl).
 assert (Vb:=Words id_bhh (proj2 (rnn_global_small id_bhh) ltac:(cbv;lia)) eq_refl).
 assert (Vg:=Words id_gx (proj2 (rnn_global_small id_gx) ltac:(cbv;lia)) eq_refl).
 assert (Vh:=Words id_h0 (proj2 (rnn_global_small id_h0) ltac:(cbv;lia)) eq_refl).
 assert (Vc:=Words id_c0 (proj2 (rnn_global_small id_c0) ltac:(cbv;lia)) eq_refl).
 destruct Vw as [ValidW[SW MW]];destruct Vb as [ValidB[SB MB]];destruct Vg as [ValidG[SG MG]];
 destruct Vh as [ValidH[SH MH]];destruct Vc as [ValidC[SC MC]].
 match type of Exec with context [SourceAdmission.source_execution_fuel ?i ?c ?s ?params ?body ?e] =>
 set (fuel:=SourceAdmission.source_execution_fuel i c s params body e) in Exec end.
 rewrite Width in Exec.
 destruct (attach_arguments_exact _ _ _ Attach) as [Sig _].
 assert (ArgIDs:argument_ids args=global_ids).
 { rewrite <-IDs,<-Sig;unfold argument_ids,argument_signature;rewrite map_map;reflexivity. }
 pose proof (Transport fuel Index64 cfg ctx ReturnExit [] args m0 [] sf ArgIDs Context Exec) as Mapped.
 eapply (rnn_serial_pass_caller_bytes rnn_grid_machine_outcome rnn_grid_machine_conforms p _ spec Pass
  launch aligned final vd dom base (word id_whh) (word id_bhh) (word id_gx) (word id_h0) (word id_c0)
  ctx (argument_environment args) m0 _ ReturnExit [] [] sf
  (vd 0 id_whh) (vd 0 id_bhh) (vd 0 id_gx) (vd 0 id_h0) (vd 0 id_c0) (vd 0 id_out) (vd 0 id_cn) (vd 0 id_hn));
 try exact Body;try exact AR;try exact Layout;try exact Machine;try exact Context;
 try exact MW;try exact MB;try exact MG;try exact MH;try exact MC;try exact SW;try exact SB;try exact SG;try exact SH;try exact SC;
 try exact Outputs;try exact IOSeparate;try exact Mapped;try reflexivity;try exact Origins;try exact Scratch.
 all:try (intros i;split;[apply ValidW|split;[apply ValidB|split;[apply ValidG|split;[apply ValidH|apply ValidC]]]]).
 all:try (rewrite IW||rewrite IB||rewrite IG||rewrite IH||rewrite IC||rewrite IO||rewrite ICN||rewrite IHN;
          apply Binding;apply rnn_global_small;cbv;lia).
 all:try (apply View;[apply rnn_global_small;cbv;lia|reflexivity]).
Qed.

Theorem rnn_grid_stage_refines : forall target first second selector schema
 (before:checked_serial_source target first selector schema) plan p spec decoded grid,
 let sk:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before) in
 let kd:=rnn_serial_dims p in let sd:=rsp_sd p in let dirs:=rn_dirs sd in let ext:=rnn_ext kd dirs in
 let shape:=source_plan_shape plan in
 rnn_serial_pass p (decoded_body (decoded_function_region sk))=Some spec ->
 decode_normalized_module (source_contract_index target) second=Some decoded ->
 select_decoded_kernel decoded selector=Some grid -> decoded_body (decoded_function_region grid)=persistent_body spec ->
 source_contract_index target=Index64 -> rnn_natural_alignment (source_contract_memory target) ->
 map fst (decoded_function_parameters sk)=global_ids ->
 map fst (decoded_function_parameters grid)=global_ids ->
 rnn_serial_argument_ids (rsp_ids p)=global_ids ->
 map attribution_identity (decoded_function_attributions grid)=shared_ids ->
 rnn_stage_schema_check true (map snd (decoded_function_parameters sk)) schema ext=true ->
 (forall k,In k global_ids -> ext k=Z.of_nat (rnn_serial_extent sd k)) ->
 (forall k,In k shared_ids -> In (rnn_shared_attribution k (ext k)) (decoded_function_attributions grid) /\
 4*ext k<scalar_half Index64 Index) ->
 dim_x (launch_block shape)=z (rd_threads kd) -> 0<z (rd_threads kd) ->
 dim_y (launch_block shape)=1 -> dim_z (launch_block shape)=1 ->
 dim_x (launch_grid shape)=z dirs*z (rd_hidden kd/rd_units kd) ->
 grid_stage_refines target first second selector schema sk
 (source_stage_launch _ _ _ _ (SerialSourceStage before)) plan.
Proof.
 intros target first second selector schema before plan p spec decoded grid sk kd sd dirs ext shape Pass Decode Select Body
  Width Align IDs GridIDs SerialIDs Attrs Schema Sizes Shared BX Positive BY BZ GX.
 exact (rnn_mapped_grid_stage_refines _ _ _ _ _ before plan p spec decoded grid _
  (rnn_body_transport_id _) Pass Decode Select Body Width Align IDs GridIDs SerialIDs Attrs Schema Sizes Shared BX Positive BY BZ GX).
Qed.
