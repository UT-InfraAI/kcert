(** * The phase-A duplicate views' static facts (#1639 step 4; STATUS "th_dup_ready"), from the pass check's
    duplicate-view conjunct ([PassCheck.gp_dupsb], field [gpf_dups]) and the caller contract:
    - [gp_dup_static_of]: base alignment (Store32-compatible contract entry, view offset 0), [4*E < 2^63], and every
      block's slice inside the extent, for an argument environment of valid attached arguments;
    - [gp_dup_static_closed]: GroupPipelineClosed's [dup_static_closed], per instance and [gp_chain_caseX] case. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR NormalizedStructured
  NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext Interleaving Barrier
  PhaseAdmission NormalizedInvocation SerialInvocation AttributedInvocation LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Analyses.base Require Import ContractAlignment InputFacts.
From Kcert.Analyses.admission Require Import ArgumentAdmission.
From Kcert.Analyses.phases Require Import ViewAccess.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceAdmission OwnedSourcePreparation OwnedSourceStage.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract Extent PassCheck Candidate RunSpec Stage StageChainLe StageX.
Import ListNotations.
Open Scope Z_scope.

Theorem gp_dup_static_of : forall schema params values arguments plan Rm threads grid ciw cfg entries sbody zpos padw,
  runtime_arguments_valid Index64 (map snd params) values -> attach_arguments params values = Returned arguments ->
  input_contract_valid ciw cfg (map snd params) schema values entries ->
  gp_pass_facts schema params plan Rm threads grid -> group_pipeline_check Index64 params sbody zpos Rm padw = Some plan ->
  forall e E dv a, In e (gpp_dupsA plan) -> gp_param_flat params (ge_view e) = Some E ->
  argument_environment arguments (ge_view e) = Some (FloatingMemrefBinding Binary32 dv) ->
  listed_memory entries (view_allocation dv) = Some a ->
  allocation_base a mod 4 = 0 /\ 4 * E < 2^63 /\ forall b, 0 <= b < grid -> gp_base_of plan b e + ge_sz e <= E.
Proof.
  intros schema params values arguments plan Rm threads grid ciw cfg entries sbody zpos padw valid attached contract facts
    source_check e E dv a Ie Flat Bv Fa.
  destruct (gpf_dups _ _ _ _ _ _ facts e Ie) as [p [E' [req [Pos [Flat' [Fq [R [Al [H [Cr [Cd B]]]]]]]]]]].
  rewrite Flat in Flat'; injection Flat' as <-.
  destruct (gp_flat_environment Index64 params values arguments (ge_view e) _ E valid attached Flat Bv) as [dv' [Lv Fv]].
  cbn [runtime_view_layout] in Lv; injection Lv as <-.
  destruct Fv as [_ [Off _]].
  split; [|split].
  - destruct (find_buffer_requirement_sound _ _ _ Fq) as [Inside Position].
    destruct (input_contract_buffer_fact _ _ _ _ _ _ _ contract Inside)
      as [view' [az' [View' [Found' [_ [Base _]]]]]].
    rewrite Position in View'; unfold argument_view in View'.
    rewrite <- (gp_argument_lookup _ _ _ _ _ attached Pos), Bv in View'; injection View' as <-.
    rewrite Fa in Found'; injection Found' as <-.
    rewrite Off, Z.mul_0_r, Z.add_0_r in Base.
    exact (stronger_alignment_respects_storage _ Store32 _ Al Base).
  - change (scalar_half Index64 Index) with (2^63) in H; exact H.
  - intros b Hb; destruct (gpf_grid _ _ _ _ _ _ facts) as [Grid _]; rewrite Grid in Hb.
    destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
    unfold gp_base_of, gp_row_of, gp_col_of.
    assert (Rr : 0 <= b / gpp_D plan < Rm) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|clear - Hb D0; nia]]).
    assert (Rd : 0 <= b mod gpp_D plan < gpp_D plan) by (apply Z.mod_pos_bound; lia).
    clear - Rr Rd Cr Cd B; nia.
Qed.

Section DupStaticClosed.
Local Notation kernel_of serial := (source_stage_kernel _ _ _ _ (SerialSourceStage serial)).
Local Notation params_of serial := (decoded_function_parameters (kernel_of serial)).
Local Notation body_of serial := (decoded_body (decoded_function_region (kernel_of serial))).
Local Notation owned_of prepared := (owned_preparation_kernel _ _ _ _ prepared).

Local Notation interface target source selector schema serial zpos Rm padw threads grid plan prepared :=
  (group_pipeline_check Index64 (params_of serial) (body_of serial) zpos Rm padw=Some plan /\
   gp_pass_checkb schema (params_of serial) plan Rm threads grid=true /\
   decoded_body (decoded_function_region (owned_of prepared))=gp_expected plan threads Index64 /\
   decoded_function_parameters (owned_of prepared)=params_of serial /\
   decoded_function_attributions (owned_of prepared)=gp_declarations plan /\
   source_contract_index target=Index64 /\
   config_alignment (source_contract_memory target) Store32=4).

Theorem gp_dup_static_closed : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  interface target source selector schema serial zpos Rm padw threads grid plan prepared ->
  forall values entries arguments invocation zR final s mid,
  gp_chain_caseX target source selector schema serial threads grid plan candidate prepared values entries arguments invocation zR
    final s mid ->
  forall e E dv a, In e (gpp_dupsA plan) -> gp_param_flat (params_of serial) (ge_view e) = Some E ->
  argument_environment arguments (ge_view e) = Some (FloatingMemrefBinding Binary32 dv) ->
  listed_memory entries (view_allocation dv) = Some a ->
  allocation_base a mod 4 = 0 /\ 4 * E < 2^63 /\ forall b, 0 <= b < grid -> gp_base_of plan b e + ge_sz e <= E.
Proof.
  intros target source selector schema serial zpos Rm padw threads grid plan candidate prepared Interface
    values entries arguments invocation zR final s mid Case.
  pose proof Interface as [Sc [Pc [_ [_ [_ [Ix _]]]]]].
  pose proof Case as [[Caller [Attached _]] _].
  pose proof (gp_pass_check_sound _ _ _ _ _ _ Pc) as Facts.
  destruct Caller as [values' [entries' [Same [Contract _]]]]; injection Same as <- <-.
  unfold decoded_input_contract in Contract; cbn [input_values input_caller serial_input] in Contract.
  assert (Valid : runtime_arguments_valid Index64 (map snd (params_of serial)) values)
    by (destruct Contract as [Args _]; first [exact Args|rewrite Ix in Args; exact Args]).
  exact (gp_dup_static_of schema _ values arguments plan Rm threads grid _ _ entries _ zpos padw Valid Attached Contract Facts Sc).
Qed.
End DupStaticClosed.
