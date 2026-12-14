(** * The staged input of [loop.map_group_pipeline] in every valid invocation (#1639, step 3b.1).
    From [gp_staged_inputb] (PassCheck.v) and a valid caller input: the argument environment binds the staged
    input [z] to a flat FP32 global view of extent [E] over a live, readable, 4-byte aligned allocation that is
    initialized over all [4*E] bytes, so every word of the staging copy reads
    ([gp_staged_ready], [gp_staged_word]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments ContractAlignment InputFacts.
From Kcert.Analyses.admission Require Import ArgumentAdmission.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedContract.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract Extent PassCheck.
Import ListNotations.
Open Scope Z_scope.

Record gp_staged_facts iw cfg (memory:byte_memory) (dz:memref_descriptor) (E:Z) (az:byte_allocation) : Prop := {
  gs_found : memory (view_allocation dz) = Some az;
  gs_live : allocation_live az = true;
  gs_global : allocation_domain az = GlobalDomain;
  gs_admit : admit_descriptor iw cfg memory dz = Returned tt;
  gs_flat : flat_view dz E;
  gs_base : allocation_base az mod 4 = 0;
  gs_readable : allocation_readable az = true;
  gs_initialized : initialized_bytes az 0 (4 * E);
  gs_extent : 4 * E < scalar_half iw Index;
}.

Theorem gp_staged_input_facts : forall iw cfg schema params values entries arguments plan,
  input_contract_valid iw cfg (map snd params) schema values entries ->
  attach_arguments params values = Returned arguments ->
  gp_staged_inputb iw schema params plan = true ->
  exists E dz az, gp_param_flat params (gpp_z plan) = Some E /\
    argument_environment arguments (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz) /\
    gp_staged_facts iw cfg (listed_memory entries) dz E az.
Proof.
  intros iw cfg schema params values entries arguments plan Valid Attach Check.
  unfold gp_staged_inputb in Check.
  destruct (gp_position params (gpp_z plan)) as [p|] eqn:Pos; [|discriminate].
  destruct (nth_error params p) as [[id ty]|] eqn:Np; [|discriminate].
  destruct (gp_param_flat params (gpp_z plan)) as [E|] eqn:Flat; [|discriminate].
  destruct (find_buffer_requirement (contract_buffers schema) p) as [req|] eqn:Req; [|discriminate].
  repeat rewrite andb_true_iff in Check; destruct Check as [[[[Ty Rd] Al] Init] Ext].
  apply runtime_type_eqb_spec in Ty; subst ty; apply Z.ltb_lt in Ext.
  assert (Sig : nth_error (map snd params) p = Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 E)))
    by (rewrite nth_error_map, Np; reflexivity).
  pose proof Valid as [Types _].
  destruct (nth_error values p) as [value|] eqn:Value.
  2: { exfalso; apply nth_error_None in Value; pose proof (Forall2_length Types) as L.
       assert (p < length (map snd params))%nat by (apply nth_error_Some; rewrite Sig; discriminate).
       lia. }
  destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ p Binary32 Store32 E value Valid Sig Value)
    as [dz [az [-> [View [Found [Live [Global [Admit [Element [_ [Offset [Extents [Strides _]]]]]]]]]]]]].
  destruct (find_buffer_requirement_sound _ _ _ Req) as [Inside Position].
  destruct (input_contract_buffer_fact _ _ _ _ _ _ _ Valid Inside)
    as [view' [az' [View' [Found' [_ [Base [_ [Read [_ Inits]]]]]]]]].
  rewrite Position, View in View'; injection View' as <-.
  rewrite Found in Found'; injection Found' as <-.
  rewrite Offset, Z.mul_0_r, Z.add_0_r in Base.
  pose proof (full_initialization_clause_sound _ _ _ Store32 E p dz _ View Offset Inits Init) as Initialized.
  exists E, dz, az; split; [reflexivity|split].
  { rewrite (gp_argument_lookup _ _ _ _ _ Attach Pos); exact Value. }
  constructor; try assumption.
  - repeat split; assumption.
  - exact (stronger_alignment_respects_storage _ Store32 _ Al Base).
  - exact (Read Rd).
Qed.

(** The staged view is ready for loads in any memory with the caller memory's headers, for every owner context
    that sees global allocations. *)
Theorem gp_staged_ready : forall iw cfg memory other dz E az owner,
  gp_staged_facts iw cfg memory dz E az -> memory_headers_equal memory other ->
  config_alignment cfg Store32 = 4 ->
  view_at iw cfg owner ReadAccess other dz E GlobalDomain (allocation_base az).
Proof.
  intros iw cfg memory other dz E az owner F Headers Alignment.
  apply (view_at_headers iw cfg owner ReadAccess memory); [|exact Headers].
  exists az; split; [|split; [exact (gs_global _ _ _ _ _ _ F)|reflexivity]].
  constructor.
  - exact (gs_flat _ _ _ _ _ _ F).
  - exact (gs_admit _ _ _ _ _ _ F).
  - exact (gs_found _ _ _ _ _ _ F).
  - exact (gs_live _ _ _ _ _ _ F).
  - rewrite (gs_global _ _ _ _ _ _ F); exact I.
  - exact (gs_readable _ _ _ _ _ _ F).
  - exact Alignment.
  - exact (gs_base _ _ _ _ _ _ F).
  - exact (gs_extent _ _ _ _ _ _ F).
Qed.

(** Every staged word is initialized while the staged allocation is unchanged. *)
Theorem gp_staged_word : forall iw cfg memory other dz E az g,
  gp_staged_facts iw cfg memory dz E az -> other (view_allocation dz) = Some az -> 0 <= g < E ->
  word_at other (view_allocation dz) g (word_bytes az g).
Proof.
  intros iw cfg memory other dz E az g F Found Range.
  exact (initialized_words other (view_allocation dz) az E g Found (gs_initialized _ _ _ _ _ _ F) Range).
Qed.
