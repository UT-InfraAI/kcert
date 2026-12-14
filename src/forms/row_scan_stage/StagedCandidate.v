(** * The staged candidate's initial threads and memory.
    Each thread starts the candidate body with the caller's arguments and its
    workgroup's tiles. The caller's views keep their allocations in the
    invocation memory; each workgroup's tile, and for a masked scan its word
    tile, is a live, word-aligned scratch allocation visible to that workgroup only. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits FloatingMode FloatingCompute FloatingOps StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan ViewAccess WordMemory PhaseCertificate.
From Kcert.Spec.machine Require Import Trace PhaseAdmission MemoryEquivalence CollectiveRank Progress.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedThread StagedValues StagedTile StagedNext StagedPhases StagedContract SerialFinal StagedInitial StagedPool.
Import ListNotations.
Open Scope Z_scope.

Lemma admit_same_allocation : forall iw cfg first second view,first (view_allocation view)=second (view_allocation view) ->
  admit_descriptor iw cfg first view=admit_descriptor iw cfg second view.
Proof. intros iw cfg first second view Same;unfold admit_descriptor;rewrite Same;reflexivity. Qed.

Lemma listed_member : forall entries id allocation,listed_memory entries id=Some allocation ->
  exists entry,In entry entries /\ entry_identity entry=id /\ entry_allocation entry=allocation.
Proof.
  induction entries as [|entry entries IH];intros id allocation Found;cbn in Found;[discriminate|].
  unfold listed_memory in Found;cbn in Found;destruct (Nat.eqb id (entry_identity entry)) eqn:Same.
  - injection Found as <-;apply Nat.eqb_eq in Same;exists entry;split;[left;reflexivity|split;[symmetry;exact Same|reflexivity]].
  - destruct (IH id allocation Found) as [other [Inside [Id Alloc]]];exists other;split;[right;exact Inside|split;assumption].
Qed.

Lemma nodup_map_same : forall (A B:Type) (f:A->B) items first second,NoDup (map f items) ->
  In first items -> In second items -> f first=f second -> first=second.
Proof.
  intros A B f items;induction items as [|item items IH];intros first second Unique First Second Same;[contradiction|].
  cbn [map] in Unique;inversion Unique as [|? ? Out Rest];subst.
  destruct First as [<-|First];destruct Second as [<-|Second];[reflexivity| | |exact (IH _ _ Rest First Second Same)].
  - exfalso;apply Out;rewrite Same;apply in_map;exact Second.
  - exfalso;apply Out;rewrite <-Same;apply in_map;exact First.
Qed.

Definition staged_tile_declaration (rows_per_block chunks:nat) : static_attribution :=
  {|attribution_identity:=id_tile;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
    attribution_format:=Some Binary32;attribution_offset:=0;
    attribution_extents:=[Z.of_nat rows_per_block*(32*Z.of_nat chunks+1)];attribution_strides:=[1]|}.
(** A masked scan's word tile: [8K+1] words per member row. *)
Definition staged_mtile_declaration (rows_per_block chunks:nat) : static_attribution :=
  {|attribution_identity:=id_mtile;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
    attribution_format:=Some Binary32;attribution_offset:=0;
    attribution_extents:=[Z.of_nat rows_per_block*(8*Z.of_nat chunks+1)];attribution_strides:=[1]|}.
Definition staged_declarations (shape:staged_shape) :=
  staged_tile_declaration (shape_rows_per_block shape) (shape_chunks shape)::
  s_masked shape [staged_mtile_declaration (shape_rows_per_block shape) (shape_chunks shape)].
Definition masked_values (shape:staged_shape) (mask:memref_descriptor) : list runtime_binding :=
  if shape_masked shape then [MemrefBinding mask] else [].

Section Seeds.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Variable capacity:Z.
Variables (values:list runtime_binding) (input output mask:memref_descriptor) (rows:Z).
Hypothesis values_shape:values=[FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++
  masked_values shape mask.
Variables (instances:list attribution_instance) (owner:access_context) (instance minstance:attribution_instance).
Hypothesis lookup:lookup_instance instances (attribution_key (staged_tile_declaration R K) owner)=Some instance.
Hypothesis mlookup:shape_masked shape=true -> lookup_instance instances (attribution_key (staged_mtile_declaration R K) owner)=Some minstance.
Local Notation tile_view:=(attribution_descriptor (staged_tile_declaration R K) (instance_reservation instance)).
Definition seed_mtile_view :=
  if shape_masked shape then attribution_descriptor (staged_mtile_declaration R K) (instance_reservation minstance) else tile_view.

Theorem staged_seed : forall arguments env,attach_arguments (scan_signature (shape_masked shape) capacity) values=Returned arguments ->
  bind_attributions (argument_environment arguments) (staged_declarations shape) instances owner=Returned env ->
  seed_env shape rows input output mask tile_view seed_mtile_view env.
Proof.
  intros arguments env Attached Bound;subst values.
  unfold staged_declarations,seed_mtile_view,masked_values,s_masked in *.
  destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
  - pose proof (mlookup Masked) as Mlookup;rewrite Masked in Attached,Bound|-*.
    cbn in Attached;injection Attached as <-.
    cbn [bind_attributions] in Bound;rewrite lookup in Bound.
    unfold attribution_binding in Bound;cbn [attribution_format staged_tile_declaration] in Bound.
    cbn [bind_fresh argument_environment lookup_argument argument_identity id_tile Nat.eqb bind_execution] in Bound.
    rewrite Mlookup in Bound;unfold attribution_binding in Bound;cbn [attribution_format staged_mtile_declaration] in Bound.
    cbn [bind_fresh argument_environment lookup_argument argument_identity id_mtile id_tile Nat.eqb bind_execution] in Bound.
    injection Bound as <-.
    split;cbn;try reflexivity;try (intros _;reflexivity).
    intros id Range Other Others;destruct (Others Masked) as [Not_mtile Not_mask];unfold id_tile,id_mtile,id_mask in *.
    destruct (Nat.eqb_spec id 2001);[lia|];destruct (Nat.eqb_spec id 2000);[lia|].
    destruct (Nat.eqb_spec id 0);[lia|];destruct (Nat.eqb_spec id 1);[lia|];destruct (Nat.eqb_spec id 2);[lia|].
    destruct (Nat.eqb_spec id 3);[lia|];reflexivity.
  - apply Bool.not_true_is_false in Unmasked;rewrite Unmasked in Attached,Bound|-*.
    cbn in Attached;injection Attached as <-.
    cbn [bind_attributions] in Bound;rewrite lookup in Bound.
    unfold attribution_binding in Bound;cbn [attribution_format staged_tile_declaration] in Bound.
    cbn [bind_fresh argument_environment lookup_argument argument_identity id_tile Nat.eqb bind_execution] in Bound.
    injection Bound as <-.
    split;cbn;try reflexivity;try (intros M;rewrite Unmasked in M;discriminate).
    intros id Range Other _;unfold id_tile in *;destruct (Nat.eqb_spec id 2000);[lia|].
    destruct (Nat.eqb_spec id 0);[lia|];destruct (Nat.eqb_spec id 1);[lia|];destruct (Nat.eqb_spec id 2);[lia|];reflexivity.
Qed.
End Seeds.

From Kcert.Spec.machine Require Import MemoryTotality.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch correspondence.OwnedScratchConstruction
  publication.OwnedPublishedWordArray coalesce.CoalescedPoolStepFacts admission.MappedCollectiveAdmission.

Section Candidate.
Variable sshape:staged_shape.
Local Notation R:=(shape_rows_per_block sshape).
Local Notation K:=(shape_chunks sshape).
Local Notation C:=(shape_columns sshape).
Local Notation W:=(s_width sshape).
Local Notation P:=(s_pitch sshape).
Local Notation MP:=(s_mpitch sshape).
Variable settings:interleaving_settings.
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Hypothesis width:launch_index_width limits=Index64.
Hypothesis alignment:config_alignment cfg Store32=4.
Variable groups:Z.
Hypothesis groups_positive:0<groups.
Hypothesis shape_is:settings_shape settings=staged_launch groups.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Variable capacity:Z.
Hypothesis capacity_bound:4*capacity<2^63.
Local Notation declaration:=(staged_tile_declaration R K).
Local Notation mdeclaration:=(staged_mtile_declaration R K).
Variables (caller:list allocation_entry) (instances:list attribution_instance).
Variable declarations:list static_attribution.
Hypothesis declarations_is:declarations=staged_declarations sshape.
Variable realization:owned_scratch_realization settings declarations caller.
Variable plan:owned_workgroup_plan settings declarations.
Hypothesis instances_is:instances=realized_owned_instances _ _ _ realization.
Variables (capabilities:barrier_capabilities) (values:list runtime_binding) (initial:barrier_state).
Hypothesis initialized:initialize_attributed_invocation settings capabilities (s_staged_body sshape)
  (materialize_participants (settings_shape settings) CompleteLaunchParticipants) (scan_signature (shape_masked sshape) capacity) values caller
  declarations instances=Returned initial.
Variables (input output mask:memref_descriptor) (input_allocation output_allocation mask_allocation:byte_allocation) (rows:Z).
Hypothesis values_shape:values=[FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++
  masked_values sshape mask.
Hypothesis input_facts:view_facts Index64 cfg (listed_memory caller) input capacity input_allocation.
Hypothesis input_readable:allocation_readable input_allocation=true.
Hypothesis input_initialized:initialized_bytes input_allocation 0 (4*capacity).
Hypothesis output_facts:view_facts Index64 cfg (listed_memory caller) output capacity output_allocation.
Hypothesis output_writable:allocation_writable output_allocation=true.
Hypothesis separate:view_allocation input<>view_allocation output.
Hypothesis mask_facts:shape_masked sshape=true -> view_facts Index64 cfg (listed_memory caller) mask (capacity/4) mask_allocation.
Hypothesis mask_readable:shape_masked sshape=true -> allocation_readable mask_allocation=true.
Hypothesis mask_initialized:shape_masked sshape=true -> initialized_bytes mask_allocation 0 (4*(capacity/4)).
Hypothesis mask_separate:shape_masked sshape=true -> view_allocation mask<>view_allocation output.
Hypothesis capacity_words:shape_masked sshape=true -> capacity mod 4=0.
Hypothesis caller_disjoint:allocations_disjoint (listed_memory caller).
Hypothesis rows_capacity:rows*C<=capacity.
Hypothesis rows_nonnegative:0<=rows.
Hypothesis columns_positive:0<C.

Local Notation memory:=(collective_memory initial).
Local Notation threads:=(collective_threads initial).

Lemma initial_origin : check_scratch_extension cfg caller (invocation_reservations instances)=true /\
  memory=listed_memory (invocation_entries caller instances) /\ collective_settings initial=settings /\ launch_pool_complete initial.
Proof.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ initialized) as [_ [_ [Extension _]]].
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ initialized) as [Complete [Settings [Memory _]]].
  split;[exact Extension|split;[exact Memory|split;[exact Settings|exact Complete]]].
Qed.

Lemma caller_kept : forall id allocation,listed_memory caller id=Some allocation -> memory id=Some allocation.
Proof.
  intros id allocation Found;destruct initial_origin as [Extension [Memory _]].
  destruct (listed_member caller id allocation Found) as [entry [Inside [<- <-]]].
  rewrite Memory;unfold invocation_entries;exact (checked_caller_lookup_preserved _ _ _ _ Extension Inside).
Qed.

Lemma caller_view_kept : forall view extent allocation,view_facts Index64 cfg (listed_memory caller) view extent allocation ->
  view_facts Index64 cfg memory view extent allocation.
Proof.
  intros view extent allocation [Found [Live [Global [Admit Rest]]]].
  pose proof (caller_kept _ _ Found) as Kept.
  split;[exact Kept|split;[exact Live|split;[exact Global|split;[|exact Rest]]]].
  rewrite <-Admit;apply admit_same_allocation;rewrite Kept,Found;reflexivity.
Qed.

Definition tile_instance block := lookup_instance instances (id_tile,WorkgroupDomain (Z.to_N block)).
Definition mtile_instance block := lookup_instance instances (id_mtile,WorkgroupDomain (Z.to_N block)).
Definition tile_of_instance (instance:option attribution_instance) :=
  match instance with Some found=>attribution_descriptor declaration (instance_reservation found) | None=>input end.
Definition staged_tile block := tile_of_instance (match tile_instance block with Some found=>Some found | None=>tile_instance 0 end).
Definition staged_tile_base block :=
  match match tile_instance block with Some found=>Some found | None=>tile_instance 0 end with
  | Some found=>scratch_abstract_base (instance_reservation found) | None=>0 end.
Definition staged_tile_domain block := WorkgroupDomain (Z.to_N block).
(** A masked scan's word tile of a block; an unmasked scan has none and names its tile. *)
Definition mtile_of_instance (instance:option attribution_instance) :=
  match instance with Some found=>attribution_descriptor mdeclaration (instance_reservation found) | None=>input end.
Definition staged_mtile block := if shape_masked sshape then
  mtile_of_instance (match mtile_instance block with Some found=>Some found | None=>mtile_instance 0 end) else staged_tile block.
Definition staged_mtile_base block := if shape_masked sshape then
  match match mtile_instance block with Some found=>Some found | None=>mtile_instance 0 end with
  | Some found=>scratch_abstract_base (instance_reservation found) | None=>0 end else staged_tile_base block.

Lemma pool_order : coalesced_pool_order (staged_launch groups) threads.
Proof.
  pose proof (coalesced_attributed_pool_order _ _ _ _ _ _ _ _ _ initialized) as Order;rewrite shape_is in Order;exact Order.
Qed.

Lemma thread_owner_member : forall thread,In thread threads ->
  In (physical_access_context (thread_context (collective_thread thread))) (owned_workgroup_owners (settings_shape settings)).
Proof.
  intros thread Inside;unfold owned_workgroup_owners;rewrite shape_is,<-pool_order,map_map.
  apply in_map_iff;exists thread;split;[reflexivity|exact Inside].
Qed.

(** Every workgroup owner finds each declared tile, a ready word array in its own workgroup domain. *)
Theorem owner_declared : forall owner decl extent,In owner (owned_workgroup_owners (settings_shape settings)) -> In decl declarations ->
  attribution_kind_id decl=WorkgroupAttribution -> attribution_element decl=Store32 -> attribution_offset decl=0 ->
  attribution_extents decl=[extent] -> attribution_strides decl=[1] ->
  exists instance,lookup_instance instances (attribution_key decl owner)=Some instance /\
    memory (scratch_identity (instance_reservation instance))=Some (scratch_allocation (instance_reservation instance)) /\
    scratch_domain (scratch_owner_id (instance_reservation instance))=WorkgroupDomain (context_block owner) /\
    dense_owned_word_access Index64 cfg owner memory (attribution_descriptor decl (instance_reservation instance)) extent.
Proof.
  intros owner decl extent Owner Decl Kind Element Offset Extents Strides.
  destruct initial_origin as [Extension [Memory _]].
  destruct (owned_dense_word_access_derived settings declarations caller plan realization owner decl extent memory
    Owner Decl Kind Element Offset Extents Strides alignment
    ltac:(rewrite Memory,<-instances_is;apply memory_initialized_extension_refl)) as [instance [Lookup Dense]].
  rewrite <-instances_is in Lookup;rewrite width in Dense.
  destruct (owned_workgroup_declared_layout _ _ plan caller owner decl Owner Decl) as [other [Other [_ Domain]]].
  rewrite <-(realized_owned_generated _ _ _ realization),<-instances_is,Lookup in Other;injection Other as <-.
  exists instance;split;[exact Lookup|split;[|split;[rewrite Domain;unfold attribution_domain;rewrite Kind;reflexivity|exact Dense]]].
  rewrite Memory;apply (checked_scratch_lookup _ _ _ _ Extension).
  unfold invocation_reservations;apply in_map;exact (proj1 (lookup_instance_in _ _ _ Lookup)).
Qed.

Lemma dense_view_at : forall owner view extent allocation mode,
  dense_owned_word_access Index64 cfg owner memory view extent -> memory (view_allocation view)=Some allocation ->
  4*extent<2^63 -> view_at Index64 cfg owner mode memory view extent (allocation_domain allocation) (allocation_base allocation).
Proof.
  intros owner view extent allocation mode [Admit Element Offset Extents Strides [actual [Found [Live [Read [Write [Visible Base]]]]]] Align]
    Allocation Extent.
  rewrite Found in Allocation;injection Allocation as <-.
  exists actual;split;[|split;reflexivity].
  split;try assumption.
  - repeat split;assumption.
  - destruct mode;assumption.
Qed.

Lemma thread_checked : forall thread,In thread threads ->
  check_execution_context Index64 (plan_context settings thread)=Returned tt /\
  check_bound_launch_context limits (settings_shape settings) (thread_context (collective_thread thread))=Returned tt.
Proof.
  intros thread Inside;destruct initial_origin as [_ [_ [Settings [[Valid _] _]]]].
  destruct Valid as [_ [_ [Bound _]]];cbn [project_collective machine_settings machine_threads] in Bound.
  rewrite Settings in Bound;unfold pool_bound in Bound;pose proof (proj1 (Forall_forall _ _) Bound) as Bound2;clear Bound;rename Bound2 into Bound.
  destruct (Bound (collective_thread thread) ltac:(apply in_map;exact Inside)) as [Shape Valid'].
  pose proof (coalesced_valid_bound_context _ _ _ Shape Valid') as Checked.
  split;[|exact Checked].
  unfold plan_context;rewrite <-width;exact (bound_context_execution _ _ _ Checked).
Qed.

Lemma thread_owner_block : forall index thread,nth_error threads index=Some thread ->
  context_block (physical_access_context (thread_context (collective_thread thread)))=Z.to_N (thread_block thread).
Proof.
  intros index thread Found;destruct (pool_ranges groups groups_positive threads pool_order index thread Found) as [_ [_ Id]].
  exact Id.
Qed.

Lemma tile_declared : In declaration declarations.
Proof. rewrite declarations_is;left;reflexivity. Qed.
Lemma mtile_declared : shape_masked sshape=true -> In mdeclaration declarations.
Proof. intros Masked;rewrite declarations_is;unfold staged_declarations,s_masked;rewrite Masked;right;left;reflexivity. Qed.

Lemma thread_tile : forall index thread,nth_error threads index=Some thread ->
  exists instance,tile_instance (thread_block thread)=Some instance /\
    lookup_instance instances (attribution_key declaration (physical_access_context (thread_context (collective_thread thread))))=
      Some instance /\
    memory (scratch_identity (instance_reservation instance))=Some (scratch_allocation (instance_reservation instance)) /\
    scratch_domain (scratch_owner_id (instance_reservation instance))=WorkgroupDomain (Z.to_N (thread_block thread)) /\
    dense_owned_word_access Index64 cfg (physical_access_context (thread_context (collective_thread thread))) memory
      (attribution_descriptor declaration (instance_reservation instance)) (Z.of_nat R*P).
Proof.
  intros index thread Found.
  destruct (owner_declared _ declaration (Z.of_nat R*P) (thread_owner_member thread (nth_error_In _ _ Found)) tile_declared
    eq_refl eq_refl eq_refl eq_refl eq_refl) as [instance [Lookup [Scratch [Domain Dense]]]].
  rewrite (thread_owner_block index thread Found) in Domain.
  exists instance;split;[|split;[exact Lookup|split;[exact Scratch|split;[exact Domain|exact Dense]]]].
  unfold tile_instance;rewrite <-Lookup;unfold attribution_key;cbn [attribution_identity staged_tile_declaration attribution_domain
    attribution_kind_id];rewrite (thread_owner_block index thread Found);reflexivity.
Qed.
Lemma thread_mtile : forall index thread,nth_error threads index=Some thread -> shape_masked sshape=true ->
  exists instance,mtile_instance (thread_block thread)=Some instance /\
    lookup_instance instances (attribution_key mdeclaration (physical_access_context (thread_context (collective_thread thread))))=
      Some instance /\
    memory (scratch_identity (instance_reservation instance))=Some (scratch_allocation (instance_reservation instance)) /\
    scratch_domain (scratch_owner_id (instance_reservation instance))=WorkgroupDomain (Z.to_N (thread_block thread)) /\
    dense_owned_word_access Index64 cfg (physical_access_context (thread_context (collective_thread thread))) memory
      (attribution_descriptor mdeclaration (instance_reservation instance)) (Z.of_nat R*MP).
Proof.
  intros index thread Found Masked.
  destruct (owner_declared _ mdeclaration (Z.of_nat R*MP) (thread_owner_member thread (nth_error_In _ _ Found)) (mtile_declared Masked)
    eq_refl eq_refl eq_refl eq_refl eq_refl) as [instance [Lookup [Scratch [Domain Dense]]]].
  rewrite (thread_owner_block index thread Found) in Domain.
  exists instance;split;[|split;[exact Lookup|split;[exact Scratch|split;[exact Domain|exact Dense]]]].
  unfold mtile_instance;rewrite <-Lookup;unfold attribution_key;cbn [attribution_identity staged_mtile_declaration attribution_domain
    attribution_kind_id];rewrite (thread_owner_block index thread Found);reflexivity.
Qed.

Lemma tile_extent : 4*(Z.of_nat R*P)<2^63.
Proof. unfold s_pitch,s_width;nia. Qed.
Lemma mtile_extent : 4*(Z.of_nat R*MP)<2^63.
Proof. unfold s_mpitch;nia. Qed.

(** The mask's word count: a quarter of the capacity; an unmasked scan reads no mask, and bounds it by the capacity. *)
Definition mask_extent:=if shape_masked sshape then capacity/4 else capacity.
Lemma mask_extent_range : rows*C<=4*mask_extent.
Proof.
  unfold mask_extent;destruct (Bool.bool_dec (shape_masked sshape) true) as [Masked|Unmasked].
  - rewrite Masked;pose proof (Z.div_mod capacity 4 ltac:(lia)) as Split;rewrite (capacity_words Masked),Z.add_0_r in Split;lia.
  - apply Bool.not_true_is_false in Unmasked;rewrite Unmasked;nia.
Qed.
Lemma mask_extent_masked : shape_masked sshape=true -> mask_extent=capacity/4.
Proof. intros Masked;unfold mask_extent;rewrite Masked;reflexivity. Qed.

Theorem thread_pool_facts : forall index thread,nth_error threads index=Some thread ->
  pool_thread sshape settings memory rows (Z.to_nat groups) (word_bytes input_allocation) (word_bytes mask_allocation) input GlobalDomain
    (allocation_base input_allocation) output GlobalDomain (allocation_base output_allocation) capacity mask GlobalDomain
    (allocation_base mask_allocation) mask_extent
    staged_tile staged_tile_domain staged_tile_base staged_mtile staged_tile_domain staged_mtile_base thread_lane thread_block thread.
Proof.
  intros index thread Found;pose proof (nth_error_In _ _ Found) as Inside.
  destruct (pool_ranges groups groups_positive threads pool_order index thread Found) as [Lane [Block Id]].
  destruct (thread_tile index thread Found) as [instance [Tile [Lookup [Scratch [Domain Dense]]]]].
  assert (Descriptor:staged_tile (thread_block thread)=attribution_descriptor declaration (instance_reservation instance))
    by (unfold staged_tile;rewrite Tile;reflexivity).
  assert (Base:staged_tile_base (thread_block thread)=scratch_abstract_base (instance_reservation instance))
    by (unfold staged_tile_base;rewrite Tile;reflexivity).
  assert (Mtile:exists minstance,(shape_masked sshape=true ->
      lookup_instance instances (attribution_key mdeclaration (physical_access_context (thread_context (collective_thread thread))))=
        Some minstance) /\
      staged_mtile (thread_block thread)=seed_mtile_view sshape instance minstance /\
      (shape_masked sshape=true ->
        staged_mtile_base (thread_block thread)=scratch_abstract_base (instance_reservation minstance) /\
        memory (scratch_identity (instance_reservation minstance))=Some (scratch_allocation (instance_reservation minstance)) /\
        scratch_domain (scratch_owner_id (instance_reservation minstance))=WorkgroupDomain (Z.to_N (thread_block thread)) /\
        dense_owned_word_access Index64 cfg (physical_access_context (thread_context (collective_thread thread))) memory
          (attribution_descriptor mdeclaration (instance_reservation minstance)) (Z.of_nat R*MP))).
  { destruct (Bool.bool_dec (shape_masked sshape) true) as [Masked|Unmasked].
    - destruct (thread_mtile index thread Found Masked) as [minstance [Mtile_instance [Mlookup [Mscratch [Mdomain Mdense]]]]].
      exists minstance;split;[intros _;exact Mlookup|split].
      + unfold staged_mtile,seed_mtile_view;rewrite Masked,Mtile_instance;reflexivity.
      + intros _;unfold staged_mtile_base;rewrite Masked,Mtile_instance.
        split;[reflexivity|split;[exact Mscratch|split;[exact Mdomain|exact Mdense]]].
    - apply Bool.not_true_is_false in Unmasked.
      exists instance;split;[intros M;rewrite Unmasked in M;discriminate|split;[|intros M;rewrite Unmasked in M;discriminate]].
      unfold staged_mtile,seed_mtile_view;rewrite Unmasked;exact Descriptor. }
  destruct Mtile as [minstance [Mlookup [Mdescriptor Mfacts]]].
  split.
  - exact (proj1 (thread_checked thread Inside)).
  - reflexivity.
  - reflexivity.
  - exact Lane.
  - rewrite Z2Nat.id by lia;exact Block.
  - exact Id.
  - destruct (coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ thread initialized Inside) as [arguments [Attached [Bound [State _]]]].
    exists (coalesced_entry_environment thread);split;[rewrite State;reflexivity|].
    rewrite declarations_is in Bound.
    rewrite Descriptor,Mdescriptor;eapply staged_seed;[exact values_shape|exact Lookup|exact Mlookup|exact Attached|exact Bound].
  - split.
    + apply view_facts_ready;[apply caller_view_kept,input_facts|exact input_readable|exact alignment|
        change (scalar_half Index64 Index) with (2^63);lia].
    + intros g Range;destruct (caller_view_kept _ _ _ input_facts) as [Found_input _].
      apply (initialized_words _ _ _ capacity g Found_input input_initialized);lia.
  - intros Masked;rewrite (mask_extent_masked Masked);split.
    + apply view_facts_ready;[apply caller_view_kept,mask_facts,Masked|exact (mask_readable Masked)|exact alignment|].
      change (scalar_half Index64 Index) with (2^63).
      assert (0<=capacity/4*4<=capacity) by (pose proof (Z.mul_div_le capacity 4);split;[apply Z.mul_nonneg_nonneg;[apply Z.div_pos|];lia|lia]).
      lia.
    + intros q Range;destruct (caller_view_kept _ _ _ (mask_facts Masked)) as [Found_mask _].
      apply (initialized_words _ _ _ (capacity/4) q Found_mask (mask_initialized Masked));lia.
  - apply view_facts_ready;[apply caller_view_kept,output_facts|exact output_writable|exact alignment|
      change (scalar_half Index64 Index) with (2^63);lia].
  - rewrite Descriptor,Base;unfold staged_tile_domain;rewrite <-Domain.
    change (scratch_domain (scratch_owner_id (instance_reservation instance))) with (allocation_domain (scratch_allocation (instance_reservation instance))).
    change (scratch_abstract_base (instance_reservation instance)) with (allocation_base (scratch_allocation (instance_reservation instance))).
    pose proof tile_extent as Extent.
    split;apply dense_view_at;[exact Dense|exact Scratch|exact Extent|exact Dense|exact Scratch|exact Extent].
  - intros Masked;destruct (Mfacts Masked) as [Mbase [Mscratch [Mdomain Mdense]]].
    rewrite Mdescriptor,Mbase;unfold seed_mtile_view;rewrite Masked;unfold staged_tile_domain;rewrite <-Mdomain.
    change (scratch_domain (scratch_owner_id (instance_reservation minstance))) with (allocation_domain (scratch_allocation (instance_reservation minstance))).
    change (scratch_abstract_base (instance_reservation minstance)) with (allocation_base (scratch_allocation (instance_reservation minstance))).
    pose proof mtile_extent as Extent.
    split;apply dense_view_at;[exact Mdense|exact Mscratch|exact Extent|exact Mdense|exact Mscratch|exact Extent].
Qed.

(** ** The remaining pool facts *)
Lemma nodup_app_apart : forall (A:Type) (first second:list A) item,NoDup (first++second) -> In item first -> ~In item second.
Proof.
  intros A first second item;induction first as [|head first IH];intros Unique Inside Other;[contradiction|].
  inversion Unique as [|? ? Out Rest];subst;destruct Inside as [<-|Inside].
  - apply Out,in_or_app;right;exact Other.
  - exact (IH Rest Inside Other).
Qed.

Lemma block_zero_tile : exists instance,tile_instance 0=Some instance.
Proof.
  destruct (pool_cover groups groups_positive threads pool_order 0 0 ltac:(lia) ltac:(lia)) as [index [thread [Found [Block _]]]].
  destruct (thread_tile index thread Found) as [instance [Tile _]];rewrite Block in Tile;exists instance;exact Tile.
Qed.
Lemma block_zero_mtile : shape_masked sshape=true -> exists instance,mtile_instance 0=Some instance.
Proof.
  intros Masked;destruct (pool_cover groups groups_positive threads pool_order 0 0 ltac:(lia) ltac:(lia)) as [index [thread [Found [Block _]]]].
  destruct (thread_mtile index thread Found Masked) as [instance [Tile _]];rewrite Block in Tile;exists instance;exact Tile.
Qed.

Lemma scratch_not_caller : forall instance id allocation,In instance instances -> listed_memory caller id=Some allocation ->
  scratch_identity (instance_reservation instance)<>id.
Proof.
  intros instance id allocation Inside Found Same;destruct initial_origin as [Extension _].
  destruct (check_finite_memory_sound _ _ Extension) as [Unique _].
  destruct (listed_member caller id allocation Found) as [entry [Entry [Id _]]].
  unfold extended_entries in Unique;rewrite map_app in Unique.
  apply (nodup_app_apart _ _ _ (entry_identity entry) Unique);[apply in_map;exact Entry|].
  rewrite map_map;apply in_map_iff;exists (instance_reservation instance);split;[cbn;congruence|].
  unfold invocation_reservations;apply in_map;exact Inside.
Qed.

Lemma staged_tile_scratch : forall block,exists instance,In instance instances /\
  view_allocation (staged_tile block)=scratch_identity (instance_reservation instance).
Proof.
  intros block;destruct block_zero_tile as [zero Zero];unfold staged_tile.
  destruct (tile_instance block) as [instance|] eqn:Tile.
  - exists instance;split;[exact (proj1 (lookup_instance_in _ _ _ Tile))|reflexivity].
  - rewrite Zero;exists zero;split;[exact (proj1 (lookup_instance_in _ _ _ Zero))|reflexivity].
Qed.
Lemma staged_mtile_scratch : forall block,exists instance,In instance instances /\
  view_allocation (staged_mtile block)=scratch_identity (instance_reservation instance).
Proof.
  intros block;unfold staged_mtile;destruct (Bool.bool_dec (shape_masked sshape) true) as [Masked|Unmasked].
  - rewrite Masked;destruct (block_zero_mtile Masked) as [zero Zero].
    destruct (mtile_instance block) as [instance|] eqn:Tile.
    + exists instance;split;[exact (proj1 (lookup_instance_in _ _ _ Tile))|reflexivity].
    + rewrite Zero;exists zero;split;[exact (proj1 (lookup_instance_in _ _ _ Zero))|reflexivity].
  - apply Bool.not_true_is_false in Unmasked;rewrite Unmasked;apply staged_tile_scratch.
Qed.

Lemma tile_not_output : forall block,view_allocation (staged_tile block)<>view_allocation output.
Proof.
  intros block;destruct (staged_tile_scratch block) as [instance [Inside ->]].
  destruct output_facts as [Found _];exact (scratch_not_caller instance _ _ Inside Found).
Qed.
Lemma mtile_not_output : forall block,view_allocation (staged_mtile block)<>view_allocation output.
Proof.
  intros block;destruct (staged_mtile_scratch block) as [instance [Inside ->]].
  destruct output_facts as [Found _];exact (scratch_not_caller instance _ _ Inside Found).
Qed.
Lemma input_not_tile' : forall block,view_allocation input<>view_allocation (staged_tile block).
Proof.
  intros block Same;destruct (staged_tile_scratch block) as [instance [Inside Id]];rewrite Id in Same.
  destruct input_facts as [Found _];exact (scratch_not_caller instance _ _ Inside Found (eq_sym Same)).
Qed.
Lemma input_not_mtile' : forall block,view_allocation input<>view_allocation (staged_mtile block).
Proof.
  intros block Same;destruct (staged_mtile_scratch block) as [instance [Inside Id]];rewrite Id in Same.
  destruct input_facts as [Found _];exact (scratch_not_caller instance _ _ Inside Found (eq_sym Same)).
Qed.
Lemma mask_not_tile' : forall block,shape_masked sshape=true -> view_allocation mask<>view_allocation (staged_tile block).
Proof.
  intros block Masked Same;destruct (staged_tile_scratch block) as [instance [Inside Id]];rewrite Id in Same.
  destruct (mask_facts Masked) as [Found _];exact (scratch_not_caller instance _ _ Inside Found (eq_sym Same)).
Qed.
Lemma mask_not_mtile' : forall block,shape_masked sshape=true -> view_allocation mask<>view_allocation (staged_mtile block).
Proof.
  intros block Masked Same;destruct (staged_mtile_scratch block) as [instance [Inside Id]];rewrite Id in Same.
  destruct (mask_facts Masked) as [Found _];exact (scratch_not_caller instance _ _ Inside Found (eq_sym Same)).
Qed.

(** A block's two tiles are distinct scratch allocations, apart in the block's workgroup memory. *)
Lemma block_tiles : forall block,0<=block<groups -> shape_masked sshape=true ->
  exists tinstance minstance,tile_instance block=Some tinstance /\ mtile_instance block=Some minstance /\
    In tinstance instances /\ In minstance instances /\
    staged_tile block=attribution_descriptor declaration (instance_reservation tinstance) /\
    staged_mtile block=attribution_descriptor mdeclaration (instance_reservation minstance) /\
    staged_tile_base block=scratch_abstract_base (instance_reservation tinstance) /\
    staged_mtile_base block=scratch_abstract_base (instance_reservation minstance) /\
    scratch_domain (scratch_owner_id (instance_reservation tinstance))=WorkgroupDomain (Z.to_N block) /\
    scratch_domain (scratch_owner_id (instance_reservation minstance))=WorkgroupDomain (Z.to_N block) /\
    scratch_byte_size (instance_reservation tinstance)=4*(Z.of_nat R*P) /\
    scratch_byte_size (instance_reservation minstance)=4*(Z.of_nat R*MP).
Proof.
  intros block Block Masked.
  destruct (pool_cover groups groups_positive threads pool_order block 0 Block ltac:(lia)) as [index [thread [Found [Same _]]]].
  destruct (thread_tile index thread Found) as [tinstance [Tile [Lookup [_ [Domain _]]]]].
  destruct (thread_mtile index thread Found Masked) as [minstance [Mtile [Mlookup [_ [Mdomain _]]]]].
  rewrite Same in Tile,Domain,Mtile,Mdomain.
  exists tinstance,minstance;split;[exact Tile|split;[exact Mtile|split;[exact (proj1 (lookup_instance_in _ _ _ Tile))|split;
    [exact (proj1 (lookup_instance_in _ _ _ Mtile))|]]]].
  split;[unfold staged_tile;rewrite Tile;reflexivity|].
  split;[unfold staged_mtile;rewrite Masked,Mtile;reflexivity|].
  split;[unfold staged_tile_base;rewrite Tile;reflexivity|].
  split;[unfold staged_mtile_base;rewrite Masked,Mtile;reflexivity|].
  split;[exact Domain|split;[exact Mdomain|]].
  rewrite instances_is in Lookup,Mlookup.
  rewrite (owned_workgroup_exact_capacity settings declarations plan caller _ declaration tinstance tile_declared
    ltac:(rewrite <-(realized_owned_generated _ _ _ realization);exact Lookup)).
  rewrite (owned_workgroup_exact_capacity settings declarations plan caller _ mdeclaration minstance (mtile_declared Masked)
    ltac:(rewrite <-(realized_owned_generated _ _ _ realization);exact Mlookup)).
  unfold attribution_bytes,attribution_elements;cbn [attribution_element attribution_extents staged_tile_declaration
    staged_mtile_declaration fold_right storage_bytes];unfold s_pitch,s_width,s_mpitch;lia.
Qed.

Lemma tiles_apart' : forall block,0<=block<groups -> shape_masked sshape=true ->
  view_allocation (staged_mtile block)<>view_allocation (staged_tile block).
Proof.
  intros block Block Masked Same.
  destruct (block_tiles block Block Masked) as [tinstance [minstance [Tile [Mtile [Tin [Min [Td [Md _]]]]]]]].
  rewrite Td,Md in Same;cbn [view_allocation attribution_descriptor] in Same.
  destruct initial_origin as [Extension _];destruct (check_finite_memory_sound _ _ Extension) as [Unique _].
  unfold extended_entries in Unique;rewrite map_app in Unique;apply NoDup_app_remove_l in Unique.
  rewrite map_map in Unique;unfold invocation_reservations in Unique;rewrite map_map in Unique.
  pose proof (nodup_map_same _ _ (fun instance=>entry_identity (scratch_entry (instance_reservation instance))) instances
    minstance tinstance Unique Min Tin Same) as Equal;subst minstance.
  apply lookup_instance_in in Tile as [_ Key];apply lookup_instance_in in Mtile as [_ Key'].
  rewrite Key in Key';injection Key' as E;unfold id_tile,id_mtile in E;lia.
Qed.
(** Tiles of different blocks may share any address; only a block's own tiles must lie apart. *)
Lemma tiles_disjoint' : forall block,0<=block<groups -> shape_masked sshape=true ->
  staged_tile_base block+4*(Z.of_nat R*P)<=staged_mtile_base block \/
  staged_mtile_base block+4*(Z.of_nat R*MP)<=staged_tile_base block.
Proof.
  intros block Block Masked.
  destruct (block_tiles block Block Masked) as [tinstance [minstance [Tile [Mtile [Tin [Min [Td [Md [Tb [Mb [Tdom [Mdom [Tsize Msize]]]]]]]]]]]]].
  destruct initial_origin as [Extension [Memory _]];destruct (check_finite_memory_sound _ _ Extension) as [_ [_ [_ Disjoint]]].
  pose proof (tiles_apart' block Block Masked) as Apart;rewrite Td,Md in Apart;cbn [view_allocation attribution_descriptor] in Apart.
  assert (Look:forall instance,In instance instances ->
      listed_memory (extended_entries caller (invocation_reservations instances)) (scratch_identity (instance_reservation instance))=
      Some (scratch_allocation (instance_reservation instance))).
  { intros instance Inside;apply (checked_scratch_lookup _ _ _ _ Extension);unfold invocation_reservations;apply in_map;exact Inside. }
  destruct (Disjoint _ _ _ _ Apart (Look _ Min) (Look _ Tin) eq_refl eq_refl) as [Before|After].
  - cbn [allocation_domain scratch_allocation];rewrite Mdom,Tdom;reflexivity.
  - cbn [allocation_base allocation_size scratch_allocation] in Before;rewrite Tb,Mb;right;lia.
  - cbn [allocation_base allocation_size scratch_allocation] in After;rewrite Tb,Mb;left;lia.
Qed.

Lemma view_size : forall view allocation mode extent,view_facts Index64 cfg (listed_memory caller) view extent allocation ->
  access_permission mode allocation=true -> 4*extent<2^63 -> 4*extent<=allocation_size allocation \/ extent<=0.
Proof.
  intros view allocation mode extent Facts Permission Bound.
  destruct (Z_le_gt_dec extent 0) as [Empty|Positive];[right;exact Empty|left].
  pose proof (view_facts_ready _ _ _ _ _ _ {|context_block:=0;context_thread:=0|} mode Facts Permission alignment
    ltac:(change (scalar_half Index64 Index) with (2^63);lia)) as [actual [Ready [_ _]]].
  destruct Facts as [Found _];rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Found;injection Found as ->.
  pose proof (flat_bytes_inside _ _ _ _ _ _ _ _ (extent-1) Ready ltac:(lia));lia.
Qed.
Lemma size_nonnegative : forall view allocation extent,view_facts Index64 cfg (listed_memory caller) view extent allocation ->
  0<=allocation_size allocation.
Proof.
  intros view allocation extent [Found [_ [_ [Admit _]]]];unfold admit_descriptor in Admit.
  destruct (descriptor_shape_check _ _);[|discriminate];rewrite Found in Admit.
  destruct (allocation_validb cfg allocation) eqn:Valid;[|discriminate].
  apply Bool.andb_true_iff in Valid as [[_ Size]%Bool.andb_true_iff _];apply Z.leb_le in Size;exact Size.
Qed.

Lemma input_output_apart : GlobalDomain<>GlobalDomain \/
  allocation_base input_allocation+4*(rows*C)<=allocation_base output_allocation \/
  allocation_base output_allocation+4*(rows*C)<=allocation_base input_allocation.
Proof.
  right;pose proof (view_size input input_allocation ReadAccess capacity input_facts input_readable capacity_bound) as In_size.
  pose proof (view_size output output_allocation WriteAccess capacity output_facts output_writable capacity_bound) as Out_size.
  pose proof (size_nonnegative _ _ _ input_facts);pose proof (size_nonnegative _ _ _ output_facts).
  assert (0<=rows*C) by nia.
  destruct input_facts as [Found_in [Live_in [Global_in _]]];destruct output_facts as [Found_out [Live_out [Global_out _]]].
  destruct (caller_disjoint _ _ _ _ separate Found_in Found_out Live_in Live_out ltac:(congruence)) as [Before|After];lia.
Qed.
Lemma mask_output_apart : shape_masked sshape=true -> GlobalDomain<>GlobalDomain \/
  allocation_base mask_allocation+4*mask_extent<=allocation_base output_allocation \/
  allocation_base output_allocation+4*(rows*C)<=allocation_base mask_allocation.
Proof.
  intros Masked;right;rewrite (mask_extent_masked Masked).
  assert (Quarter:4*(capacity/4)<2^63) by (pose proof (Z.mul_div_le capacity 4);lia).
  pose proof (view_size mask mask_allocation ReadAccess (capacity/4) (mask_facts Masked) (mask_readable Masked) Quarter) as Mask_size.
  pose proof (view_size output output_allocation WriteAccess capacity output_facts output_writable capacity_bound) as Out_size.
  pose proof (size_nonnegative _ _ _ (mask_facts Masked));pose proof (size_nonnegative _ _ _ output_facts).
  assert (0<=rows*C) by nia.
  assert (0<=capacity/4) by (apply Z.div_pos;lia).
  destruct (mask_facts Masked) as [Found_mask [Live_mask [Global_mask _]]];destruct output_facts as [Found_out [Live_out [Global_out _]]].
  destruct (caller_disjoint _ _ _ _ (mask_separate Masked) Found_mask Found_out Live_mask Live_out ltac:(congruence)) as [Before|After];lia.
Qed.

(** ** The candidate's phase plan, certificate and finished memory *)
Hypothesis rows_bound:rows<2^62.
Hypothesis pairs_range:(R*K<=64)%nat.
Variable tiles:nat.
Hypothesis tiles_range:(1<=tiles)%nat.
Hypothesis columns_tiles:C=Z.of_nat tiles*W.
Hypothesis grid_bound:(Z.of_nat (Z.to_nat groups)*Z.of_nat R+1)*(C+W+64)<2^62.
Hypothesis rows_covered:rows<=Z.of_nat (Z.to_nat groups)*Z.of_nat R.
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation sshape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits sshape).
Hypothesis masked_forward:shape_masked sshape=true -> shape_reverse sshape=false.
Hypothesis masked_chunks:shape_masked sshape=true -> (4*(K/4)=K)%nat.

Local Notation plan_of:=(staged_plan sshape settings threads memory tiles).

Lemma groups_range : forall block,0<=block<Z.of_nat (Z.to_nat groups) -> 0<=block<groups.
Proof. intros block Block;rewrite Z2Nat.id in Block by lia;exact Block. Qed.

Theorem candidate_plan_valid : phase_plan_valid settings threads memory plan_of.
Proof.
  apply (staged_plan_valid sshape settings width threads memory rows rows_nonnegative rows_bound members_range chunks_range pairs_range
    tiles tiles_range columns_tiles (Z.to_nat groups) grid_bound masked_forward masked_chunks (word_bytes input_allocation)
    (word_bytes mask_allocation) input GlobalDomain (allocation_base input_allocation) output GlobalDomain (allocation_base output_allocation)
    capacity rows_capacity mask GlobalDomain (allocation_base mask_allocation) mask_extent mask_extent_range
    staged_tile staged_tile_domain staged_tile_base staged_mtile staged_tile_domain staged_mtile_base mode code operation initial_ok
    thread_lane thread_block thread_pool_facts tile_not_output mtile_not_output).
  - intros block Block Masked;exact (tiles_apart' block (groups_range block Block) Masked).
  - exact input_not_tile'.
  - exact input_not_mtile'.
  - exact separate.
  - exact mask_not_tile'.
  - exact mask_not_mtile'.
  - exact mask_separate.
  - intros block lane Block Lane;rewrite Z2Nat.id in Block by lia.
    exact (pool_cover groups groups_positive threads pool_order block lane Block Lane).
  - exact (pool_unique groups groups_positive threads pool_order).
  - intros block;discriminate.
  - intros block;discriminate.
  - intros block _;discriminate.
  - intros block;reflexivity.
  - intros first second First Second Same;unfold staged_tile_domain in Same;injection Same as Same;
      rewrite Z2Nat.id in First,Second by lia;lia.
  - intros block Block Masked;exact (tiles_disjoint' block (groups_range block Block) Masked).
  - exact input_output_apart.
  - exact mask_output_apart.
  - intros thread Inside;exact (proj2 (thread_checked thread Inside)).
  - intros index thread Found;destruct (coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ thread initialized
      (nth_error_In _ _ Found)) as [_ [_ [_ [_ [Wait Generation]]]]];split;assumption.
Qed.

Lemma initial_valid_capable : collective_valid initial /\ barrier_capabilities_check (collective_capabilities initial)=true.
Proof. destruct initial_origin as [_ [_ [_ [Valid _]]]];split;[exact Valid|exact (proj2 (proj2 Valid))]. Qed.

Lemma initial_positive : collective_positive initial.
Proof.
  apply (owned_collective_initial_positive settings declarations caller realization capabilities (s_staged_body sshape)
    (scan_signature (shape_masked sshape) capacity) values initial).
  unfold initialize_owned_invocation;rewrite <-instances_is;exact initialized.
Qed.

Lemma initial_plan_valid : phase_plan_valid (collective_settings initial) threads memory plan_of.
Proof. destruct initial_origin as [_ [_ [Settings _]]];rewrite Settings;exact candidate_plan_valid. Qed.

Definition candidate_certificate : phase_source_certificate initial :=
  plan_phase_certificate initial plan_of initial_plan_valid (proj2 initial_valid_capable) initial_positive (proj1 initial_valid_capable).

Theorem candidate_finished : forall schedule final events,run_trace schedule initial=Returned (final,events) ->
  collective_finished final -> byte_memory_equiv (collective_memory final) (apply_writes memory (staged_sequence sshape settings threads memory tiles)).
Proof.
  intros schedule final events Run Finished.
  exact (finished_memory initial plan_of initial_plan_valid (proj2 initial_valid_capable) schedule final events Run Finished).
Qed.

(** ** The finished caller memory *)
Local Notation sequence:=(staged_sequence sshape settings threads memory tiles).
Local Notation input_raw:=(scan_input sshape (fun g=>word_raw cfg (word_bytes input_allocation g))
  (fun q=>word_raw cfg (word_bytes mask_allocation q))).

(** The word every output element ends with: its row's scan up to its own scan position. *)
Definition scan_word g :=
  flat_store_bytes cfg (scan_raw sshape input_raw ((g/C)*C) (stored_count sshape (Z.to_nat (s_flip sshape (g mod C))))).

Theorem candidate_output_word : forall g,0<=g<rows*C -> word_at (apply_writes memory sequence) (view_allocation output) g (scan_word g).
Proof.
  intros g Range.
  destruct (output_owner_exists sshape rows rows_nonnegative rows_bound members_range chunks_range pairs_range tiles tiles_range
    columns_tiles (Z.to_nat groups) grid_bound masked_chunks input output mask separate mask_separate rows_covered g Range)
    as [block [lane [member [chunk [t Owner]]]]].
  pose proof (final_output_word sshape settings width threads memory rows rows_nonnegative rows_bound members_range chunks_range
    pairs_range tiles tiles_range columns_tiles (Z.to_nat groups) grid_bound masked_forward masked_chunks (word_bytes input_allocation)
    (word_bytes mask_allocation) input GlobalDomain (allocation_base input_allocation) output GlobalDomain (allocation_base output_allocation)
    capacity rows_capacity mask GlobalDomain (allocation_base mask_allocation) mask_extent mask_extent_range staged_tile
    staged_tile_domain staged_tile_base staged_mtile staged_tile_domain staged_mtile_base mode code operation initial_ok thread_lane
    thread_block thread_pool_facts tile_not_output mtile_not_output
    (fun block Block Masked=>tiles_apart' block (groups_range block Block) Masked) input_not_tile' input_not_mtile' separate
    mask_not_tile' mask_not_mtile' mask_separate (fun block lane Block Lane=>pool_cover groups groups_positive threads pool_order block lane
      ltac:(rewrite Z2Nat.id in Block by lia;exact Block) Lane) (pool_unique groups groups_positive threads pool_order)
    g block lane member chunk t Owner) as Word.
  destruct Owner as [Block Lane Member Chunk Tile Active Position].
  assert (Col:0<=32*Z.of_nat chunk+lane+tile_offset sshape t<C).
  { unfold tile_offset;assert (Le:(Z.of_nat t+1)*W<=Z.of_nat tiles*W) by (apply Z.mul_le_mono_nonneg_r;[unfold s_width;lia|lia]).
    assert (32*Z.of_nat chunk+lane<W) by (unfold s_width;lia).
    assert (0<=Z.of_nat t*W) by (apply Z.mul_nonneg_nonneg;unfold s_width;lia).
    rewrite columns_tiles;lia. }
  pose proof (v_flip_range sshape _ Col) as Flip.
  set (place:=v_flip sshape (32*Z.of_nat chunk+lane+tile_offset sshape t)) in *.
  assert (Row:v_row sshape block member*C+place=g) by (rewrite <-Position;reflexivity).
  assert (Div:g/C=v_row sshape block member).
  { symmetry;apply (Z.div_unique g C (v_row sshape block member) place);[left;exact Flip|rewrite <-Row;ring]. }
  assert (Mod:g mod C=place).
  { symmetry;apply (Z.mod_unique g C (v_row sshape block member) place);[left;exact Flip|rewrite <-Row;ring]. }
  unfold scan_word;rewrite Div,Mod;unfold place,v_flip;rewrite s_flip_involutive.
  replace (Z.to_nat (32*Z.of_nat chunk+lane+tile_offset sshape t)) with (t*Z.to_nat W+(32*chunk+Z.to_nat lane))%nat
    by (unfold tile_offset,s_width;lia).
  exact Word.
Qed.

Theorem candidate_untouched : forall id offset,id<>view_allocation output ->
  (forall instance,In instance instances -> id<>scratch_identity (instance_reservation instance)) ->
  phase_cell (apply_writes memory sequence) id offset=phase_cell memory id offset.
Proof.
  intros id offset Output Scratch.
  apply (final_untouched sshape settings width threads memory rows rows_nonnegative rows_bound members_range chunks_range
    pairs_range tiles tiles_range columns_tiles (Z.to_nat groups) grid_bound masked_forward masked_chunks (word_bytes input_allocation)
    (word_bytes mask_allocation) input GlobalDomain (allocation_base input_allocation) output GlobalDomain (allocation_base output_allocation)
    capacity rows_capacity mask GlobalDomain (allocation_base mask_allocation) mask_extent mask_extent_range staged_tile
    staged_tile_domain staged_tile_base staged_mtile staged_tile_domain staged_mtile_base mode code operation initial_ok thread_lane
    thread_block thread_pool_facts tile_not_output mtile_not_output
    (fun block Block Masked=>tiles_apart' block (groups_range block Block) Masked) input_not_tile' input_not_mtile' separate
    mask_not_tile' mask_not_mtile' mask_separate (fun block lane Block Lane=>pool_cover groups groups_positive threads pool_order block lane
      ltac:(rewrite Z2Nat.id in Block by lia;exact Block) Lane) (pool_unique groups groups_positive threads pool_order)).
  - exact Output.
  - intros block _;destruct (staged_tile_scratch block) as [instance [Inside Id]];rewrite Id;exact (Scratch instance Inside).
  - intros block _;destruct (staged_mtile_scratch block) as [instance [Inside Id]];rewrite Id;exact (Scratch instance Inside).
Qed.

Theorem candidate_outside : forall offset,offset<0 \/ 4*(rows*C)<=offset ->
  phase_cell (apply_writes memory sequence) (view_allocation output) offset=phase_cell memory (view_allocation output) offset.
Proof.
  exact (final_output_outside sshape settings width threads memory rows rows_nonnegative rows_bound members_range chunks_range
    pairs_range tiles tiles_range columns_tiles (Z.to_nat groups) grid_bound masked_forward masked_chunks (word_bytes input_allocation)
    (word_bytes mask_allocation) input GlobalDomain (allocation_base input_allocation) output GlobalDomain (allocation_base output_allocation)
    capacity rows_capacity mask GlobalDomain (allocation_base mask_allocation) mask_extent mask_extent_range staged_tile
    staged_tile_domain staged_tile_base staged_mtile staged_tile_domain staged_mtile_base mode code operation initial_ok thread_lane
    thread_block thread_pool_facts tile_not_output mtile_not_output
    (fun block Block Masked=>tiles_apart' block (groups_range block Block) Masked) input_not_tile' input_not_mtile' separate
    mask_not_tile' mask_not_mtile' mask_separate (fun block lane Block Lane=>pool_cover groups groups_positive threads pool_order block lane
      ltac:(rewrite Z2Nat.id in Block by lia;exact Block) Lane) (pool_unique groups groups_positive threads pool_order)).
Qed.
End Candidate.
