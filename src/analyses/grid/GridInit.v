(** * Launch initialization of a persistent grid kernel and of its phase launches

    [phase_obligations] asks that the grid machine starts ([ob_grid_init]: [initialize_grid] of the persistent
    body succeeds on the launch memory) and that every phase launch starts from every memory ([ob_init]:
    [initialize_barriers] of [phase_body G] succeeds). Both initializations check three things about the body
    (barrier schema, unique static sites, and for the grid machine the grid-barrier schema) and otherwise only
    the launch: the capabilities, the launch shape, each participant's context, distinct owners and full
    blocks. Neither inspects the memory.

    [launch_ready] collects the launch-only conditions. For a body that passes [persistent_spec_check] and
    whose block-barrier sites, followed by the grid site, are distinct ([persistent_sites_distinct]),
    [persistent_grid_init] and [persistent_phase_init] give both fields from [launch_ready] alone. *)

From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier GridRelease.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases.
Import ListNotations.

(** ** Barrier sites and schema checks of regions *)
Fixpoint region_no_sites_grid (r : structured_region) :
  region_barrier_sites r = [] -> region_grid_sites r = []
with instruction_no_sites_grid (i : structured_instruction) :
  instruction_barrier_sites i = [] -> instruction_grid_sites i = [].
Proof.
  - destruct r as [kind ids|i next]; cbn; intros H; [reflexivity|].
    apply app_eq_nil in H as [Hi Hn]; rewrite (instruction_no_sites_grid i Hi), (region_no_sites_grid next Hn); reflexivity.
  - destruct i; cbn; intros H; try reflexivity; try discriminate.
    + apply app_eq_nil in H as [Hy Hn]; rewrite (region_no_sites_grid _ Hy), (region_no_sites_grid _ Hn); reflexivity.
    + exact (region_no_sites_grid _ H).
Qed.

Fixpoint region_no_sites_check (r : structured_region) :
  region_barrier_sites r = [] -> region_barriers_check r = true /\ region_grid_barriers_check r = true
with instruction_no_sites_check (i : structured_instruction) :
  instruction_barrier_sites i = [] -> instruction_barriers_check i = true /\ instruction_grid_barriers_check i = true.
Proof.
  - destruct r as [kind ids|i next]; cbn; intros H; [split; reflexivity|].
    apply app_eq_nil in H as [Hi Hn].
    destruct (instruction_no_sites_check i Hi) as [A B]; destruct (region_no_sites_check next Hn) as [C D].
    rewrite A, B, C, D; split; reflexivity.
  - destruct i; cbn; intros H; try (split; reflexivity); try discriminate.
    + apply app_eq_nil in H as [Hy Hn].
      destruct (region_no_sites_check _ Hy) as [A B]; destruct (region_no_sites_check _ Hn) as [C D].
      rewrite A, B, C, D; split; reflexivity.
    + exact (region_no_sites_check _ H).
Qed.

Lemma fold_barrier_sites : forall tail l,
  region_barrier_sites (fold_right RegionDo tail l) = flat_map instruction_barrier_sites l ++ region_barrier_sites tail.
Proof. intros tail l; induction l as [|i l IH]; cbn; [reflexivity|rewrite IH, app_assoc; reflexivity]. Qed.
Lemma fold_grid_sites : forall tail l,
  region_grid_sites (fold_right RegionDo tail l) = flat_map instruction_grid_sites l ++ region_grid_sites tail.
Proof. intros tail l; induction l as [|i l IH]; cbn; [reflexivity|rewrite IH, app_assoc; reflexivity]. Qed.
Lemma fold_barriers_check : forall tail l,
  region_barriers_check (fold_right RegionDo tail l) = forallb instruction_barriers_check l && region_barriers_check tail.
Proof. intros tail l; induction l as [|i l IH]; cbn; [reflexivity|rewrite IH, andb_assoc; reflexivity]. Qed.
Lemma fold_grid_barriers_check : forall tail l,
  region_grid_barriers_check (fold_right RegionDo tail l) =
    forallb instruction_grid_barriers_check l && region_grid_barriers_check tail.
Proof. intros tail l; induction l as [|i l IH]; cbn; [reflexivity|rewrite IH, andb_assoc; reflexivity]. Qed.

Lemma plain_no_sites : forall l, forallb plain_instructionb l = true -> flat_map instruction_barrier_sites l = [].
Proof.
  intros l All; induction l as [|i l IH]; [reflexivity|]; cbn in All |- *; apply andb_prop in All as [P R].
  rewrite (proj2 (plain_spec i P)), (IH R); reflexivity.
Qed.

Lemma segment_instruction_checks : forall site i, segment_instructionb site i = true ->
  instruction_barriers_check i = true /\ instruction_grid_barriers_check i = true /\ instruction_grid_sites i = [].
Proof.
  intros site i S; destruct i as [| | | | | | |operation operands| | | |];
    [| | | | | | |clear -S|..];
    try (pose proof (plain_spec _ S) as [_ Free];
         destruct (instruction_no_sites_check _ Free) as [A B];
         rewrite (instruction_no_sites_grid _ Free); rewrite A, B; auto; fail).
  destruct operation as [s operand_types result_types properties]; cbn in S |- *.
  apply andb_prop in S as [S _]; apply andb_prop in S as [D O]; rewrite D, O.
  unfold barrier_declaration_check, grid_barrier_declaration_check in *; cbn in D |- *.
  destruct operand_types, result_types, properties; try discriminate; auto.
Qed.

Lemma forallb_impl : forall (A : Type) (f g : A -> bool) l, (forall x, f x = true -> g x = true) ->
  forallb f l = true -> forallb g l = true.
Proof.
  intros A f g l Imp All; induction l as [|x l IH]; [reflexivity|]; cbn in All |- *.
  apply andb_prop in All as [F R]; rewrite (Imp x F), (IH R); reflexivity.
Qed.

Lemma segment_no_grid_sites : forall site l, forallb (segment_instructionb site) l = true ->
  flat_map instruction_grid_sites l = [].
Proof.
  intros site l Seg; induction l as [|i l IH]; [reflexivity|]; cbn in Seg |- *; apply andb_prop in Seg as [S R].
  rewrite (proj2 (proj2 (segment_instruction_checks _ i S))), (IH R); reflexivity.
Qed.

(** ** The persistent body and its phase launches *)
Section Persistent.
Variable spec : persistent_spec.
Hypothesis Check : persistent_spec_check spec = true.
Local Notation seg := (persistent_segment spec).
Local Notation gsite := (barrier_site (persistent_grid spec)).

Definition segment_sites := flat_map instruction_barrier_sites seg.
(** The static sites must be distinct: the block barriers of the segment, then the grid barrier. *)
Definition persistent_sites_distinct := sites_distinctb (segment_sites ++ [gsite]) = true.

Let parts := check_parts spec Check.
Lemma segment_checks : forallb instruction_barriers_check seg = true /\
  forallb instruction_grid_barriers_check seg = true /\ flat_map instruction_grid_sites seg = [].
Proof.
  destruct parts as [_ [Seg _]]; split; [|split].
  - exact (forallb_impl _ _ _ _ (fun i H => proj1 (segment_instruction_checks _ i H)) Seg).
  - exact (forallb_impl _ _ _ _ (fun i H => proj1 (proj2 (segment_instruction_checks _ i H))) Seg).
  - exact (segment_no_grid_sites _ _ Seg).
Qed.

Lemma prologue_list_no_sites : flat_map instruction_barrier_sites (prologue_list spec) = [].
Proof.
  unfold prologue_list; rewrite flat_map_app, (plain_no_sites _ (proj1 parts)); reflexivity.
Qed.
Lemma prologue_list_checks : forallb instruction_barriers_check (prologue_list spec) = true /\
  forallb instruction_grid_barriers_check (prologue_list spec) = true.
Proof.
  pose proof prologue_list_no_sites as Free; induction (prologue_list spec) as [|i l IH]; [split; reflexivity|].
  cbn in Free |- *; apply app_eq_nil in Free as [Fi Fl].
  destruct (instruction_no_sites_check i Fi) as [A B]; destruct (IH Fl) as [C D]; rewrite A, B, C, D; split; reflexivity.
Qed.

Theorem persistent_body_sites : region_barrier_sites (persistent_body spec) = segment_sites ++ [gsite].
Proof.
  unfold persistent_body, prologue_at; cbn [skipn]; rewrite fold_barrier_sites, prologue_list_no_sites; cbn [app].
  unfold persistent_tail1, persistent_tail2, persistent_tail3, persistent_loop, persistent_loop_body, segment_at.
  cbn [region_barrier_sites instruction_barrier_sites skipn]; rewrite fold_barrier_sites; cbn.
  rewrite !app_nil_r; reflexivity.
Qed.

Theorem persistent_body_grid_check : region_grid_barriers_check (persistent_body spec) = true.
Proof.
  destruct parts as [_ [_ [Grid _]]].
  unfold persistent_body, prologue_at; cbn [skipn]; rewrite fold_grid_barriers_check, (proj2 prologue_list_checks).
  unfold persistent_tail1, persistent_tail2, persistent_tail3, persistent_loop, persistent_loop_body, segment_at.
  cbn [region_grid_barriers_check instruction_grid_barriers_check skipn andb]; rewrite fold_grid_barriers_check.
  rewrite (proj1 (proj2 segment_checks)); cbn; rewrite Grid, orb_true_r; reflexivity.
Qed.

Variable phase_op : nat -> scalar_operation.

Theorem phase_body_sites : forall G, region_barrier_sites (phase_body spec phase_op G) = segment_sites.
Proof.
  intros G; unfold phase_body, phase_at; cbn [skipn]; rewrite fold_barrier_sites, prologue_list_no_sites; cbn [app].
  unfold phase_tail1, phase_tail2, phase_tail3, phase_instruction, step_at; cbn [region_barrier_sites
    instruction_barrier_sites skipn app]; rewrite fold_barrier_sites; cbn; rewrite app_nil_r; reflexivity.
Qed.

Theorem phase_body_check : forall G, region_barriers_check (phase_body spec phase_op G) = true.
Proof.
  intros G; unfold phase_body, phase_at; cbn [skipn]; rewrite fold_barriers_check, (proj1 prologue_list_checks).
  unfold phase_tail1, phase_tail2, phase_tail3, phase_instruction, step_at.
  cbn [region_barriers_check instruction_barriers_check skipn andb]; rewrite fold_barriers_check.
  rewrite (proj1 segment_checks); reflexivity.
Qed.

Hypothesis Distinct : persistent_sites_distinct.

Lemma sites_distinct_app : forall l r, sites_distinctb (l ++ r) = true -> sites_distinctb l = true.
Proof.
  intros l r H; apply sites_distinctb_spec in H; apply sites_distinctb_spec.
  exact (NoDup_app_remove_r _ _ H).
Qed.

Theorem persistent_body_unique : unique_barrier_sitesb (persistent_body spec) = true.
Proof. unfold unique_barrier_sitesb; rewrite persistent_body_sites; exact Distinct. Qed.
Theorem phase_body_unique : forall G, unique_barrier_sitesb (phase_body spec phase_op G) = true.
Proof. intros G; unfold unique_barrier_sitesb; rewrite phase_body_sites; exact (sites_distinct_app _ _ Distinct). Qed.
End Persistent.

(** ** Launch readiness: everything initialization checks that is not about the body *)
Definition participant_owners (participants : list kernel_participant) :=
  map (fun p => physical_access_context (participant_context p)) participants.

Record launch_ready (settings : interleaving_settings) (capabilities : barrier_capabilities)
    (participants : list kernel_participant) : Prop := {
  ready_capabilities : barrier_capabilities_check capabilities = true;
  ready_launch : check_launch (settings_limits settings) (settings_shape settings) = Returned tt;
  ready_contexts : Forall (fun p => check_bound_launch_context (settings_limits settings) (settings_shape settings)
    (participant_context p) = Returned tt) participants;
  ready_distinct : owners_distinctb (participant_owners participants) = true;
  ready_full : full_blocksb (settings_shape settings) (participant_owners participants) = true;
}.

Definition participant_seeds (body : structured_region) (participants : list kernel_participant) :=
  map (fun p => {| seed_context := participant_context p; seed_body := body; seed_environment := participant_environment p |})
    participants.

Lemma seeds_owners : forall body participants,
  pool_owners (map start_thread (participant_seeds body participants)) = participant_owners participants.
Proof.
  intros body participants; induction participants as [|p ps IH]; [reflexivity|]; cbn; f_equal; exact IH.
Qed.

Lemma seeds_pool : forall settings body participants,
  Forall (fun p => check_bound_launch_context (settings_limits settings) (settings_shape settings)
    (participant_context p) = Returned tt) participants ->
  check_pool settings (map start_thread (participant_seeds body participants)) = Returned tt.
Proof.
  intros settings body participants All; induction All as [|p ps P Ps IH]; [reflexivity|].
  cbn [participant_seeds map check_pool start_thread thread_context seed_context]; rewrite P; exact IH.
Qed.

Section Ready.
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (participants : list kernel_participant).
Hypothesis Ready : launch_ready settings capabilities participants.

Lemma ready_interleaving : forall body memory, exists s,
  initialize_interleaving settings (participant_seeds body participants) memory = Returned s /\
  machine_threads s = map start_thread (participant_seeds body participants).
Proof.
  intros body memory; unfold initialize_interleaving; rewrite (ready_launch _ _ _ Ready); cbn [bind_execution].
  rewrite (seeds_pool _ _ _ (ready_contexts _ _ _ Ready)); cbn [bind_execution].
  rewrite seeds_owners, (ready_distinct _ _ _ Ready); eexists; split; reflexivity.
Qed.

Theorem ready_initialize_barriers : forall body memory,
  region_barriers_check body = true -> unique_barrier_sitesb body = true ->
  exists c0, initialize_barriers settings capabilities body participants memory = Returned c0.
Proof.
  intros body memory Schema Unique; unfold initialize_barriers.
  rewrite (ready_capabilities _ _ _ Ready), Schema, Unique; cbn [andb].
  destruct (ready_interleaving body memory) as [s [Init Threads]]; fold (participant_seeds body participants).
  rewrite Init; cbn [bind_execution]; rewrite Threads, seeds_owners, (ready_full _ _ _ Ready); eexists; reflexivity.
Qed.

Theorem ready_initialize_grid : forall body memory,
  region_grid_barriers_check body = true -> unique_barrier_sitesb body = true ->
  exists st0, initialize_grid settings capabilities body participants memory = Returned st0.
Proof.
  intros body memory Schema Unique; unfold initialize_grid.
  rewrite (ready_capabilities _ _ _ Ready), Schema, Unique; cbn [andb].
  destruct (ready_interleaving body memory) as [s [Init Threads]]; fold (participant_seeds body participants).
  rewrite Init; cbn [bind_execution]; rewrite Threads, seeds_owners, (ready_full _ _ _ Ready); eexists; reflexivity.
Qed.

(** The two initialization fields of [phase_obligations]. *)
Theorem persistent_grid_init : forall spec memory, persistent_spec_check spec = true -> persistent_sites_distinct spec ->
  exists st0, initialize_grid settings capabilities (persistent_body spec) participants memory = Returned st0.
Proof.
  intros spec memory Check Distinct; apply ready_initialize_grid;
    [exact (persistent_body_grid_check spec Check)|exact (persistent_body_unique spec Check Distinct)].
Qed.

Theorem persistent_phase_init : forall spec phase_op G memory, persistent_spec_check spec = true ->
  persistent_sites_distinct spec ->
  exists c0, initialize_barriers settings capabilities (phase_body spec phase_op G) participants memory = Returned c0.
Proof.
  intros spec phase_op G memory Check Distinct; apply ready_initialize_barriers;
    [exact (phase_body_check spec Check phase_op G)|exact (phase_body_unique spec Check phase_op Distinct G)].
Qed.
End Ready.
