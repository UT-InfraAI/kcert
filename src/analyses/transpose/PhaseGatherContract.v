(** Instantiate the source theorem with the existing input contract. The
    argument positions and dense view extents come from the decoded signature.
    The same contract gives the allocation separations for a multi-output loop. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR FloatingBits FloatingValue.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory LaunchContext Memref CompactParticipants AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.base Require Import NativeArgumentSeparation ContractArguments.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints.
From Kcert.Analyses.integer Require Import SubgroupCallerViews.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource PhaseGatherKernel.
Import ListNotations.
Open Scope Z_scope.

Definition pg_signature g input (group:list (nat*pg_phase)) :=
  let n:=match group with (_,p)::_=>pg_count g p | []=>0 end in
  (input,pg_input_words g)::map (fun e=>(fst e,n)) group.

Definition pg_view_check parameters schema (entry:nat*Z) :=
  let '(id,size):=entry in
  match find_iteration_view parameters id with
  | Some (position,_,extent) => (extent=?size) && subgroup_caller_fp32_viewb parameters id &&
                                native_argument_noaliasb (map snd parameters) schema position
  | None => false end.

Lemma pg_view_extent : forall parameters schema id size cfg values entries env v,
  pg_view_check parameters schema (id,size)=true ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env -> env id=Some (FloatingMemrefBinding Binary32 v) ->
  view_extents v=[size].
Proof.
  intros * Checked Contract Params Bound. unfold pg_view_check in Checked.
  destruct (find_iteration_view parameters id) as [[[pos width] extent]|] eqn:E;[|discriminate].
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[Size Fp] _]. apply Z.eqb_eq in Size;subst extent.
  unfold subgroup_caller_fp32_viewb in Fp;rewrite E in Fp;apply andb_true_iff in Fp as [Width Kind].
  destruct (find_iteration_view_sound _ _ _ _ _ E) as [ty [At Shape]];rewrite At in Kind.
  destruct ty as [| | |format constraints];try discriminate;destruct format;try discriminate.
  destruct (iteration_view_shape_sound _ _ _ Shape) as [Bad|[fmt Same]];[discriminate|].
  injection Same as _ Eq;subst constraints.
  destruct (Params _ _ _ At) as [val [Value Env]];rewrite Bound in Env;injection Env as <-.
  assert (TypeAt:nth_error (map snd parameters) pos=Some (FloatingMemrefType Binary32 (rank_one_constraints width size))).
  { rewrite nth_error_map,At;reflexivity. }
  destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Contract TypeAt Value)
    as [view [allocation [Same [_ [_ [_ [_ [_ [_ [_ [_ [Extent _]]]]]]]]]]]].
  injection Same as ->;exact Extent.
Qed.

Definition pg_stage_check parameters schema g input group kernel :=
  let sig:=pg_signature g input group in
  pg_source_check g input group kernel &&
  mapping_ids_distinctb (map fst sig) &&
  forallb (pg_view_check parameters schema) sig.

Theorem phase_krsc_contract_words : forall cfg context parameters schema g input output first tail kernel
    values entries env fuel returned final,
  let group:=(output,first)::tail in let m:=listed_memory entries in
  pg_stage_check parameters schema g input group kernel=true ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env ->
  (forall id,pg_upper_parameter g=Some id -> env id=Some (ScalarBinding (Bits Index (pg_count g first)))) ->
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env m=Returned(returned,final) ->
  exists views,env input=Some (FloatingMemrefBinding Binary32 (views input)) /\ pg_outputs_bound views env group /\
    (forall id p,In (id,p) group -> view_extents (views id)=[pg_count g first]) /\
    returned=[] /\
    (forall id p,In (id,p) group -> forall i,0<=i<pg_count g first ->
      let j:=pg_source_index g p i in
      0<=j<pg_input_words g /\ pg_at_word cfg final (view_allocation (views id)) i
        (pg_transform g (tc_load_word cfg context m (views input) j))) /\
    (forall alloc,~In alloc (map (pg_output_allocation views) group) -> final alloc=m alloc).
Proof.
  intros cfg context parameters schema g input output first tail kernel values entries env fuel returned final group m
    Checked Contract Parameters ParamUpper C Run. unfold pg_stage_check in Checked.
  set (sig:=pg_signature g input group) in *.
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[Source Distinct] Layout].
  apply mapping_ids_distinctb_spec in Distinct as Unique.
  assert (View:forall id,In id (map fst sig) -> exists v pos ty,
    env id=Some (FloatingMemrefBinding Binary32 v) /\ view_element v=Store32 /\ view_offset v=0 /\ view_strides v=[1] /\
    nth_error parameters pos=Some (id,ty) /\ argument_view values pos=Some v /\ native_noalias_argument values pos).
  { intros id Member;apply in_map_iff in Member as [[other size] [<- Member]].
    apply forallb_forall with (x:=(other,size)) in Layout;[|exact Member].
    unfold pg_view_check in Layout;destruct (find_iteration_view parameters other) as [[[pos width] extent]|] eqn:E;[|discriminate].
    repeat rewrite andb_true_iff in Layout;destruct Layout as [[_ Fp] Mark].
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Parameters Fp) as [v [V [W [O S]]]].
    destruct (find_iteration_view_sound _ _ _ _ _ E) as [ty [At _]].
    destruct (Parameters _ _ _ At) as [val [Val Bound]]. cbn [fst].
    rewrite V in Bound;injection Bound as <-.
    exists v,pos,ty;repeat split;try assumption.
    - unfold argument_view;rewrite Val;reflexivity.
    - exact (proj1 (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Mark)).
    - exact (proj2 (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Mark)). }
  assert (InputMember:In input (map fst sig)) by (left;reflexivity).
  destruct (View _ InputMember) as [w [pos [ty [Input _]]]].
  set (views:=fun id=>match env id with Some (FloatingMemrefBinding Binary32 v)=>v | _=>w end).
  assert (Vinput:views input=w) by (unfold views;rewrite Input;reflexivity).
  assert (Ids:map fst sig=input::map fst group).
  { unfold sig,pg_signature;cbn [map fst];rewrite map_map;reflexivity. }
  assert (Outputs:pg_outputs_bound views env group).
  { intros id phase Member. assert (I:In id (map fst sig)) by
      (rewrite Ids;right;apply in_map_iff;exists (id,phase);auto).
    destruct (View _ I) as [v [? [? [V [W [O [S _]]]]]]]. unfold views;rewrite V;auto. }
  assert (DistinctViews:NoDup (map (fun id=>view_allocation (views id)) (map fst sig))).
  { apply nodup_map_on;[exact Unique|]. intros a b A B Same.
    destruct (View _ A) as [va [pa [ta [Va [_ [_ [_ [At [Av Na]]]]]]]]].
    destruct (View _ B) as [vb [pb [tb [Vb [_ [_ [_ [Bt [Bv Nb]]]]]]]]].
    destruct (Nat.eq_dec pa pb) as [->|Different];[congruence|].
    unfold views in Same;rewrite Va,Vb in Same;exfalso;exact (proj2 Na _ _ _ Different Av Bv Same). }
  rewrite Ids in DistinctViews;cbn [map] in DistinctViews;rewrite map_map in DistinctViews.
  destruct (phase_krsc_source_words cfg context g views input output first tail kernel env m fuel returned final
    Source ParamUpper C ltac:(rewrite Vinput;exact Input) Outputs DistinctViews Run) as [Ret [Words Frame]].
  assert (Extents:forall id p,In (id,p) group -> view_extents (views id)=[pg_count g first]).
  { intros id p Member. eapply pg_view_extent;[|exact Contract|exact Parameters|exact (proj1 (Outputs _ _ Member))].
    apply forallb_forall with (x:=(id,pg_count g first)) in Layout;[exact Layout|].
    right;apply in_map_iff;exists (id,p);split;[reflexivity|exact Member]. }
  exists views;split;[rewrite Vinput;exact Input|split;[exact Outputs|]].
  split;[exact Extents|split;[exact Ret|split;[|exact Frame]]].
  intros id p Member i Range;split;[eapply pg_checked_index_range;eassumption|apply Words;assumption].
Qed.
