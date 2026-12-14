(** * Computable certificate of the static tile and lane facts.
    [certify_tile_static] infers each lane renaming by walking the lane code
    beside the original block body, then checks every static fact used by the
    row simulation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith MSets.MSetAVL Structures.OrdersEx.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingMode FloatingOps RuntimeBinding StructuredIR StaticStructured.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax CandidateSyntax ScopedPrefix Chains LaneIndex LaneRun.
Import ListNotations.
Open Scope nat_scope.

(** ** Identity sets *)
Module IdSet:=MSetAVL.Make Nat_as_OT.
Fixpoint id_set (ids:list nat) : IdSet.t :=
  match ids with []=>IdSet.empty | id::rest=>IdSet.add id (id_set rest) end.
Lemma id_set_mem : forall ids id,IdSet.mem id (id_set ids)=true <-> In id ids.
Proof.
  induction ids as [|head ids IH];intros id;cbn [id_set].
  - rewrite IdSet.mem_spec;split;[intros Inside;apply IdSet.empty_spec in Inside;contradiction|intros []].
  - rewrite IdSet.mem_spec,IdSet.add_spec,<-IdSet.mem_spec,IH;cbn [In].
    split;intros [Same|Inside];[left;symmetry;exact Same|right;exact Inside|left;symmetry;exact Same|right;exact Inside].
Qed.
Lemma set_mem_false : forall set ids id,(forall other,IdSet.mem other set=true <-> In other ids) ->
  IdSet.mem id set=false -> ~In id ids.
Proof. intros set ids id Spec Absent Inside;apply Spec in Inside;congruence. Qed.
Definition memberb (id:nat) (ids:list nat) := existsb (Nat.eqb id) ids.
Lemma memberb_spec : forall id ids,memberb id ids=true <-> In id ids.
Proof.
  intros id ids;unfold memberb;rewrite existsb_exists;split.
  - intros [other [Inside Same]];apply Nat.eqb_eq in Same;subst;exact Inside.
  - intros Inside;exists id;split;[exact Inside|apply Nat.eqb_refl].
Qed.
Lemma memberb_false : forall id ids,memberb id ids=false -> ~In id ids.
Proof. intros id ids Absent Inside;apply memberb_spec in Inside;congruence. Qed.
Fixpoint nodup_fromb (seen:IdSet.t) (ids:list nat) : bool :=
  match ids with []=>true | id::rest=>negb (IdSet.mem id seen) && nodup_fromb (IdSet.add id seen) rest end.
Lemma nodup_fromb_sound : forall ids seen,nodup_fromb seen ids=true ->
  NoDup ids /\ forall id,In id ids -> IdSet.mem id seen=false.
Proof.
  induction ids as [|head rest IH];intros seen Checked;cbn [nodup_fromb] in Checked.
  - split;[constructor|intros ? []].
  - apply andb_true_iff in Checked as [Fresh Rest];apply negb_true_iff in Fresh.
    destruct (IH _ Rest) as [Distinct Outside].
    assert (Added:forall id,IdSet.mem id seen=true -> IdSet.mem id (IdSet.add head seen)=true).
    { intros id Member;apply IdSet.mem_spec;apply IdSet.add_spec;right;apply IdSet.mem_spec;exact Member. }
    split.
    + constructor;[|exact Distinct].
      intros Inside;pose proof (Outside head Inside) as Absent.
      assert (Here:IdSet.mem head (IdSet.add head seen)=true) by (apply IdSet.mem_spec,IdSet.add_spec;left;reflexivity).
      congruence.
    + intros id [<-|Inside];[exact Fresh|].
      destruct (IdSet.mem id seen) eqn:Member;[|reflexivity].
      pose proof (Outside id Inside);pose proof (Added id Member);congruence.
Qed.
Lemma nodup_map_injective : forall (f:nat->nat) items first second,
  NoDup (map f items) -> In first items -> In second items -> f first=f second -> first=second.
Proof.
  intros f items;induction items as [|head items IH];intros first second Distinct First Second Same;[contradiction|].
  cbn [map] in Distinct;inversion Distinct as [|x y Fresh Rest];subst.
  destruct First as [<-|First],Second as [<-|Second];[reflexivity| | |exact (IH _ _ Rest First Second Same)].
  - exfalso;apply Fresh;rewrite Same;apply in_map;exact Second.
  - exfalso;apply Fresh;rewrite <-Same;apply in_map;exact First.
Qed.
Definition injectiveb (support:list nat) (rename:nat->nat) := nodup_fromb IdSet.empty (map rename support).
Lemma injectiveb_sound : forall support rename,injectiveb support rename=true ->
  scoped_renaming_injective (fun id=>In id support) rename.
Proof.
  intros support rename Checked first second First Second Same.
  destruct (nodup_fromb_sound _ _ Checked) as [Distinct _].
  exact (nodup_map_injective _ _ _ _ Distinct First Second Same).
Qed.
Definition option_checkb {P:Prop} (found:option P) := match found with Some _=>true | None=>false end.
Lemma option_proof : forall {P:Prop} (found:option P),option_checkb found=true -> P.
Proof. intros P [proof|] Checked;[exact proof|discriminate]. Qed.

(** ** Identities of structured code *)
(** Every identity occurring in a region. *)
Fixpoint region_ids (region:structured_region) : list nat :=
  match region with
  | RegionEnd _ ids=>ids
  | RegionDo instruction following=>
    match instruction with
    | ForInstruction lower upper step induction arguments initial results _ body=>
      lower::upper::step::induction::arguments++initial++results++region_ids body
    | IfInstruction condition results _ yes no=>condition::results++region_ids yes++region_ids no
    | _=>match elementwise_instruction_ids instruction with Some ids=>ids | None=>[] end end++region_ids following end.
(** Every identity defined in a region: results, inductions and carries. *)
Fixpoint region_defined (region:structured_region) : list nat :=
  match region with
  | RegionEnd _ _=>[]
  | RegionDo instruction following=>
    match instruction with
    | ForInstruction _ _ _ induction arguments _ results _ body=>induction::arguments++results++region_defined body
    | IfInstruction _ results _ yes no=>results++region_defined yes++region_defined no
    | _=>instruction_result_ids instruction end++region_defined following end.
(** Identities at the same positions of two regions of the same form. *)
Fixpoint region_pairs (lane original:structured_region) {struct lane} : list (nat*nat) :=
  match lane,original with
  | RegionEnd _ ids,RegionEnd _ ids'=>combine ids ids'
  | RegionDo instruction following,RegionDo instruction' following'=>
    match instruction,instruction' with
    | ForInstruction l u s i a n r _ body,ForInstruction l' u' s' i' a' n' r' _ body'=>
      combine (l::u::s::i::a++n++r) (l'::u'::s'::i'::a'++n'++r')++region_pairs body body'
    | IfInstruction c r _ yes no,IfInstruction c' r' _ yes' no'=>
      combine (c::r) (c'::r')++region_pairs yes yes'++region_pairs no no'
    | _,_=>match elementwise_instruction_ids instruction,elementwise_instruction_ids instruction' with
      | Some ids,Some ids'=>combine ids ids' | _,_=>[] end end++region_pairs following following'
  | _,_=>[] end.
(** The first listed image, the identity elsewhere. *)
Definition pairs_rename (pairs:list (nat*nat)) (id:nat) : nat :=
  match find (fun entry=>Nat.eqb (fst entry) id) pairs with Some entry=>snd entry | None=>id end.

(** ** One lane *)
Definition original_term_region (shape:fma_source_shape) :=
  render_fma_term_region shape.
Definition lane_sub_pairs (shape:fma_source_shape) (lane:fma_lane_shape) :=
  [(loop_lower (lane_sub lane),loop_lower (shape_sub shape));(loop_upper (lane_sub lane),loop_upper (shape_sub shape));
   (loop_step (lane_sub lane),loop_step (shape_sub shape));(loop_induction (lane_sub lane),loop_induction (shape_sub shape));
   (lane_sub_carry lane,shape_sub_carry shape);(lane_carry lane,shape_fold_carry shape);(lane_sum lane,shape_sub_result shape)].
Definition lane_pairs shape lane :=
  lane_sub_pairs shape lane++region_pairs (fma_region_of (lane_prefix lane) YieldExit []) (fma_region_of (shape_block_prefix shape) YieldExit [])++
  region_pairs (lane_term lane) (original_term_region shape).
Definition lane_support shape lane :=
  IdSet.elements (id_set (map fst (lane_sub_pairs shape lane)++region_ids (fma_region_of (lane_prefix lane) YieldExit [])++
    region_ids (lane_term lane))).
(** Lane identities that rename into the original block body. *)
Definition lane_inner_of (original_set:IdSet.t) (support:list nat) (pairs:list (nat*nat)) :=
  filter (fun id=>IdSet.mem (pairs_rename pairs id) original_set) support.

Definition lane_index_checkb (lane:fma_lane_shape) :=
  index_binaryb Mul (lane_mul lane) && scalar_type_eqb (scalar_result (lane_mul lane)) Index &&
  index_binaryb Add (lane_add lane) && scalar_type_eqb (scalar_result (lane_add lane)) Index &&
  index_binaryb DivU (lane_div lane) && scalar_type_eqb (scalar_result (lane_div lane)) Index &&
  index_binaryb RemU (lane_rem lane) && scalar_type_eqb (scalar_result (lane_rem lane)) Index &&
  index_lessb (lane_less lane) && scalar_type_eqb (scalar_result (lane_less lane)) (Integer W1) &&
  forallb (fun instruction=>match instruction with ScalarInstruction _ _ _=>true | _=>false end) (lane_captures lane).
Lemma lane_index_checkb_sound : forall lane,lane_index_checkb lane=true -> lane_index_facts lane.
Proof.
  intros lane Checked;unfold lane_index_checkb in Checked.
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[Mul MulT] Add] AddT] Div] DivT] Rem] RemT] Less] LessT] Captures].
  apply scalar_type_eqb_spec in MulT,AddT,DivT,RemT,LessT.
  constructor;auto.
Qed.

Definition lane_renaming_checkb shape lane (support:list nat) (pairs:list (nat*nat)) :=
  let rename:=pairs_rename pairs in
  injectiveb support rename &&
  option_checkb (certify_scoped_structured_region support rename
    (fma_region_of (lane_prefix lane) YieldExit []) (fma_region_of (shape_block_prefix shape) YieldExit [])) &&
  forallb readonly_instructionb (lane_prefix lane) &&
  option_checkb (certify_scoped_structured_region support rename (lane_term lane) (original_term_region shape)) &&
  forallb (fun entry=>Nat.eqb (rename (fst entry)) (snd entry) && memberb (fst entry) support) (lane_sub_pairs shape lane).
Lemma lane_renaming_checkb_sound : forall shape lane support pairs,lane_renaming_checkb shape lane support pairs=true ->
  lane_renaming_facts shape lane (fun id=>In id support) (pairs_rename pairs).
Proof.
  intros shape lane support pairs Checked;unfold lane_renaming_checkb in Checked.
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[Injective Prefix] Readonly] Term] Sub].
  rewrite forallb_forall in Sub.
  assert (Pair:forall x y,In (x,y) (lane_sub_pairs shape lane) -> pairs_rename pairs x=y /\ In x support).
  { intros x y Inside;specialize (Sub _ Inside);cbn [fst snd] in Sub;apply andb_true_iff in Sub as [Name Scope].
    split;[apply Nat.eqb_eq;exact Name|apply memberb_spec;exact Scope]. }
  unfold lane_sub_pairs in Pair.
  destruct (Pair _ _ ltac:(left;reflexivity)) as [N1 S1].
  destruct (Pair _ _ ltac:(right;left;reflexivity)) as [N2 S2].
  destruct (Pair _ _ ltac:(do 2 right;left;reflexivity)) as [N3 S3].
  destruct (Pair _ _ ltac:(do 3 right;left;reflexivity)) as [N4 S4].
  destruct (Pair _ _ ltac:(do 4 right;left;reflexivity)) as [N5 S5].
  destruct (Pair _ _ ltac:(do 5 right;left;reflexivity)) as [N6 S6].
  destruct (Pair _ _ ltac:(do 6 right;left;reflexivity)) as [N7 S7].
  constructor.
  - exact (injectiveb_sound _ _ Injective).
  - exact (option_proof _ Prefix).
  - exact Readonly.
  - exact (option_proof _ Term).
  - repeat split;assumption.
  - repeat split;assumption.
Qed.

Definition lane_classb shape candidate lane (rename:nat->nat) (inner:list nat) (original_set bound_set:IdSet.t) id :=
  (Nat.eqb id (lane_block lane) && Nat.eqb (rename id) (loop_induction (shape_fold shape))) ||
  (Nat.eqb id (lane_carry lane) && Nat.eqb (rename id) (shape_fold_carry shape)) ||
  (Nat.eqb (rename id) id && negb (IdSet.mem id bound_set) && negb (memberb id (lane_index_results shape candidate lane)) &&
    negb (Nat.eqb id (loop_induction (shape_fold shape))) && negb (Nat.eqb id (shape_fold_carry shape))) ||
  (memberb id inner && negb (IdSet.mem id bound_set) && negb (memberb id (lane_index_results shape candidate lane)) &&
    IdSet.mem (rename id) original_set).
Lemma lane_classb_sound : forall shape candidate lane rename inner original_inner bound original_set bound_set id,
  (forall other,IdSet.mem other original_set=true <-> In other original_inner) ->
  (forall other,IdSet.mem other bound_set=true <-> In other bound) ->
  lane_classb shape candidate lane rename inner original_set bound_set id=true ->
  lane_support_class shape candidate lane rename inner original_inner bound id.
Proof.
  intros shape candidate lane rename inner original_inner bound original_set bound_set id OriginalSet BoundSet Checked.
  unfold lane_classb in Checked;unfold lane_support_class.
  apply orb_true_iff in Checked as [Checked|Checked];[apply orb_true_iff in Checked as [Checked|Checked]|];
    [apply orb_true_iff in Checked as [Checked|Checked]| |].
  - apply andb_true_iff in Checked as [Id Name];apply Nat.eqb_eq in Id,Name;left;split;assumption.
  - apply andb_true_iff in Checked as [Id Name];apply Nat.eqb_eq in Id,Name;right;left;split;assumption.
  - repeat rewrite andb_true_iff in Checked;destruct Checked as [[[[Name Bound] Index] NotInduction] NotCarry].
    apply negb_true_iff in Bound,Index,NotInduction,NotCarry;apply Nat.eqb_eq in Name.
    do 2 right;left;repeat split.
    + exact Name.
    + exact (set_mem_false _ _ _ BoundSet Bound).
    + exact (memberb_false _ _ Index).
    + intros Same;apply Nat.eqb_eq in Same;congruence.
    + intros Same;apply Nat.eqb_eq in Same;congruence.
  - repeat rewrite andb_true_iff in Checked;destruct Checked as [[[Inner Bound] Index] Mapped].
    apply negb_true_iff in Bound,Index.
    do 3 right;repeat split.
    + apply memberb_spec;exact Inner.
    + exact (set_mem_false _ _ _ BoundSet Bound).
    + exact (memberb_false _ _ Index).
    + apply OriginalSet;exact Mapped.
Qed.

Definition lane_distinct_checkb lane :=
  negb (Nat.eqb (loop_induction (lane_sub lane)) (lane_active lane)) && negb (Nat.eqb (lane_sub_carry lane) (lane_active lane)) &&
  negb (Nat.eqb (lane_guard lane) (lane_sub_carry lane)).
Definition lane_checkb shape candidate (original_set bound_set:IdSet.t) lane :=
  let pairs:=lane_pairs shape lane in
  let support:=lane_support shape lane in
  let inner:=lane_inner_of original_set support pairs in
  lane_index_checkb lane && lane_renaming_checkb shape lane support pairs &&
  forallb (lane_classb shape candidate lane (pairs_rename pairs) inner original_set bound_set) support &&
  lane_distinct_checkb lane && negb (memberb (lane_carry lane) (lane_index_results shape candidate lane)).
(** The static facts of a checked lane; its inner identities are [lane_inner_of]. *)
Definition lane_static_of shape candidate original_inner bound original_set bound_set
  (OriginalSet:forall id,IdSet.mem id original_set=true <-> In id original_inner)
  (BoundSet:forall id,IdSet.mem id bound_set=true <-> In id bound)
  lane (Checked:lane_checkb shape candidate original_set bound_set lane=true) : lane_static shape candidate original_inner bound lane.
Proof.
  refine {|static_support:=lane_support shape lane;static_rename:=pairs_rename (lane_pairs shape lane);
    static_inner:=lane_inner_of original_set (lane_support shape lane) (lane_pairs shape lane)|};
  unfold lane_checkb in Checked;repeat rewrite andb_true_iff in Checked;
  destruct Checked as [[[[Index Renaming] Class] Distinct] Carry].
  - exact (lane_index_checkb_sound _ Index).
  - exact (lane_renaming_checkb_sound _ _ _ _ Renaming).
  - intros id Inside;rewrite forallb_forall in Class;eapply lane_classb_sound;[exact OriginalSet|exact BoundSet|exact (Class id Inside)].
  - unfold lane_distinct_checkb in Distinct;repeat rewrite andb_true_iff in Distinct;destruct Distinct as [[Induction SubCarry] Guard].
    apply negb_true_iff in Induction,SubCarry,Guard;apply Nat.eqb_neq in Induction,SubCarry,Guard;auto.
  - apply negb_true_iff in Carry;exact (memberb_false _ _ Carry).
Defined.

(** [lane_checkb] reads the bound set only through membership. *)
Lemma forallb_pointwise : forall {A} (f g:A->bool) items,(forall item,f item=g item) -> forallb f items=forallb g items.
Proof. intros A f g items Same;induction items as [|item items IH];cbn;[reflexivity|rewrite Same,IH;reflexivity]. Qed.
Lemma lane_checkb_mem : forall shape candidate original_set first second lane,
  (forall id,IdSet.mem id first=true <-> IdSet.mem id second=true) ->
  lane_checkb shape candidate original_set first lane=lane_checkb shape candidate original_set second lane.
Proof.
  intros shape candidate original_set first second lane Same.
  assert (Mem:forall id,IdSet.mem id first=IdSet.mem id second).
  { intros id;specialize (Same id);destruct (IdSet.mem id first),(IdSet.mem id second);intuition congruence. }
  unfold lane_checkb;f_equal;f_equal;f_equal;apply forallb_pointwise;intros id;unfold lane_classb;rewrite Mem;reflexivity.
Qed.
Fixpoint add_ids (ids:list nat) (set:IdSet.t) : IdSet.t :=
  match ids with []=>set | id::rest=>add_ids rest (IdSet.add id set) end.
Lemma add_ids_mem : forall ids set id,IdSet.mem id (add_ids ids set)=true <-> In id ids \/ IdSet.mem id set=true.
Proof.
  induction ids as [|head ids IH];intros set id;cbn [add_ids In].
  - split;[intros Member;right;exact Member|intros [[]|Member];exact Member].
  - rewrite IH,!IdSet.mem_spec,IdSet.add_spec;split;intros Inside;decompose [or] Inside;subst;auto.
Qed.
(** Each lane is checked against the identities bound before it. *)
Fixpoint lanes_checkb shape candidate (original_set seen:IdSet.t) (lanes:list fma_lane_shape) : bool :=
  match lanes with
  | []=>true
  | lane::rest=>lane_checkb shape candidate original_set seen lane &&
    lanes_checkb shape candidate original_set (add_ids (runtime_prefix_result_ids (render_lane shape candidate lane)) seen) rest end.
Lemma lanes_checkb_sound : forall shape candidate original_set lanes seen before,
  (forall id,IdSet.mem id seen=true <-> In id before) ->
  lanes_checkb shape candidate original_set seen lanes=true ->
  forall prior lane rest,lanes=prior++lane::rest -> forall set,
  (forall id,IdSet.mem id set=true <-> In id (before++runtime_prefix_result_ids (flat_map (render_lane shape candidate) prior))) ->
  lane_checkb shape candidate original_set set lane=true.
Proof.
  intros shape candidate original_set lanes;induction lanes as [|head lanes IH];intros seen before Seen Checked prior lane rest Split set SetSpec.
  - destruct prior;discriminate.
  - cbn [lanes_checkb] in Checked;apply andb_true_iff in Checked as [Head Tail].
    destruct prior as [|first prior];cbn [app] in Split;injection Split as <- Split.
    + rewrite <-Head;apply lane_checkb_mem;intros id;rewrite SetSpec,Seen;cbn [flat_map];unfold runtime_prefix_result_ids;cbn [flat_map].
      rewrite app_nil_r;reflexivity.
    + apply (IH (add_ids (runtime_prefix_result_ids (render_lane shape candidate head)) seen) (before++runtime_prefix_result_ids (render_lane shape candidate head)) ltac:(intros id;rewrite add_ids_mem,Seen,in_app_iff;tauto)
        Tail prior lane rest Split set).
      intros id;rewrite SetSpec;cbn [flat_map];rewrite results_app,!in_app_iff;tauto.
Qed.

(** ** Original block and sub-block facts *)
Definition block_support_of shape := IdSet.elements (id_set (region_ids (fma_region_of (shape_block_prefix shape) YieldExit []))).
Definition term_support_of shape :=
  IdSet.elements (id_set (flat_map (fun '(_,l,r)=>[l;r]) (shape_term_fmas shape)++
    region_ids (fma_region_of (shape_term_prefix shape) YieldExit []))).
Definition certify_block_facts shape : option (fma_block_facts shape (block_support_of shape)).
Proof.
  destruct (certify_scoped_structured_region (block_support_of shape) (fun id=>id)
    (fma_region_of (shape_block_prefix shape) YieldExit []) (fma_region_of (shape_block_prefix shape) YieldExit [])) as [Scoped|];
    [|exact None].
  destruct (forallb readonly_instructionb (shape_block_prefix shape)) eqn:Readonly;[|exact None].
  destruct (forallb (fun id=>memberb id (block_support_of shape)) (runtime_prefix_result_ids (shape_block_prefix shape))) eqn:Results;
    [|exact None].
  destruct (forallb (fun id=>negb (Nat.eqb id (shape_fold_carry shape))) (block_support_of shape)) eqn:Avoids;[|exact None].
  destruct (Nat.eq_dec (loop_induction (shape_fold shape)) (shape_fold_carry shape)) as [_|IndexCarry];[exact None|].
  refine (Some {|block_scoped:=Scoped;block_readonly:=Readonly;block_index_carry:=IndexCarry|}).
  - intros id Inside;rewrite forallb_forall in Results;apply memberb_spec,Results,Inside.
  - intros id Inside;rewrite forallb_forall in Avoids;specialize (Avoids id Inside).
    apply negb_true_iff,Nat.eqb_neq in Avoids;exact Avoids.
Defined.
Definition certify_term_facts shape : option (fma_term_facts shape (term_support_of shape)).
Proof.
  destruct (certify_scoped_structured_region (term_support_of shape) (fun id=>id)
    (fma_region_of (shape_term_prefix shape) YieldExit []) (fma_region_of (shape_term_prefix shape) YieldExit [])) as [Scoped|];
    [|exact None].
  destruct (forallb readonly_instructionb (shape_term_prefix shape)) eqn:Readonly;[|exact None].
  destruct (forallb (fun '(next,l,r)=>memberb l (term_support_of shape) && memberb r (term_support_of shape) &&
    negb (memberb next (term_support_of shape))) (shape_term_fmas shape)) eqn:Fmas;[|exact None].
  destruct (forallb (fun id=>negb (Nat.eqb id (shape_sub_carry shape)) && negb (Nat.eqb id (shape_fold_carry shape)))
    (term_support_of shape)) eqn:Avoids;[|exact None].
  destruct (Nat.eq_dec (loop_induction (shape_sub shape)) (shape_fold_carry shape)) as [_|IndexCarry];[exact None|].
  destruct (Nat.eq_dec (shape_sub_carry shape) (shape_fold_carry shape)) as [_|Carries];[exact None|].
  destruct (Nat.eq_dec (loop_lower (shape_sub shape)) (shape_fold_carry shape)) as [_|Lower];[exact None|].
  destruct (Nat.eq_dec (loop_upper (shape_sub shape)) (shape_fold_carry shape)) as [_|Upper];[exact None|].
  destruct (Nat.eq_dec (loop_step (shape_sub shape)) (shape_fold_carry shape)) as [_|Step];[exact None|].
  refine (Some {|term_scoped:=Scoped;term_readonly:=Readonly;term_index_distinct:=IndexCarry;term_carries_distinct:=Carries;
    term_bounds_distinct:=conj Lower (conj Upper Step)|}).
  - apply Forall_forall;intros [[next left] right] Inside;rewrite forallb_forall in Fmas;specialize (Fmas _ Inside).
    apply andb_true_iff in Fmas as [LR N];apply andb_true_iff in LR as [L R].
    split;[apply memberb_spec;exact L|split;[apply memberb_spec;exact R|]].
    intro InNext;apply memberb_spec in InNext;rewrite InNext in N;discriminate.
  - intros id Inside;rewrite forallb_forall in Avoids;specialize (Avoids id Inside).
    apply andb_true_iff in Avoids as [Sub Fold];apply negb_true_iff,Nat.eqb_neq in Sub,Fold;split;assumption.
Defined.

(** ** The tile *)
Record fma_tile_static (shape:fma_source_shape) (candidate:fma_candidate_shape) := {
  tile_block_support:list nat; tile_term_support:list nat;
  tile_block:fma_block_facts shape tile_block_support;
  tile_term:fma_term_facts shape tile_term_support;
  tile_original_inner:list nat; tile_bound:list nat; tile_all:list nat;
  tile_lane_static:forall prior j lane rest,candidate_lane_list candidate=prior++(j,lane)::rest ->
    lane_static shape candidate tile_original_inner (tile_bound_at shape candidate prior) lane;
  (* every static_inner id of every lane and every tile_original_inner id *)
  tile_inner_ids:list nat;
  tile_inner_listed:(forall prior j lane rest (Split:candidate_lane_list candidate=prior++(j,lane)::rest) id,
     In id (static_inner _ _ _ _ _ (tile_lane_static prior j lane rest Split)) -> In id tile_inner_ids) /\
     (forall id,In id tile_original_inner -> In id tile_inner_ids);
  tile_original_inner_distinct:forall id,In id tile_original_inner ->
    id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape;
  tile_TileBound:In (candidate_tile candidate) tile_bound;
  tile_CarryBound:forall lane,In lane (candidate_lanes candidate) -> In (lane_carry lane) tile_bound;
  tile_AllBound:forall id,In id tile_all -> In id tile_bound;
  tile_Results:forall id,In id (runtime_prefix_result_ids (flat_map (render_lane shape candidate) (candidate_lanes candidate))) ->
    In id tile_all;
  tile_TileFree:~In (candidate_tile candidate) tile_all;
  tile_CarryFree:forall lane,In lane (candidate_lanes candidate) -> ~In (lane_carry lane) tile_all;
  tile_Distinct:NoDup (candidate_tile candidate::map lane_carry (candidate_lanes candidate));
  tile_IndexCarry:loop_induction (shape_fold shape)<>shape_fold_carry shape;
  tile_OffsetsOut:forall j lane,In (j,lane) (candidate_lane_list candidate) -> ~In (lane_offset lane) tile_bound;
  tile_WidthOut:~In (candidate_width candidate) tile_bound;
  tile_ThirtyTwoOut:~In (candidate_thirty_two candidate) tile_bound;
  tile_UpperOut:~In (loop_upper (shape_fold shape)) tile_bound
}.
Lemma candidate_lane_member : forall candidate j lane,
  In (j,lane) (candidate_lane_list candidate) -> In lane (candidate_lanes candidate).
Proof. intros candidate j lane Inside;unfold candidate_lane_list in Inside;exact (in_combine_r _ _ _ _ Inside). Qed.
Lemma candidate_lane_split : forall candidate prior j lane rest,
  candidate_lane_list candidate=prior++(j,lane)::rest ->
  In lane (candidate_lanes candidate) /\ candidate_lanes candidate=map snd prior++lane::map snd rest.
Proof.
  intros candidate prior j lane rest Split;split.
  - apply (candidate_lane_member _ j);rewrite Split;apply in_or_app;right;left;reflexivity.
  - rewrite <-candidate_lane_list_lanes,Split,map_app;reflexivity.
Qed.
Definition tile_original_inner_of shape := region_defined (render_fma_block shape).
Definition tile_all_of shape candidate := runtime_prefix_result_ids (flat_map (render_lane shape candidate) (candidate_lanes candidate)).
Definition tile_bound_of shape candidate := candidate_tile candidate::map lane_carry (candidate_lanes candidate)++tile_all_of shape candidate.
Definition tile_inner_ids_of shape (original_set:IdSet.t) (lanes:list fma_lane_shape) (original_inner:list nat) :=
  flat_map (fun lane=>lane_inner_of original_set (lane_support shape lane) (lane_pairs shape lane)) lanes++original_inner.

Definition certify_tile_static (shape:fma_source_shape) (candidate:fma_candidate_shape) : option (fma_tile_static shape candidate).
Proof.
  destruct (certify_block_facts shape) as [block|];[|exact None].
  destruct (certify_term_facts shape) as [term|];[|exact None].
  pose (original_inner:=tile_original_inner_of shape).
  pose (all:=tile_all_of shape candidate).
  pose (bound:=tile_bound_of shape candidate).
  pose (original_set:=id_set original_inner).
  pose (bound_set:=id_set bound).
  pose (all_set:=id_set all).
  assert (OriginalSet:forall id,IdSet.mem id original_set=true <-> In id original_inner) by apply id_set_mem.
  assert (BoundSet:forall id,IdSet.mem id bound_set=true <-> In id bound) by apply id_set_mem.
  assert (AllSet:forall id,IdSet.mem id all_set=true <-> In id all) by apply id_set_mem.
  destruct (lanes_checkb shape candidate original_set (id_set (candidate_tile candidate::map lane_carry (candidate_lanes candidate)))
    (candidate_lanes candidate)) eqn:Lanes;[|exact None].
  assert (LaneChecked:forall prior j lane rest,candidate_lane_list candidate=prior++(j,lane)::rest ->
    lane_checkb shape candidate original_set (id_set (tile_bound_at shape candidate prior)) lane=true).
  { intros prior j lane rest Split;apply (lanes_checkb_sound _ _ _ _ _ _ (id_set_mem _) Lanes (map snd prior) lane (map snd rest)
      (proj2 (candidate_lane_split _ _ _ _ _ Split))).
    intros id;rewrite id_set_mem;unfold tile_bound_at;reflexivity. }
  destruct (forallb (fun id=>negb (Nat.eqb id (loop_induction (shape_fold shape))) && negb (Nat.eqb id (shape_fold_carry shape)))
    original_inner) eqn:OriginalDistinct;[|exact None].
  destruct (IdSet.mem (candidate_tile candidate) all_set) eqn:TileFree;[exact None|].
  destruct (forallb (fun lane=>negb (IdSet.mem (lane_carry lane) all_set)) (candidate_lanes candidate)) eqn:CarryFree;[|exact None].
  destruct (nodup_fromb IdSet.empty (candidate_tile candidate::map lane_carry (candidate_lanes candidate))) eqn:Distinct;[|exact None].
  destruct (Nat.eq_dec (loop_induction (shape_fold shape)) (shape_fold_carry shape)) as [_|IndexCarry];[exact None|].
  destruct (forallb (fun lane=>negb (IdSet.mem (lane_offset lane) bound_set)) (candidate_lanes candidate)) eqn:Offsets;[|exact None].
  destruct (IdSet.mem (candidate_width candidate) bound_set) eqn:Width;[exact None|].
  destruct (IdSet.mem (candidate_thirty_two candidate) bound_set) eqn:ThirtyTwo;[exact None|].
  destruct (IdSet.mem (loop_upper (shape_fold shape)) bound_set) eqn:Upper;[exact None|].
  refine (Some {|tile_block:=block;tile_term:=term;tile_original_inner:=original_inner;tile_bound:=bound;tile_all:=all;
    tile_lane_static:=fun prior j lane rest Split=>lane_static_of shape candidate original_inner (tile_bound_at shape candidate prior)
      original_set (id_set (tile_bound_at shape candidate prior)) OriginalSet (id_set_mem _) lane (LaneChecked prior j lane rest Split);
    tile_inner_ids:=tile_inner_ids_of shape original_set (candidate_lanes candidate) original_inner;
    tile_IndexCarry:=IndexCarry|}).
  - split.
    + intros prior j lane rest Split id Member;cbn [static_inner lane_static_of] in Member;unfold tile_inner_ids_of.
      apply in_or_app;left;apply in_flat_map;exists lane;split;[exact (proj1 (candidate_lane_split _ _ _ _ _ Split))|exact Member].
    + intros id Inside;unfold tile_inner_ids_of;apply in_or_app;right;exact Inside.
  - intros id Inside;rewrite forallb_forall in OriginalDistinct;specialize (OriginalDistinct id Inside).
    apply andb_true_iff in OriginalDistinct as [I C];apply negb_true_iff,Nat.eqb_neq in I,C;split;assumption.
  - left;reflexivity.
  - intros lane Inside;right;apply in_or_app;left;apply in_map;exact Inside.
  - intros id Inside;right;apply in_or_app;right;exact Inside.
  - intros id Inside;exact Inside.
  - exact (set_mem_false _ _ _ AllSet TileFree).
  - intros lane Inside;rewrite forallb_forall in CarryFree;specialize (CarryFree lane Inside).
    apply negb_true_iff in CarryFree;exact (set_mem_false _ _ _ AllSet CarryFree).
  - exact (proj1 (nodup_fromb_sound _ _ Distinct)).
  - intros j lane Inside;rewrite forallb_forall in Offsets;specialize (Offsets lane (candidate_lane_member _ _ _ Inside)).
    apply negb_true_iff in Offsets;exact (set_mem_false _ _ _ BoundSet Offsets).
  - exact (set_mem_false _ _ _ BoundSet Width).
  - exact (set_mem_false _ _ _ BoundSet ThirtyTwo).
  - exact (set_mem_false _ _ _ BoundSet Upper).
Defined.
