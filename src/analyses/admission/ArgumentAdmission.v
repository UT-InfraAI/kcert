(** * Generate initial admission facts from source types and caller clauses.
    The first fragment uses static rank-one global buffers. A readable buffer
    must declare initialization over its full capacity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes SequenceAdmission FloatingMemoryTotality.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments TypedStorage TypedMemref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts base.ContractArguments memory.RankOneAccess base.ContractAlignment.
Import ListNotations.
Open Scope Z_scope.

Fixpoint find_buffer_requirement requirements position : option buffer_requirement :=
  match requirements with
  | []=>None
  | head::rest=>if Nat.eqb position (buffer_argument head) then Some head else find_buffer_requirement rest position
  end.
Lemma find_buffer_requirement_sound : forall requirements position requirement,
  find_buffer_requirement requirements position=Some requirement ->
  In requirement requirements /\ buffer_argument requirement=position.
Proof.
  induction requirements as [|head rest IH];intros position requirement E;cbn in E;[discriminate|].
  destruct (Nat.eqb position (buffer_argument head)) eqn:Eposition.
  - inversion E;subst;apply Nat.eqb_eq in Eposition;split;[left;reflexivity|congruence].
  - destruct (IH _ _ E) as [Hin He];split;[right;exact Hin|exact He].
Qed.

Definition full_initialization_clause width extent position region :=
  match initialized_start region,initialized_length region with
  | ContractViewOffset actual,ContractConstant count=>
      Nat.eqb actual position && (count=?Z.of_nat (storage_bytes width)*extent)
  | _,_=>false end.
Theorem full_initialization_clause_sound : forall iw values allocation width extent position view regions,
  argument_view values position=Some view -> view_offset view=0 ->
  Forall (initialized_region_valid iw values allocation) regions ->
  existsb (full_initialization_clause width extent position) regions=true ->
  initialized_bytes allocation 0 (Z.of_nat (storage_bytes width)*extent).
Proof.
  intros iw values allocation width extent position view regions Ev Ho Hregions Hcheck.
  apply existsb_exists in Hcheck as [region [Hin Hclause]].
  apply Forall_forall with (x:=region) in Hregions;[|exact Hin].
  destruct region as [start length];unfold full_initialization_clause in Hclause;cbn in Hclause.
  destruct start;try discriminate;destruct length;try discriminate.
  apply Bool.andb_true_iff in Hclause as [Eposition Ecount];apply Nat.eqb_eq in Eposition;apply Z.eqb_eq in Ecount;subst.
  destruct Hregions as [actual_start [actual_count [Es [Ec [_ [_ [_ Hi]]]]]]].
  cbn [initialized_start initialized_length contract_expression_value] in Es,Ec.
  rewrite Ev,Ho in Es;cbn in Es.
  inversion Es;inversion Ec;subst;replace (Z.of_nat (storage_bytes (view_element view))*0) with 0 in Hi by ring;exact Hi.
Qed.

Definition derive_argument_fact iw cfg schema position ty : option admission_fact :=
  match ty with
  | ScalarType Index=>match find_scalar_requirement (contract_scalars schema) position with
      | Some requirement=>if (0<=?scalar_lower requirement) && (scalar_upper requirement<?scalar_half iw Index)
          then Some (AdmissionIndex (scalar_lower requirement) (scalar_upper requirement+1))
          else Some (AdmissionScalar Index)
      | None=>Some (AdmissionScalar Index) end
  | ScalarType scalar=>Some (AdmissionScalar scalar)
  | FloatingType format=>Some (AdmissionFloating format)
  | MemrefType {|constraint_element:=width;constraint_space:=GlobalSpace;constraint_offset:=Some offset;
      constraint_extents:=[Some extent];constraint_strides:=[Some stride];constraint_identity:=true|}=>
      match find_buffer_requirement (contract_buffers schema) position with
      | Some requirement=>if (offset=?0) && (stride=?1) &&
          (storage_alignment_compatibleb (buffer_alignment requirement) width) &&
          (config_alignment cfg width=?Z.of_nat (storage_bytes width)) &&
          (negb (buffer_readable requirement) || existsb (full_initialization_clause width extent position)
            (buffer_initialized requirement))
          then Some (AdmissionView width extent (buffer_readable requirement) (buffer_writable requirement)) else None
      | None=>None end
  | FloatingMemrefType format {|constraint_element:=width;constraint_space:=GlobalSpace;constraint_offset:=Some offset;
      constraint_extents:=[Some extent];constraint_strides:=[Some stride];constraint_identity:=true|}=>
      match find_buffer_requirement (contract_buffers schema) position with
      | Some requirement=>if storage_eqb width (storage_representation (FloatingStorage format)) && (offset=?0) && (stride=?1) &&
          (storage_alignment_compatibleb (buffer_alignment requirement) width) &&
          (config_alignment cfg width=?Z.of_nat (storage_bytes width)) &&
          (negb (buffer_readable requirement) || existsb (full_initialization_clause width extent position)
            (buffer_initialized requirement))
          then Some (AdmissionFloatingView format extent (buffer_readable requirement) (buffer_writable requirement)) else None
      | None=>None end
  | _=>None end.

Theorem derived_argument_fact_sound : forall iw cfg ctx signature schema values entries position ty value fact,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error signature position=Some ty -> nth_error values position=Some value ->
  derive_argument_fact iw cfg schema position ty=Some fact ->
  admission_binding_models iw cfg ctx (listed_memory entries) fact value.
Proof.
  intros iw cfg ctx signature schema values entries position ty value fact Hi Hty Hv E.
  destruct ty as [scalar|[width space offset extents strides identity]|format|format [width space offset extents strides identity]];try discriminate.
  - destruct (input_contract_integer_argument _ _ _ _ _ _ _ _ _ Hi Hty Hv) as [bits [Evalue Hbits]];subst value.
    destruct scalar;cbn [derive_argument_fact] in E;try (inversion E;subst;exists bits;auto).
    destruct (find_scalar_requirement (contract_scalars schema) position) as [requirement|] eqn:Erequirement;
      [|inversion E;subst;exists bits;auto].
    destruct ((0<=?scalar_lower requirement) && (scalar_upper requirement<?scalar_half iw Index)) eqn:Ebounds;
      [|inversion E;subst;exists bits;auto].
    inversion E;subst fact;apply Bool.andb_true_iff in Ebounds as [Hlo Hhi];apply Z.leb_le in Hlo;apply Z.ltb_lt in Hhi.
    destruct (checked_argument_bound _ _ _ _ _ _ _ _ Hi Erequirement) as [number [Enumber Hrange]].
    unfold argument_integer in Enumber;rewrite Hv in Enumber.
    rewrite (proj2 (value_wfb_spec _ _) Hbits) in Enumber;inversion Enumber;subst number.
    assert (Esigned:signed_bits iw Index bits=bits) by (apply signed_nonnegative_canonical;[exact Hbits|lia]).
    exists bits;split;[reflexivity|split;[exact Hbits|rewrite Esigned in Hrange;lia]].
  - destruct space;try discriminate;destruct offset as [offset|];try discriminate;
      destruct extents as [|[extent|] [|extra rest]];try discriminate;
      destruct strides as [|[stride|] [|extra rest]];try discriminate;
      destruct identity;try discriminate.
    cbn [derive_argument_fact] in E.
    destruct (find_buffer_requirement (contract_buffers schema) position) as [requirement|] eqn:Erequirement;[|discriminate].
    destruct ((offset=?0) && (stride=?1) && (storage_alignment_compatibleb (buffer_alignment requirement) width) &&
      (config_alignment cfg width=?Z.of_nat (storage_bytes width)) &&
      (negb (buffer_readable requirement) || existsb (full_initialization_clause width extent position)
        (buffer_initialized requirement))) eqn:Echecks;[|discriminate].
    inversion E;subst fact;repeat rewrite Bool.andb_true_iff in Echecks.
    destruct Echecks as [[[[Eoffset Estride] Ealign] Econfig] Hinit].
    apply Z.eqb_eq in Eoffset,Estride,Econfig;subst offset stride.
    destruct (input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ Hi Hty Hv)
      as [view [allocation [Evalue [Ev [Ea [Hlive [Hdomain [Hadmit [Hwidth [Hspace [Ho [He Hs]]]]]]]]]]]];subst value.
    destruct (find_buffer_requirement_sound _ _ _ Erequirement) as [Hin Eposition].
    destruct (input_contract_buffer_fact _ _ _ _ _ _ _ Hi Hin)
      as [other [other_allocation [Eother [Eotherallocation [_ [Halign [_ [Hread [Hwrite Hregions]]]]]]]]].
    rewrite Eposition,Ev in Eother;inversion Eother;subst other.
    rewrite Ea in Eotherallocation;inversion Eotherallocation;subst other_allocation.
    rewrite Hwidth,Ho in Halign;replace (allocation_base allocation+Z.of_nat (storage_bytes width)*0)
      with (allocation_base allocation) in Halign by ring.
    assert (Hconfig:config_alignment cfg (view_element view)=Z.of_nat (storage_bytes (view_element view))) by (rewrite Hwidth;exact Econfig).
    assert (Hbase:allocation_base allocation mod Z.of_nat (storage_bytes (view_element view))=0) by (rewrite Hwidth;eapply stronger_alignment_respects_storage;[exact Ealign|exact Halign]).
    exists view;split;[reflexivity|split;[exact Hwidth|split]].
    + intros index Hindex Eread.
      rewrite Eread in Hinit;cbn in Hinit.
      pose proof (full_initialization_clause_sound _ _ _ _ _ _ _ _ Ev Ho Hregions Hinit) as Hinitialized.
      rewrite <-Hwidth in Hinitialized.
      destruct (rank_one_read_total iw cfg ctx (listed_memory entries) view allocation extent extent index
        Hadmit Ea Ho He Hs Hlive Hdomain (Hread Eread) Hconfig Hbase Hinitialized Hindex ltac:(lia)) as [bits Eload].
      rewrite Hwidth in Eload;exists bits;exact Eload.
    + intros index Hindex Ewrite.
      destruct (rank_one_write_total iw cfg ctx (listed_memory entries) view allocation extent index
        (normalize_bits iw (storage_type (view_element view)) 0) Hadmit Ea Ho He Hs Hlive Hdomain
        (Hwrite Ewrite) Hconfig Hbase Hindex (make_bits_well_formed _ _ _)) as [final [Estore _]].
      rewrite Hwidth in Estore;exists final;exact Estore.
  - cbn [derive_argument_fact] in E;inversion E;subst fact.
    exact (input_contract_floating_argument _ _ _ _ _ _ _ _ _ Hi Hty Hv).
  - destruct space;try discriminate;destruct offset as [offset|];try discriminate;
      destruct extents as [|[extent|] [|extra rest]];try discriminate;
      destruct strides as [|[stride|] [|extra rest]];try discriminate;
      destruct identity;try discriminate.
    cbn [derive_argument_fact] in E.
    destruct (find_buffer_requirement (contract_buffers schema) position) as [requirement|] eqn:Erequirement;[|discriminate].
    destruct (storage_eqb width (storage_representation (FloatingStorage format)) && (offset=?0) && (stride=?1) && (storage_alignment_compatibleb (buffer_alignment requirement) width) &&
      (config_alignment cfg width=?Z.of_nat (storage_bytes width)) &&
      (negb (buffer_readable requirement) || existsb (full_initialization_clause width extent position)
        (buffer_initialized requirement))) eqn:Echecks;[|discriminate].
    inversion E;subst fact;repeat rewrite Bool.andb_true_iff in Echecks.
    destruct Echecks as [[[[[Ewidth Eoffset] Estride] Ealign] Econfig] Hinit].
    apply storage_width_eqb_spec in Ewidth;subst width.
    apply Z.eqb_eq in Eoffset,Estride,Econfig;subst offset stride.
    destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Hi Hty Hv)
      as [view [allocation [Evalue [Ev [Ea [Hlive [Hdomain [Hadmit [Hwidth [Hspace [Ho [He [Hs Htyped]]]]]]]]]]]]];subst value.
    change (view_element view=storage_representation (FloatingStorage format)) in Hwidth.
    destruct (find_buffer_requirement_sound _ _ _ Erequirement) as [Hin Eposition].
    destruct (input_contract_buffer_fact _ _ _ _ _ _ _ Hi Hin)
      as [other [other_allocation [Eother [Eotherallocation [_ [Halign [_ [Hread [Hwrite Hregions]]]]]]]]].
    rewrite Eposition,Ev in Eother;inversion Eother;subst other.
    rewrite Ea in Eotherallocation;inversion Eotherallocation;subst other_allocation.
    rewrite Hwidth,Ho in Halign;replace (allocation_base allocation+Z.of_nat (storage_bytes (storage_representation (FloatingStorage format)))*0)
      with (allocation_base allocation) in Halign by ring.
    assert (Hconfig:config_alignment cfg (view_element view)=Z.of_nat (storage_bytes (view_element view))) by (rewrite Hwidth;exact Econfig).
    assert (Hbase:allocation_base allocation mod Z.of_nat (storage_bytes (view_element view))=0) by (rewrite Hwidth;eapply stronger_alignment_respects_storage;[exact Ealign|exact Halign]).
    exists view;split;[reflexivity|split;[exact Htyped|split]].
    + intros index Hindex Eread.
      rewrite Eread in Hinit;cbn in Hinit.
      pose proof (full_initialization_clause_sound _ _ _ _ _ _ _ _ Ev Ho Hregions Hinit) as Hinitialized.
      change (initialized_bytes allocation 0 (Z.of_nat (storage_bytes (storage_representation (FloatingStorage format)))*extent)) in Hinitialized.
      rewrite <-Hwidth in Hinitialized.
      destruct (rank_one_read_total iw cfg ctx (listed_memory entries) view allocation extent extent index
        Hadmit Ea Ho He Hs Hlive Hdomain (Hread Eread) Hconfig Hbase Hinitialized Hindex ltac:(lia)) as [bits Eload].
      rewrite Hwidth in Eload;exists bits;exact Eload.
    + intros index Hindex Ewrite.
      destruct (rank_one_write_total iw cfg ctx (listed_memory entries) view allocation extent index
        (normalize_bits iw (storage_type (view_element view)) 0) Hadmit Ea Ho He Hs Hlive Hdomain
        (Hwrite Ewrite) Hconfig Hbase Hindex (make_bits_well_formed _ _ _)) as [final [Estore _]].
      rewrite Hwidth in Estore;exists final;exact Estore.
Qed.

Fixpoint derive_parameter_facts iw cfg schema position (parameters:list parameter) : option admission_facts :=
  match parameters with
  | []=>Some []
  | (id,ty)::rest=>match derive_argument_fact iw cfg schema position ty,
      derive_parameter_facts iw cfg schema (S position) rest with
      | Some fact,Some facts=>Some ((id,fact)::facts) | _,_=>None end
  end.

Lemma derived_parameter_facts_length : forall parameters iw cfg schema position facts,
  derive_parameter_facts iw cfg schema position parameters=Some facts -> length facts=length parameters.
Proof.
  induction parameters as [|[id ty] rest IH];intros iw cfg schema position facts E;cbn in E.
  - inversion E;reflexivity.
  - destruct (derive_argument_fact _ _ _ _ _) as [fact|];[|discriminate].
    destruct (derive_parameter_facts _ _ _ _ _) as [tail|] eqn:Etail;[|discriminate].
    inversion E;subst facts;cbn;f_equal;eapply IH;exact Etail.
Qed.

Lemma derived_parameter_fact_index : forall parameters iw cfg schema position facts index id fact,
  derive_parameter_facts iw cfg schema position parameters=Some facts ->
  nth_error facts index=Some (id,fact) -> exists ty,nth_error parameters index=Some (id,ty) /\
    derive_argument_fact iw cfg schema (position+index)%nat ty=Some fact.
Proof.
  induction parameters as [|[head ty] rest IH];intros iw cfg schema position facts index id fact E Hnth;cbn in E.
  - inversion E;subst;destruct index;discriminate.
  - destruct (derive_argument_fact _ _ _ _ _) as [headfact|] eqn:Ehead;[|discriminate].
    destruct (derive_parameter_facts _ _ _ _ _) as [tail|] eqn:Etail;[|discriminate].
    inversion E;subst facts;destruct index as [|index];cbn in Hnth.
    + inversion Hnth;subst;exists ty;split;[reflexivity|rewrite Nat.add_0_r;exact Ehead].
    + destruct (IH _ _ _ _ _ _ _ _ Etail Hnth) as [actual [Hparameter Hfact]].
      exists actual;split;[exact Hparameter|replace (position+S index)%nat with (S position+index)%nat by lia;exact Hfact].
Qed.

Lemma paired_from_indices : forall A B (R:A->B->Prop) left right,
  length left=length right ->
  (forall index a b,nth_error left index=Some a -> nth_error right index=Some b -> R a b) -> Forall2 R left right.
Proof.
  intros A B R left;induction left as [|a left IH];intros [|b right] Hlength Hindices;cbn in Hlength;try discriminate.
  - constructor.
  - constructor;[eapply Hindices with (index:=0%nat);reflexivity|].
    apply IH;[lia|intros index x y Hx Hy;eapply Hindices with (index:=S index);eassumption].
Qed.

Lemma modeled_facts_environment : forall iw cfg ctx memory facts arguments,
  Forall2 (fun fact argument=>fst fact=argument_identity argument /\
    admission_binding_models iw cfg ctx memory (snd fact) (argument_binding argument)) facts arguments ->
  admission_environment_models iw cfg ctx memory facts (argument_environment arguments).
Proof.
  intros iw cfg ctx memory facts arguments H;induction H as [|[id fact] argument facts arguments [Eid Hmodel] Htail IH];intros queried.
  - reflexivity.
  - cbn [admission_lookup argument_environment lookup_argument];cbn in Eid,Hmodel;rewrite <-Eid.
    destruct (Nat.eqb queried id);[exists (argument_binding argument);auto|exact (IH queried)].
Qed.

Theorem generated_argument_environment : forall iw cfg ctx parameters schema values entries arguments facts,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  admission_environment_models iw cfg ctx (listed_memory entries) facts (argument_environment arguments).
Proof.
  intros iw cfg ctx parameters schema values entries arguments facts Hi Earguments Efacts.
  destruct (attach_arguments_exact _ _ _ Earguments) as [Esignature Evalues].
  apply modeled_facts_environment.
  apply paired_from_indices.
  - rewrite (derived_parameter_facts_length _ _ _ _ _ _ Efacts).
    rewrite <-Esignature;unfold argument_signature;rewrite length_map;reflexivity.
  - intros index [id fact] argument Hfact Hargument.
    destruct (derived_parameter_fact_index _ _ _ _ _ _ _ _ _ Efacts Hfact) as [ty [Hparameter Ederived]].
    assert (Eparameter:nth_error parameters index=Some (argument_identity argument,argument_type argument)).
    { rewrite <-Esignature;unfold argument_signature;rewrite nth_error_map,Hargument;reflexivity. }
    pose proof (eq_trans (eq_sym Hparameter) Eparameter) as Epairs.
    injection Epairs as Eid Ety;subst id ty;split;[reflexivity|].
    eapply (derived_argument_fact_sound iw cfg ctx (map snd parameters) schema values entries index
      (argument_type argument) (argument_binding argument) fact);[exact Hi| | |exact Ederived].
    + rewrite nth_error_map;exact (f_equal (option_map snd) Hparameter).
    + rewrite <-Evalues,nth_error_map;exact (f_equal (option_map argument_binding) Hargument).
Qed.
