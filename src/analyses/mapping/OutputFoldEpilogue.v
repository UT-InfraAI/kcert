(** An in-place output argument has exactly one read and one write. Its read
    is in the straight-line tail, before a store at the same affine index. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import execution.IterationFootprints execution.StructuredFootprints
  memory.IndexProvenance affine.AffineAccessFootprints mapping.NestedOwnership mapping.RectangularAccessPlan mapping.OutputFoldAccess.
Import ListNotations.

Definition fold_output_argument writes argument :=
  existsb (fun access => Nat.eqb (iteration_argument (affine_access_slot access)) argument) writes.

Definition fold_no_output_reads parameters writes instructions :=
  match caller_instructions_footprints parameters instructions with
  | Some accesses=>forallb (fun access =>
      match iteration_mode access with
      | ReadAccess=>negb (fold_output_argument writes (iteration_argument access))
      | WriteAccess=>true
      end) accesses
  | None=>false
  end.

Definition fold_access_to argument mode access :=
  Nat.eqb (iteration_argument access) argument &&
  match mode, iteration_mode access with
  | ReadAccess,ReadAccess | WriteAccess,WriteAccess=>true
  | _,_=>false
  end.

Definition fold_unique_update footprints argument :=
  Nat.eqb (length (filter (fold_access_to argument ReadAccess) footprints)) 1 &&
  Nat.eqb (length (filter (fold_access_to argument WriteAccess) footprints)) 1.

Definition fold_matching_store parameters facts read instruction :=
  match instruction with
  | StoreInstruction view _ indices=>
      match affine_access_certificate parameters facts view indices WriteAccess with
      | Some write=>
          Nat.eqb (iteration_argument (affine_access_slot read)) (iteration_argument (affine_access_slot write)) &&
          affine_index_eqb (affine_access_expression read) (affine_access_expression write)
      | None=>false
      end
  | _=>false
  end.

Fixpoint fold_later_store parameters facts read region :=
  match region with
  | RegionEnd _ _=>false
  | RegionDo instruction following=>
      fold_matching_store parameters facts read instruction ||
      fold_later_store parameters (affine_instruction_facts facts instruction) read following
  end.

Definition fold_epilogue_read parameters writes footprints facts instruction following :=
  match instruction with
  | LoadInstruction _ view indices=>
      match direct_caller_footprint parameters view indices ReadAccess with
      | Some caller=>
          let argument:=iteration_argument caller in
          if fold_output_argument writes argument then
            match affine_access_certificate parameters facts view indices ReadAccess with
            | Some read=>
                if nested_leaf_regionb following && fold_unique_update footprints argument &&
                  fold_later_store parameters (affine_instruction_facts facts instruction) read following
                then Some [read] else None
            | None=>None
            end
          else Some []
      | None=>None
      end
  | ForInstruction _ _ _ _ _ _ _ _ body=>
      if fold_no_output_reads parameters writes (structured_instructions body) then Some [] else None
  | _=>Some []
  end.

Fixpoint fold_epilogue_reads parameters writes footprints facts region :=
  match region with
  | RegionEnd _ _=>Some []
  | RegionDo instruction following=>
      match fold_epilogue_read parameters writes footprints facts instruction following,
            fold_epilogue_reads parameters writes footprints (affine_instruction_facts facts instruction) following with
      | Some head,Some tail=>Some (head++tail)
      | _,_=>None
      end
  end.

Lemma fold_epilogue_reads_suffix : forall done suffix parameters writes footprints facts reads,
  fold_epilogue_reads parameters writes footprints facts (fold_right RegionDo suffix done)=Some reads ->
  exists tail,fold_epilogue_reads parameters writes footprints (affine_prefix_facts facts done) suffix=Some tail /\ incl tail reads.
Proof.
  induction done as [|instruction following IH];intros suffix parameters writes footprints facts reads E.
  - exists reads;split;[exact E|apply incl_refl].
  - cbn [fold_right fold_epilogue_reads] in E.
    destruct (fold_epilogue_read _ _ _ _ _ _) as [head|] eqn:Ehead;[|discriminate].
    destruct (fold_epilogue_reads _ _ _ _ _) as [tail|] eqn:Etail;[|discriminate].
    inversion E;subst reads;destruct (IH _ _ _ _ _ _ Etail) as [found [Efound Hin]].
    exists found;split;[exact Efound|]. intros item Hitem;apply in_or_app;right;auto.
Qed.

Lemma fold_epilogue_read_refuses_unmatched : forall parameters writes footprints facts result view indices following caller read,
  direct_caller_footprint parameters view indices ReadAccess=Some caller ->
  fold_output_argument writes (iteration_argument caller)=true ->
  affine_access_certificate parameters facts view indices ReadAccess=Some read ->
  fold_later_store parameters (affine_instruction_facts facts (LoadInstruction result view indices)) read following=false ->
  fold_epilogue_read parameters writes footprints facts (LoadInstruction result view indices) following=None.
Proof. intros;cbn [fold_epilogue_read];rewrite H,H0,H1,H2,andb_false_r;reflexivity. Qed.

Lemma fold_epilogue_read_refuses_non_epilogue : forall parameters writes footprints facts result view indices following caller,
  direct_caller_footprint parameters view indices ReadAccess=Some caller ->
  fold_output_argument writes (iteration_argument caller)=true ->
  nested_leaf_regionb following=false ->
  fold_epilogue_read parameters writes footprints facts (LoadInstruction result view indices) following=None.
Proof.
  intros;cbn [fold_epilogue_read];rewrite H,H0.
  destruct (affine_access_certificate _ _ _ _ _);rewrite ?H1;reflexivity.
Qed.

Lemma fold_epilogue_read_refuses_repeated_update : forall parameters writes footprints facts result view indices following caller,
  direct_caller_footprint parameters view indices ReadAccess=Some caller ->
  fold_output_argument writes (iteration_argument caller)=true ->
  fold_unique_update footprints (iteration_argument caller)=false ->
  fold_epilogue_read parameters writes footprints facts (LoadInstruction result view indices) following=None.
Proof.
  intros;cbn [fold_epilogue_read];rewrite H,H0.
  destruct (affine_access_certificate _ _ _ _ _);rewrite ?H1,?andb_false_r;reflexivity.
Qed.

Lemma fold_no_output_reads_member : forall parameters writes instructions instruction access,
  fold_no_output_reads parameters writes instructions=true ->
  In instruction instructions ->
  caller_instruction_footprints parameters instruction=Some [access] ->
  iteration_mode access=ReadAccess ->
  fold_output_argument writes (iteration_argument access)=false.
Proof.
  intros parameters writes instructions instruction access Hcheck Hin Haccess Hmode.
  unfold fold_no_output_reads in Hcheck.
  destruct (caller_instructions_footprints parameters instructions) as [footprints|] eqn:E;[|discriminate].
  destruct (caller_instructions_footprints_member _ _ _ _ E Hin) as [local [Elocal Hmember]].
  rewrite Haccess in Elocal;inversion Elocal;subst local.
  apply forallb_forall with (x:=access) in Hcheck;[|apply Hmember;left;reflexivity].
  rewrite Hmode in Hcheck;apply negb_true_iff;exact Hcheck.
Qed.

Lemma fold_epilogue_read_at : forall done parameters writes footprints facts result view indices following reads caller,
  fold_epilogue_reads parameters writes footprints facts
    (fold_right RegionDo (RegionDo (LoadInstruction result view indices) following) done)=Some reads ->
  direct_caller_footprint parameters view indices ReadAccess=Some caller ->
  fold_output_argument writes (iteration_argument caller)=true ->
  exists read,In read reads /\
    affine_access_certificate parameters (affine_prefix_facts facts done) view indices ReadAccess=Some read.
Proof.
  intros done parameters writes footprints facts result view indices following reads caller E Ecaller Howner.
  destruct (fold_epilogue_reads_suffix _ _ _ _ _ _ _ E) as [tail [Etail Hin]].
  cbn [fold_epilogue_reads fold_epilogue_read] in Etail.
  rewrite Ecaller,Howner in Etail.
  destruct (affine_access_certificate _ _ _ _ _) as [read|] eqn:Er;[|discriminate].
  destruct (_ && _ && _) eqn:Hmatched;[|discriminate].
  destruct (fold_epilogue_reads parameters writes footprints
    (affine_instruction_facts (affine_prefix_facts facts done) (LoadInstruction result view indices)) following)
    as [rest|];[|discriminate].
  injection Etail as <-;exists read;split;[apply Hin;left;reflexivity|reflexivity].
Qed.

Lemma fold_epilogue_nested_reads : forall done parameters writes footprints facts
    lower upper step induction arguments initial results carried body following reads,
  fold_epilogue_reads parameters writes footprints facts
    (fold_right RegionDo
      (RegionDo (ForInstruction lower upper step induction arguments initial results carried body) following)
      done)=Some reads ->
  fold_no_output_reads parameters writes (structured_instructions body)=true.
Proof.
  intros.
  destruct (fold_epilogue_reads_suffix _ _ _ _ _ _ _ H) as [tail [Etail _]].
  cbn [fold_epilogue_reads fold_epilogue_read] in Etail.
  destruct (fold_no_output_reads _ _ _) eqn:E;[reflexivity|discriminate].
Qed.

Lemma fold_later_store_sound : forall parameters region facts read writes,
  fold_later_store parameters facts read region=true ->
  output_fold_writes parameters facts region=Some writes ->
  exists write,In write writes /\ affine_access_expression read=affine_access_expression write.
Proof.
  intros parameters region;induction region as [kind names|instruction following IH];
    intros facts read writes Hlater Ewrites;[discriminate|].
  cbn [fold_later_store] in Hlater;apply orb_true_iff in Hlater.
  cbn [output_fold_writes] in Ewrites.
  destruct (output_fold_instruction_writes parameters facts instruction) as [head|] eqn:Ehead;[|discriminate].
  destruct (output_fold_writes parameters (affine_instruction_facts facts instruction) following)
    as [tail|] eqn:Etail;[|discriminate].
  injection Ewrites as <-;destruct Hlater as [Hmatch|Hlater].
  - destruct instruction;cbn [fold_matching_store] in Hmatch;try discriminate.
    destruct (affine_access_certificate parameters facts view indices WriteAccess) as [write|] eqn:Ewrite;[|discriminate].
    cbn [output_fold_instruction_writes instruction_affine_footprints] in Ehead.
    rewrite Ewrite in Ehead;injection Ehead as <-.
    apply andb_true_iff in Hmatch as [_ Hindex].
    exists write;split;[apply in_or_app;left;left;reflexivity|apply affine_index_eqb_sound;exact Hindex].
  - destruct (IH _ _ _ Hlater Etail) as [write [Hin Hindex]].
    exists write;split;[apply in_or_app;right;exact Hin|exact Hindex].
Qed.

Lemma fold_epilogue_reads_match_writes : forall parameters region facts writes footprints reads,
  output_fold_writes parameters facts region=Some writes ->
  fold_epilogue_reads parameters writes footprints facts region=Some reads ->
  forall read,In read reads ->
  exists write,In write writes /\ affine_access_expression read=affine_access_expression write.
Proof.
  intros parameters region.
  assert (H : forall current facts local all footprints reads,
    output_fold_writes parameters facts current=Some local ->
    fold_epilogue_reads parameters all footprints facts current=Some reads ->
    forall read,In read reads ->
    exists write,In write local /\ affine_access_expression read=affine_access_expression write).
  { induction current as [kind names|instruction following IH];
      intros facts local all footprints reads Ewrites Ereads read Hin.
    - cbn [fold_epilogue_reads] in Ereads;injection Ereads as <-;contradiction.
    - cbn [output_fold_writes] in Ewrites;cbn [fold_epilogue_reads] in Ereads.
      destruct (output_fold_instruction_writes parameters facts instruction) as [head|];[|discriminate].
      destruct (output_fold_writes parameters (affine_instruction_facts facts instruction) following)
        as [tail|] eqn:Etail;[|discriminate].
      injection Ewrites as <-.
      destruct (fold_epilogue_read parameters all footprints facts instruction following) as [first|] eqn:Efirst;[|discriminate].
      destruct (fold_epilogue_reads parameters all footprints (affine_instruction_facts facts instruction) following)
        as [rest|] eqn:Erest;[|discriminate].
      injection Ereads as <-;apply in_app_or in Hin.
      assert (Hlater:exists write,In write tail /\ affine_access_expression read=affine_access_expression write).
      { destruct Hin as [Hin|Hin];[|eapply IH;eassumption].
        destruct instruction;cbn [fold_epilogue_read] in Efirst;
          try (injection Efirst as <-;contradiction).
        all:try match type of Efirst with context [fold_no_output_reads ?p ?w ?body] =>
          destruct (fold_no_output_reads p w body); [injection Efirst as <-;contradiction|discriminate] end.
        destruct (direct_caller_footprint _ _ _ _) as [caller|];[|discriminate].
        destruct (fold_output_argument all (iteration_argument caller));[|injection Efirst as <-;contradiction].
        destruct (affine_access_certificate _ _ _ _ _) as [access|];[|discriminate].
        destruct (_ && _ && _) eqn:Hcheck;[|discriminate].
        injection Efirst as <-;destruct Hin as [<-|[]].
        apply andb_true_iff in Hcheck as [_ Hstore].
        eapply fold_later_store_sound;eassumption. }
      destruct Hlater as [write [Hwrite Hindex]].
      exists write;split;[apply in_or_app;right;exact Hwrite|exact Hindex]. }
  intros;eapply H;eassumption.
Qed.

Lemma fold_epilogue_read_refuses_nonaffine : forall parameters writes footprints facts result view indices following caller,
  direct_caller_footprint parameters view indices ReadAccess=Some caller ->
  fold_output_argument writes (iteration_argument caller)=true ->
  affine_access_certificate parameters facts view indices ReadAccess=None ->
  fold_epilogue_read parameters writes footprints facts (LoadInstruction result view indices) following=None.
Proof. intros;cbn [fold_epilogue_read];rewrite H,H0,H1;reflexivity. Qed.

Lemma fold_epilogue_read_refuses_nested : forall parameters writes footprints facts lower upper step induction
    arguments initial results carried body following,
  fold_no_output_reads parameters writes (structured_instructions body)=false ->
  fold_epilogue_read parameters writes footprints facts
    (ForInstruction lower upper step induction arguments initial results carried body) following=None.
Proof. intros;cbn [fold_epilogue_read];rewrite H;reflexivity. Qed.
