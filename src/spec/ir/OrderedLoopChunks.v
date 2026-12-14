(** * Ordered chunk execution for carried loops.
    Chunk boundaries retain every original induction update, result check,
    callback, and memory transition. Values may include floating storage bits.
    These laws do not permit reassociation or independent partial sums. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition ordered_chunk_state (A:Type) := (Z * (list A * byte_memory))%type.
Fixpoint run_ordered_steps {A:Type} (count:nat) iw check (body:typed_loop_body A)
    iv upper step values memory : execution_outcome (ordered_chunk_state A) :=
  match count with
  | O=>Returned (iv,(values,memory))
  | S rest=>if iv <? upper then
      if signed_index_rangeb iw (iv+step) then
        bind_execution (check_typed_region_result check (body iv values memory))
          (fun '(next,state)=>run_ordered_steps rest iw check body (iv+step) upper step next state)
      else Undefined "loop induction update overflow"
    else Returned (iv,(values,memory))
  end.

(** Each chunk is a prefix of the original fold. The final chunk can be short.
    The zero-chunk result retains the original completion/exhaustion test. *)
Fixpoint run_ordered_chunks {A:Type} (chunks width:nat) iw check (body:typed_loop_body A)
    iv upper step values memory : execution_outcome (typed_region_result A) :=
  match chunks with
  | O=>run_typed_for 0 iw check body iv upper step values memory
  | S rest=>bind_execution (run_ordered_steps width iw check body iv upper step values memory)
      (fun '(next,(carried,state))=>run_ordered_chunks rest width iw check body next upper step carried state)
  end.

Theorem run_ordered_steps_then_for : forall A prefix suffix iw check (body:typed_loop_body A)
    iv upper step values memory,
  run_typed_for (prefix+suffix)%nat iw check body iv upper step values memory=
    bind_execution (run_ordered_steps prefix iw check body iv upper step values memory)
      (fun '(next,(carried,state))=>run_typed_for suffix iw check body next upper step carried state).
Proof.
  intros A prefix;induction prefix as [|prefix IH];intros suffix iw check body iv upper step values memory.
  - reflexivity.
  - cbn [Nat.add run_typed_for run_ordered_steps].
    destruct (iv <? upper) eqn:Eactive.
    + destruct (signed_index_rangeb iw (iv+step));[|reflexivity].
      rewrite bind_execution_associative.
      destruct (check_typed_region_result check (body iv values memory))
        as [[carried state]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
      apply IH.
    + cbn [bind_execution].
      symmetry;apply run_typed_for_zero_iterations;apply Z.ltb_ge;exact Eactive.
Qed.

Theorem ordered_chunks_execute_identically : forall A chunks width iw check (body:typed_loop_body A)
    iv upper step values memory,
  run_ordered_chunks chunks width iw check body iv upper step values memory=
    run_typed_for (chunks*width)%nat iw check body iv upper step values memory.
Proof.
  intros A chunks;induction chunks as [|chunks IH];intros width iw check body iv upper step values memory.
  - reflexivity.
  - cbn [run_ordered_chunks Nat.mul].
    rewrite run_ordered_steps_then_for.
    destruct (run_ordered_steps width iw check body iv upper step values memory)
      as [[next [carried state]]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
    apply IH.
Qed.

Theorem ordered_chunks_preserve_completion : forall A chunks width iw check (body:typed_loop_body A)
    iv upper step values memory out final,
  run_typed_for (chunks*width)%nat iw check body iv upper step values memory=Returned (out,final) ->
  run_ordered_chunks chunks width iw check body iv upper step values memory=Returned (out,final).
Proof. intros;rewrite ordered_chunks_execute_identically;assumption. Qed.

Theorem ordered_chunks_result_typed : forall A chunks width iw check (body:typed_loop_body A)
    iv upper step values memory out final,
  check values=true ->
  run_ordered_chunks chunks width iw check body iv upper step values memory=Returned (out,final) ->
  check out=true.
Proof. intros;rewrite ordered_chunks_execute_identically in H0;eapply run_typed_for_result_typed;eassumption. Qed.

(** A flat unit-step fold can stop at an integer boundary. This supplies the
    full-group prefix and cleanup tail for source-level strip mining. *)
Theorem typed_loop_split : forall A iterations iw check (body:typed_loop_body A)
    index boundary upper values memory out final,
  index<=boundary<=upper ->
  run_typed_for iterations iw check body index upper 1 values memory=Returned (out,final) ->
  exists prefix_iterations suffix_iterations carried middle,
    run_typed_for prefix_iterations iw check body index boundary 1 values memory=Returned (carried,middle) /\
    run_typed_for suffix_iterations iw check body boundary upper 1 carried middle=Returned (out,final).
Proof.
  intros A iterations;induction iterations as [|iterations IH];intros iw check body index boundary upper values memory out final Hbounds E.
  - cbn [run_typed_for] in E;destruct (index <? upper) eqn:Eactive;[discriminate|].
    apply Z.ltb_ge in Eactive;assert (Eboundary:boundary=index) by lia;subst boundary.
    inversion E;subst out final;exists 0%nat,0%nat,values,memory;split;apply run_typed_for_zero_iterations;lia.
  - destruct (Z.eq_dec index boundary) as [Eboundary|Hdifferent].
    + subst boundary;exists 0%nat,(S iterations),values,memory;split;[apply run_typed_for_zero_iterations;lia|exact E].
    + assert (Hactive:index<upper) by lia.
      cbn [run_typed_for] in E;rewrite (proj2 (Z.ltb_lt _ _) Hactive) in E.
      destruct (signed_index_rangeb iw (index+1)) eqn:Eupdate;[|discriminate].
      destruct (check_typed_region_result check (body index values memory))
        as [[next written]|reason| |reason|reason] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
      destruct (IH iw check body (index+1) boundary upper next written out final ltac:(lia) E)
        as [prefix [suffix [carried [middle [Eprefix Esuffix]]]]].
      exists (S prefix),suffix,carried,middle;split;[|exact Esuffix].
      cbn [run_typed_for];rewrite (proj2 (Z.ltb_lt index boundary) ltac:(lia)),Eupdate,Ebody.
      cbn [bind_execution];exact Eprefix.
Qed.

Theorem typed_loop_exact_count : forall A count iterations iw check (body:typed_loop_body A)
    index upper values memory out final,
  upper=index+Z.of_nat count ->
  run_typed_for iterations iw check body index upper 1 values memory=Returned (out,final) ->
  run_typed_for count iw check body index upper 1 values memory=Returned (out,final).
Proof.
  intros A count;induction count as [|count IH];intros iterations iw check body index upper values memory out final Hupper E.
  - cbn [Z.of_nat] in Hupper;rewrite Z.add_0_r in Hupper;subst upper.
    assert (Ezero:run_typed_for iterations iw check body index index 1 values memory=Returned (values,memory)).
    { apply run_typed_for_zero_iterations;lia. }
    rewrite E in Ezero;inversion Ezero;subst;apply run_typed_for_zero_iterations;lia.
  - assert (Hactive:index<upper) by (rewrite Nat2Z.inj_succ in Hupper;lia).
    destruct iterations as [|iterations];cbn [run_typed_for] in E|-*;
      rewrite (proj2 (Z.ltb_lt _ _) Hactive) in E|-*;[discriminate|].
    destruct (signed_index_rangeb iw (index+1)) eqn:Eupdate;[|discriminate].
    destruct (check_typed_region_result check (body index values memory))
      as [[next written]|reason| |reason|reason] eqn:Ebody;cbn [bind_execution] in E|-*;try discriminate.
    eapply IH;[rewrite Nat2Z.inj_succ in Hupper;lia|exact E].
Qed.

Theorem typed_loop_exact_prefix : forall A count iterations iw check (body:typed_loop_body A)
    index upper values memory out final,
  index+Z.of_nat count<=upper ->
  run_typed_for iterations iw check body index upper 1 values memory=Returned (out,final) ->
  exists suffix_iterations carried middle,
    run_typed_for count iw check body index (index+Z.of_nat count) 1 values memory=Returned (carried,middle) /\
    run_typed_for suffix_iterations iw check body (index+Z.of_nat count) upper 1 carried middle=Returned (out,final).
Proof.
  intros A count iterations iw check body index upper values memory out final Hbound E.
  destruct (typed_loop_split A iterations iw check body index (index+Z.of_nat count) upper values memory out final ltac:(lia) E)
    as [prefix [suffix [carried [middle [Eprefix Esuffix]]]]].
  exists suffix,carried,middle;split;[eapply typed_loop_exact_count;[reflexivity|exact Eprefix]|exact Esuffix].
Qed.

Definition ordered_full_group_body {A:Type} width iw check (body:typed_loop_body A) : typed_loop_body A :=
  fun group values memory=>run_typed_for width iw check body
    (Z.of_nat width*group) (Z.of_nat width*group+Z.of_nat width) 1 values memory.

Theorem typed_loop_grouped_prefix : forall A groups width iterations iw check (body:typed_loop_body A)
    group upper values memory out final,
  (0<width)%nat -> 0<=group -> Z.of_nat width*(group+Z.of_nat groups)<=upper ->
  upper<scalar_half iw Index -> check values=true ->
  run_typed_for iterations iw check body (Z.of_nat width*group) upper 1 values memory=Returned (out,final) ->
  exists suffix_iterations carried middle,
    run_typed_for groups iw check (ordered_full_group_body width iw check body)
      group (group+Z.of_nat groups) 1 values memory=Returned (carried,middle) /\
    run_typed_for suffix_iterations iw check body
      (Z.of_nat width*(group+Z.of_nat groups)) upper 1 carried middle=Returned (out,final).
Proof.
  intros A groups;induction groups as [|groups IH];intros width iterations iw check body group upper values memory out final
    Hwidth Hgroup Hbound Hupper Hvalues E.
  - cbn [Z.of_nat];rewrite !Z.add_0_r.
    exists iterations,values,memory;split;[apply run_typed_for_zero_iterations;lia|exact E].
  - assert (Hprefix:Z.of_nat width*group+Z.of_nat width<=upper).
    { rewrite Nat2Z.inj_succ in Hbound;nia. }
    destruct (typed_loop_exact_prefix A width iterations iw check body (Z.of_nat width*group) upper values memory out final Hprefix E)
      as [remaining [next [written [Eprefix Esuffix]]]].
    assert (Hnext_values:check next=true) by (eapply run_typed_for_result_typed;[exact Hvalues|exact Eprefix]).
    replace (Z.of_nat width*group+Z.of_nat width) with (Z.of_nat width*(group+1)) in Esuffix by ring.
    destruct (IH width remaining iw check body (group+1) upper next written out final Hwidth ltac:(lia)
      ltac:(rewrite Nat2Z.inj_succ in Hbound;nia) Hupper Hnext_values Esuffix)
      as [suffix [carried [middle [Egroups Etail]]]].
    assert (Ebound:group+Z.of_nat (S groups)=group+1+Z.of_nat groups) by (rewrite Nat2Z.inj_succ;lia).
    exists suffix,carried,middle;split.
    + cbn [run_typed_for].
      rewrite (proj2 (Z.ltb_lt group (group+Z.of_nat (S groups))) ltac:(rewrite Nat2Z.inj_succ;lia)).
      assert (Hnext:signed_index_rangeb iw (group+1)=true).
      { apply signed_index_rangeb_spec;unfold signed_index_range.
        assert (Hhalf:0<scalar_half iw Index) by (destruct iw;vm_compute;reflexivity).
        rewrite Nat2Z.inj_succ in Hbound;nia. }
      rewrite Hnext;unfold check_typed_region_result,ordered_full_group_body;rewrite Eprefix.
      cbn [bind_execution];rewrite Hnext_values;cbn [bind_execution];rewrite Ebound;exact Egroups.
    + rewrite Ebound;exact Etail.
Qed.
