(** * Successful source loops can stop at an integer boundary.
    These laws use the existing empty-result, unit-step loop semantics.
    They retain the original body callback and its exact memory effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Theorem runtime_empty_loop_split : forall iterations iw body index boundary upper memory final,
  index<=boundary<=upper ->
  run_runtime_for iterations iw [] body index upper 1 [] memory=Returned ([],final) ->
  exists prefix_iterations suffix_iterations middle,
    run_runtime_for prefix_iterations iw [] body index boundary 1 [] memory=Returned ([],middle) /\
    run_runtime_for suffix_iterations iw [] body boundary upper 1 [] middle=Returned ([],final).
Proof.
  induction iterations as [|iterations IH];intros iw body index boundary upper memory final Hbounds E.
  - cbn [run_runtime_for run_typed_for] in E;destruct (index <? upper) eqn:Eactive;[discriminate|].
    apply Z.ltb_ge in Eactive;assert (Eboundary:boundary=index) by lia;subst boundary.
    inversion E;subst final;exists 0%nat,0%nat,memory;split;
      apply run_typed_for_zero_iterations;lia.
  - destruct (Z.eq_dec index boundary) as [Eboundary|Hdifferent].
    + subst boundary;exists 0%nat,(S iterations),memory;split;[apply run_typed_for_zero_iterations;lia|exact E].
    + assert (Hactive:index<upper) by lia.
      cbn [run_runtime_for run_typed_for] in E;rewrite (proj2 (Z.ltb_lt _ _) Hactive) in E.
      destruct (signed_index_rangeb iw (index+1)) eqn:Eupdate;[|discriminate].
      unfold check_typed_region_result in E.
      destruct (body index [] memory) as [[values written]|r| |r|r] eqn:Ebody;
        cbn [bind_execution] in E;try discriminate.
      destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
      destruct (IH iw body (index+1) boundary upper written final ltac:(lia) E)
        as [prefix [suffix [middle [Eprefix Esuffix]]]].
      exists (S prefix),suffix,middle;split;[|exact Esuffix].
      cbn [run_runtime_for run_typed_for];rewrite (proj2 (Z.ltb_lt index boundary) ltac:(lia)),Eupdate.
      unfold check_typed_region_result;rewrite Ebody;cbn [runtime_arguments_check bind_execution];exact Eprefix.
Qed.

Theorem runtime_empty_loop_exact_count : forall count iterations iw body index upper memory final,
  upper=index+Z.of_nat count ->
  run_runtime_for iterations iw [] body index upper 1 [] memory=Returned ([],final) ->
  run_runtime_for count iw [] body index upper 1 [] memory=Returned ([],final).
Proof.
  induction count as [|count IH];intros iterations iw body index upper memory final Hupper E.
  - cbn [Z.of_nat] in Hupper;rewrite Z.add_0_r in Hupper;subst upper.
    assert (Ezero:run_runtime_for iterations iw [] body index index 1 [] memory=Returned ([],memory)).
    { apply run_typed_for_zero_iterations;lia. }
    rewrite E in Ezero;inversion Ezero;subst final;apply run_typed_for_zero_iterations;lia.
  - assert (Hactive:index<upper) by (rewrite Nat2Z.inj_succ in Hupper;lia).
    destruct iterations as [|iterations];cbn [run_runtime_for run_typed_for] in E|-*;
      rewrite (proj2 (Z.ltb_lt _ _) Hactive) in E|-*;[discriminate|].
    destruct (signed_index_rangeb iw (index+1)) eqn:Eupdate;[|discriminate].
    unfold check_typed_region_result in E|-*.
    destruct (body index [] memory) as [[values written]|r| |r|r] eqn:Ebody;
      cbn [bind_execution] in E|-*;try discriminate.
    destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E|-*.
    eapply IH;[rewrite Nat2Z.inj_succ in Hupper;lia|exact E].
Qed.

Theorem runtime_empty_loop_exact_prefix : forall count iterations iw body index upper memory final,
  index+Z.of_nat count<=upper ->
  run_runtime_for iterations iw [] body index upper 1 [] memory=Returned ([],final) ->
  exists suffix_iterations middle,
    run_runtime_for count iw [] body index (index+Z.of_nat count) 1 [] memory=Returned ([],middle) /\
    run_runtime_for suffix_iterations iw [] body (index+Z.of_nat count) upper 1 [] middle=Returned ([],final).
Proof.
  intros count iterations iw body index upper memory final Hbound E.
  destruct (runtime_empty_loop_split iterations iw body index (index+Z.of_nat count) upper memory final ltac:(lia) E)
    as [prefix [suffix [middle [Eprefix Esuffix]]]].
  exists suffix,middle;split;[eapply runtime_empty_loop_exact_count;[reflexivity|exact Eprefix]|exact Esuffix].
Qed.

Theorem runtime_empty_loop_group_prefix : forall width iterations iw body group upper memory final,
  Z.of_nat width*group+Z.of_nat width<=upper ->
  run_runtime_for iterations iw [] body (Z.of_nat width*group) upper 1 [] memory=Returned ([],final) ->
  exists suffix_iterations middle,
    run_runtime_for width iw [] body (Z.of_nat width*group) (Z.of_nat width*group+Z.of_nat width) 1 [] memory=Returned ([],middle) /\
    run_runtime_for suffix_iterations iw [] body (Z.of_nat width*group+Z.of_nat width) upper 1 [] middle=Returned ([],final).
Proof. intros;eapply (runtime_empty_loop_exact_prefix width);eassumption. Qed.

(** One group iteration runs [width] consecutive original iterations. *)
Definition runtime_group_iteration_body width iw (body:runtime_loop_body) : runtime_loop_body :=
  fun group values memory=>run_runtime_for width iw [] body (Z.of_nat width*group) (Z.of_nat width*group+Z.of_nat width) 1 values memory.

Theorem runtime_empty_loop_grouped_prefix : forall width groups iterations iw body group upper memory final,
  (0<width)%nat -> 0<=group -> Z.of_nat width*(group+Z.of_nat groups)<=upper -> upper<scalar_half iw Index ->
  run_runtime_for iterations iw [] body (Z.of_nat width*group) upper 1 [] memory=Returned ([],final) ->
  exists suffix_iterations middle,
    run_runtime_for groups iw [] (runtime_group_iteration_body width iw body)
      group (group+Z.of_nat groups) 1 [] memory=Returned ([],middle) /\
    run_runtime_for suffix_iterations iw [] body (Z.of_nat width*(group+Z.of_nat groups)) upper 1 [] middle=Returned ([],final).
Proof.
  intros width;induction groups as [|groups IH];intros iterations iw body group upper memory final Hwidth Hgroup Hbound Hupper E.
  - cbn [Z.of_nat];rewrite !Z.add_0_r.
    exists iterations,memory;split;[apply run_typed_for_zero_iterations;lia|exact E].
  - assert (Hfour:Z.of_nat width*group+Z.of_nat width<=upper) by (rewrite Nat2Z.inj_succ in Hbound;nia).
    destruct (runtime_empty_loop_group_prefix width iterations iw body group upper memory final Hfour E)
      as [remaining [written [Eprefix Esuffix]]].
    replace (Z.of_nat width*group+Z.of_nat width) with (Z.of_nat width*(group+1)) in Esuffix by ring.
    destruct (IH remaining iw body (group+1) upper written final Hwidth ltac:(lia)
      ltac:(rewrite Nat2Z.inj_succ in Hbound;nia) Hupper Esuffix)
      as [suffix [middle [Egroups Etail]]].
    assert (Ebound:group+Z.of_nat (S groups)=group+1+Z.of_nat groups) by (rewrite Nat2Z.inj_succ;lia).
    exists suffix,middle;split.
    + cbn [run_runtime_for run_typed_for].
      rewrite (proj2 (Z.ltb_lt group (group+Z.of_nat (S groups))) ltac:(rewrite Nat2Z.inj_succ;lia)).
      assert (Hnext:signed_index_rangeb iw (group+1)=true).
      { apply signed_index_rangeb_spec;unfold signed_index_range.
        pose proof (index_half_modulus iw);nia. }
      rewrite Hnext;unfold check_typed_region_result,runtime_group_iteration_body;rewrite Eprefix.
      cbn [runtime_arguments_check bind_execution];rewrite Ebound;exact Egroups.
    + rewrite Ebound;exact Etail.
Qed.
