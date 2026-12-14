(** Successful memref executions survive rounding the bases of workgroup allocations down
    to four bytes. The grid machine observes allocation identity and contents. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch GridBarrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence Memref TypedMemref LaunchContext ThreadStep Interleaving Barrier GridRelease.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_word_floor z:=z-z mod 4.
Definition rnn_aligned_allocation a : byte_allocation :=
 match allocation_domain a with
 | WorkgroupDomain owner=>{|allocation_domain:=WorkgroupDomain owner;allocation_base:=rnn_word_floor (allocation_base a);
   allocation_size:=allocation_size a;allocation_live:=allocation_live a;allocation_readable:=allocation_readable a;
   allocation_writable:=allocation_writable a;allocation_cells:=allocation_cells a|}
 | _=>a end.
Definition rnn_rebased_memory (memory aligned:byte_memory) :=
 forall id,aligned id=option_map rnn_aligned_allocation (memory id).
Definition rnn_natural_alignment cfg:=forall w,config_alignment cfg w=Z.of_nat(storage_bytes w).

Lemma rnn_floor_bounds : forall z,0<=z -> 0<=rnn_word_floor z<=z.
Proof. intros z Zpos;unfold rnn_word_floor;pose proof (Z.mod_pos_bound z 4 ltac:(lia)).
 pose proof (Z.div_mod z 4 ltac:(lia)). pose proof (Z.div_pos z 4 Zpos ltac:(lia));lia. Qed.
Lemma rnn_floor_aligned : forall z,rnn_word_floor z mod 4=0.
Proof. intros z;unfold rnn_word_floor;pose proof (Z.div_mod z 4 ltac:(lia));replace (z-z mod 4) with ((z/4)*4) by lia.
 apply Z.mod_mul;lia. Qed.
Lemma rnn_floor_disjoint : forall a b n,a+4*n<=b -> rnn_word_floor a + 4*n <= rnn_word_floor b.
Proof.
 intros a b n H. pose proof (Z.div_le_mono (a+4*n) b 4 ltac:(lia) H) as D.
 replace (a+4*n) with (a+n*4) in D by ring. rewrite Z.div_add in D by lia.
 unfold rnn_word_floor;pose proof(Z.div_mod a 4 ltac:(lia));pose proof(Z.div_mod b 4 ltac:(lia));lia.
Qed.
Lemma rnn_floor_access : forall base w index,(base+Z.of_nat(storage_bytes w)*index) mod Z.of_nat(storage_bytes w)=0 ->
 (rnn_word_floor base+Z.of_nat(storage_bytes w)*index) mod Z.of_nat(storage_bytes w)=0.
Proof.
 intros base w index. replace (base+Z.of_nat(storage_bytes w)*index) with (base+index*Z.of_nat(storage_bytes w)) by ring.
 replace (rnn_word_floor base+Z.of_nat(storage_bytes w)*index) with (rnn_word_floor base+index*Z.of_nat(storage_bytes w)) by ring.
 rewrite !Z.mod_add by (destruct w;discriminate). destruct w;change (base mod 1=0 -> rnn_word_floor base mod 1=0) || idtac.
 - intros;apply Z.mod_1_r.
 - change (base mod 2=0 -> rnn_word_floor base mod 2=0);intros.
   apply Z.mod_divide;[lia|]. destruct (proj1 (Z.mod_divide _ 4 ltac:(lia)) (rnn_floor_aligned base)) as [n E];exists (n*2);lia.
 - intros;apply rnn_floor_aligned.
 - change (base mod 8=0 -> rnn_word_floor base mod 8=0);intros H.
   destruct (proj1 (Z.mod_divide _ 8 ltac:(lia)) H) as [n E].
   assert (Base:base mod 4=0) by (apply Z.mod_divide;[lia|exists (n*2);lia]).
   unfold rnn_word_floor;rewrite Base,Z.sub_0_r;exact H.
Qed.

Lemma rnn_rebased_valid : forall cfg a,allocation_validb cfg a=true -> allocation_validb cfg (rnn_aligned_allocation a)=true.
Proof.
 intros cfg [domain base size live read write cells] H;destruct domain;try exact H.
 apply allocation_validb_spec in H;apply allocation_validb_spec;unfold allocation_valid in *;cbn in *.
 pose proof(rnn_floor_bounds base ltac:(lia));lia.
Qed.
Lemma rnn_rebased_access : forall cfg owner mode a w index,
 rnn_natural_alignment cfg -> byte_access_check cfg owner mode a (Z.of_nat(storage_bytes w)*index) w=true ->
 byte_access_check cfg owner mode (rnn_aligned_allocation a) (Z.of_nat(storage_bytes w)*index) w=true.
Proof.
 intros cfg owner mode [domain base size live read write cells] w index Align H;destruct domain;try exact H.
 apply byte_access_check_spec in H;apply byte_access_check_spec;unfold byte_access_valid in *.
 rewrite (Align w) in *;cbn[rnn_aligned_allocation allocation_domain allocation_base allocation_size allocation_live] in *.
 destruct H as [L[V[P[X[E[A B]]]]]];repeat split;try assumption.
 - apply rnn_floor_access;exact B.
Qed.
Lemma rnn_rebased_descriptor : forall iw cfg m m' d,rnn_rebased_memory m m' ->
 admit_descriptor iw cfg m d=Returned tt -> admit_descriptor iw cfg m' d=Returned tt.
Proof.
 intros iw cfg m m' d Rel H;unfold admit_descriptor in *.
 destruct (descriptor_shape_check iw d);[|discriminate]. rewrite Rel.
 destruct (m (view_allocation d)) as [a|];[|discriminate];cbn[option_map].
 destruct (allocation_validb cfg a) eqn:Valid;[|discriminate];rewrite (rnn_rebased_valid _ _ Valid).
 enough (E:descriptor_allocation_check iw (rnn_aligned_allocation a) d=descriptor_allocation_check iw a d) by (rewrite E;exact H).
 destruct a as [dom base size l r w cells];destruct dom;reflexivity.
Qed.
Lemma rnn_resolved_multiple : forall iw d args off,resolve_memref_access iw d args=Returned off ->
 exists index,off=Z.of_nat(storage_bytes(view_element d))*index.
Proof.
 intros iw d args off H;unfold resolve_memref_access in H.
 destruct (decode_indices iw args);[|discriminate]. destruct (indices_check _ _);[|discriminate].
 destruct (nonnegative_indexb _ _);[|discriminate];injection H as <-;unfold memref_byte_offset;eauto.
Qed.

Lemma rnn_rebased_cells : forall a,allocation_cells (rnn_aligned_allocation a)=allocation_cells a.
Proof. intros [d b s l r w c];destruct d;reflexivity. Qed.
Lemma rnn_rebased_updated_cells : forall a cells,
 with_cells (rnn_aligned_allocation a) cells=rnn_aligned_allocation (with_cells a cells).
Proof. intros [d b s l r w c] cells;destruct d;reflexivity. Qed.

Lemma rnn_rebased_byte_load : forall iw cfg owner m m' id w index value,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' ->
 eval_byte_load iw cfg owner m id (Z.of_nat(storage_bytes w)*index) w=Returned value ->
 eval_byte_load iw cfg owner m' id (Z.of_nat(storage_bytes w)*index) w=Returned value.
Proof.
 intros iw cfg owner m m' id w index v Align Rel H. unfold eval_byte_load in *;rewrite Rel.
 destruct (m id) as [a|];[|discriminate];cbn[option_map].
 destruct (allocation_validb cfg a) eqn:V;[|discriminate];rewrite (rnn_rebased_valid _ _ V).
 destruct (byte_access_check _ _ _ _ _ _) eqn:A in H;[|discriminate].
 rewrite (rnn_rebased_access _ _ _ _ _ _ Align A),rnn_rebased_cells;exact H.
Qed.
Lemma rnn_rebased_byte_store : forall iw cfg owner m m' id w index v n,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' ->
 eval_byte_store iw cfg owner m id (Z.of_nat(storage_bytes w)*index) w v=Returned n ->
 exists n',eval_byte_store iw cfg owner m' id (Z.of_nat(storage_bytes w)*index) w v=Returned n' /\
 rnn_rebased_memory n n'.
Proof.
 intros iw cfg owner m m' id w index v n Align Rel H. unfold eval_byte_store in *.
 destruct v;try discriminate. destruct (_ && _);[|discriminate];rewrite Rel.
 destruct (m id) as [a|];[|discriminate];cbn[option_map].
 destruct (allocation_validb cfg a) eqn:V;[|discriminate];rewrite (rnn_rebased_valid _ _ V).
 destruct (byte_access_check _ _ _ _ _ _) eqn:A in H;[|discriminate].
 rewrite (rnn_rebased_access _ _ _ _ _ _ Align A),rnn_rebased_cells. injection H as <-.
 eexists;split;[reflexivity|]. intros other;unfold replace_allocation;destruct (Nat.eqb other id);[|apply Rel].
 cbn[option_map];rewrite rnn_rebased_updated_cells;reflexivity.
Qed.
Lemma rnn_rebased_memref_load : forall iw cfg owner m m' d args value,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' -> eval_memref_load iw cfg owner m d args=Returned value ->
 eval_memref_load iw cfg owner m' d args=Returned value.
Proof.
 intros iw cfg owner m m' d args v Align Rel H;unfold eval_memref_load in *.
 destruct (admit_descriptor iw cfg m d) as [[]| | | |] eqn:D;cbn[bind_execution] in H;try discriminate.
 rewrite (rnn_rebased_descriptor _ _ _ _ _ Rel D);cbn[bind_execution].
 destruct (resolve_memref_access _ _ _) eqn:R;cbn[bind_execution] in *;try discriminate.
 destruct (rnn_resolved_multiple _ _ _ _ R) as [index ->];eapply rnn_rebased_byte_load;eassumption.
Qed.
Lemma rnn_rebased_memref_store : forall iw cfg owner m m' d args value n,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' -> eval_memref_store iw cfg owner m d args value=Returned n ->
 exists n',eval_memref_store iw cfg owner m' d args value=Returned n' /\ rnn_rebased_memory n n'.
Proof.
 intros iw cfg owner m m' d args v n Align Rel H;unfold eval_memref_store in *.
 destruct (admit_descriptor iw cfg m d) as [[]| | | |] eqn:D;cbn[bind_execution] in H;try discriminate.
 rewrite (rnn_rebased_descriptor _ _ _ _ _ Rel D);cbn[bind_execution].
 destruct (resolve_memref_access _ _ _) eqn:R;cbn[bind_execution] in *;try discriminate.
 destruct (rnn_resolved_multiple _ _ _ _ R) as [index ->];eapply rnn_rebased_byte_store;eassumption.
Qed.
Lemma rnn_rebased_runtime_load : forall iw cfg owner m m' d args value,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' -> eval_runtime_memref_load iw cfg owner m d args=Returned value ->
 eval_runtime_memref_load iw cfg owner m' d args=Returned value.
Proof.
 intros iw cfg owner m m' d args v Align Rel H;rewrite runtime_load_erasure_equation in *.
 destruct (runtime_view_check d);[|discriminate];destruct (runtime_view_layout d);[|discriminate].
 destruct (eval_memref_load iw cfg owner m _ args) eqn:E;cbn[bind_execution] in H;try discriminate.
 rewrite (rnn_rebased_memref_load _ _ _ _ _ _ _ _ Align Rel E);exact H.
Qed.
Lemma rnn_rebased_runtime_store : forall iw cfg owner m m' d args value n,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' -> eval_runtime_memref_store iw cfg owner m d args value=Returned n ->
 exists n',eval_runtime_memref_store iw cfg owner m' d args value=Returned n' /\ rnn_rebased_memory n n'.
Proof.
 intros iw cfg owner m m' d args v n Align Rel H;rewrite runtime_store_erasure_equation in *.
 destruct (runtime_view_check d);[|discriminate];destruct (runtime_view_layout d);[|discriminate].
 destruct (runtime_store_value d v);cbn[bind_execution] in *;try discriminate.
 eapply rnn_rebased_memref_store;eassumption.
Qed.

(** Eliminate a checked pure computation identically on both sides. *)
Ltac rebase_pure H :=
 repeat first [
   match type of H with context [bind_execution ?o _] =>
     let E:=fresh "E" in destruct o eqn:E;cbn[bind_execution] in H |- *;try discriminate end
 |match type of H with context [if ?b then _ else _] => destruct b eqn:?;try discriminate end].
Ltac rebase_passthrough H Rel :=
 rebase_pure H;injection H as <- <-;eexists;split;[reflexivity|exact Rel].
Lemma rnn_rebased_primitive : forall iw cfg ctx inst env m m' local n,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' -> primitive_instruction inst=true ->
 eval_instruction_in_context iw cfg ctx 0 no_nested_runner inst env m=Returned (local,n) ->
 exists n',eval_instruction_in_context iw cfg ctx 0 no_nested_runner inst env m'=Returned (local,n') /\ rnn_rebased_memory n n'.
Proof.
 intros iw cfg ctx inst env m m' local n Align Rel Prim H.
 unfold eval_instruction_in_context in *;destruct (check_execution_context iw ctx);cbn[bind_execution] in *;try discriminate.
 destruct inst;try discriminate.
 - rebase_passthrough H Rel.
 - destruct (lookup_runtime_view _ _) eqn:V;cbn[bind_execution] in *;try discriminate.
   destruct (lookup_scalars _ _) eqn:S;cbn[bind_execution] in *;try discriminate.
   destruct (eval_runtime_memref_load iw cfg _ m _ _) eqn:L;cbn[bind_execution] in H;try discriminate.
   rewrite (rnn_rebased_runtime_load _ _ _ _ _ _ _ _ Align Rel L);cbn[bind_execution].
   rebase_passthrough H Rel.
 - destruct (lookup_runtime_view _ _) eqn:V;cbn[bind_execution] in *;try discriminate.
   destruct (lookup_binding _ _) eqn:B;cbn[bind_execution] in *;try discriminate.
   destruct (lookup_scalars _ _) eqn:S;cbn[bind_execution] in *;try discriminate.
   destruct (eval_runtime_memref_store iw cfg _ m _ _ _) eqn:W;cbn[bind_execution] in H;try discriminate.
   injection H as <- <-;destruct (rnn_rebased_runtime_store _ _ _ _ _ _ _ _ _ Align Rel W) as [n'[Write Next]].
   rewrite Write;eexists;split;[reflexivity|exact Next].
 - rebase_passthrough H Rel.
 - unfold bind_binding_result in *;rebase_passthrough H Rel.
 - unfold bind_binding_result in *;rebase_passthrough H Rel.
 - destruct ctx;try discriminate;rebase_passthrough H Rel.
 - rebase_passthrough H Rel.
Qed.

Lemma rnn_rebased_thread : forall iw cfg ctx ctrl m m' next n,
 rnn_natural_alignment cfg -> rnn_rebased_memory m m' -> step_thread iw cfg ctx ctrl m=Returned (next,n) ->
 exists n',step_thread iw cfg ctx ctrl m'=Returned (next,n') /\ rnn_rebased_memory n n'.
Proof.
 intros iw cfg ctx ctrl m m' next n Align Rel H. unfold step_thread in *.
 destruct (check_execution_context iw ctx);cbn[bind_execution] in *;try discriminate.
 destruct ctrl as [kind types region env k|];try discriminate.
 destruct region as [exit ids|inst after].
 - rebase_passthrough H Rel.
 - destruct inst.
   all:try solve [rebase_passthrough H Rel].
   all:match type of H with context [bind_execution (eval_instruction_in_context _ _ _ _ _ ?instruction _ _) _] =>
     destruct (eval_instruction_in_context iw cfg ctx 0 no_nested_runner instruction env m) as [[e last]| | | |] eqn:Exec;
     cbn[bind_execution] in H;try discriminate;injection H as <- <-;
     destruct (rnn_rebased_primitive _ _ _ instruction _ _ _ _ _ Align Rel eq_refl Exec) as [n'[Exec' Next]];
     rewrite Exec';eexists;split;[reflexivity|exact Next] end.
Qed.

Lemma rnn_rebased_collective_thread : forall settings caps thread m m' next n,
 rnn_natural_alignment (settings_memory settings) -> rnn_rebased_memory m m' ->
 step_collective_thread settings caps thread m=Returned (next,n) ->
 exists n',step_collective_thread settings caps thread m'=Returned (next,n') /\ rnn_rebased_memory n n'.
Proof.
 intros settings caps thread m m' next n Align Rel H;unfold step_collective_thread in *.
 destruct (check_bound_launch_context _ _ _);cbn[bind_execution] in *;try discriminate.
 destruct (collective_wait thread);try discriminate.
 destruct (thread_state (collective_thread thread)) as [kind types reg env k|] eqn:Control;
 [destruct reg as [exit ids|inst after];[|destruct inst]|].
 all:try solve [rebase_passthrough H Rel].
 all:try (match type of H with context [bind_execution (step_thread ?iw ?cfg ?ctx ?ctrl ?mem) _] =>
   destruct (step_thread iw cfg ctx ctrl mem) as [[e last]| | | |] eqn:Step;cbn[bind_execution] in H;try discriminate;
   injection H as <- <-;destruct (rnn_rebased_thread _ _ _ _ _ _ _ _ Align Rel Step) as [n'[Step' Next]];
   rewrite Step';eexists;split;[reflexivity|exact Next] end).
 all:destruct (_ && _);try discriminate;destruct operands;try discriminate;injection H as <- <-;eexists;split;[reflexivity|exact Rel].
Qed.

Definition rnn_with_grid_memory s m :=
 with_grid_collective s (with_collective (grid_collective s) (collective_threads (grid_collective s)) m
   (collective_publications (grid_collective s))).
Definition rnn_grid_memory s:=collective_memory(grid_collective s).
Lemma rnn_rebased_grid_step : forall action s m' next,
 rnn_natural_alignment (settings_memory (collective_settings (grid_collective s))) ->
 rnn_rebased_memory (rnn_grid_memory s) m' -> grid_step action s=Returned next ->
 exists n',grid_step action (rnn_with_grid_memory s m')=Returned (rnn_with_grid_memory next n') /\
 rnn_rebased_memory (rnn_grid_memory next) n' /\
 collective_settings (grid_collective next)=collective_settings (grid_collective s).
Proof.
 intros action [[settings caps threads m publications] sites gridpub] m' next Align Rel H.
 cbn[rnn_grid_memory grid_collective collective_memory collective_settings] in *.
 destruct action as [index|index|].
 - unfold grid_step,advance_grid,rnn_with_grid_memory in *;
   cbn[with_grid_collective with_collective grid_collective collective_threads collective_settings] in *.
   destruct (nth_error threads index) as [t|] eqn:Thread;[|discriminate].
   destruct (grid_arrive settings t) eqn:Arrive.
   + injection H as <-;eexists;split;[reflexivity|split;[exact Rel|reflexivity]].
   + unfold advance_collective in *;cbn[collective_threads collective_capabilities collective_memory collective_settings with_collective] in *.
     rewrite Thread in H |- *. destruct (step_collective_thread settings caps t m) as [[th n]| | | |] eqn:Step;
       cbn[bind_execution] in H;try discriminate;injection H as <-.
     destruct (rnn_rebased_collective_thread _ _ _ _ _ _ _ Align Rel Step) as [n'[S N]].
     rewrite S;eexists;split;[reflexivity|split;[exact N|reflexivity]].
 - unfold grid_step,release_block_grid,rnn_with_grid_memory in *;
   cbn[with_grid_collective with_collective grid_collective grid_sites collective_threads collective_settings] in *.
   destruct (nth_error threads index) as [t|] eqn:Thread;[|discriminate].
   destruct (grid_waitingb sites t);[discriminate|]. unfold release_block in *;
     cbn[with_collective collective_threads collective_settings collective_capabilities collective_publications collective_memory] in *.
   rewrite Thread in H |- *. destruct (collective_wait t);[|discriminate].
   destruct (_ && _);[|discriminate];destruct (forallb _ _);[|discriminate];injection H as <-.
   eexists;split;[reflexivity|split;[exact Rel|reflexivity]].
 - unfold grid_step,release_grid,rnn_with_grid_memory in *;
   cbn[with_grid_collective with_collective grid_collective grid_sites collective_threads collective_memory] in *.
   destruct threads;[discriminate|];destruct (collective_wait b);[|discriminate].
   destruct (grid_siteb _ _);[|discriminate];destruct (forallb _ _);[|discriminate];injection H as <-.
   eexists;split;[reflexivity|split;[exact Rel|reflexivity]].
Qed.

Lemma rnn_rebased_grid_schedule : forall schedule s m' next,
 rnn_natural_alignment (settings_memory (collective_settings (grid_collective s))) ->
 rnn_rebased_memory (rnn_grid_memory s) m' -> run_grid_schedule schedule s=Returned next ->
 exists n',run_grid_schedule schedule (rnn_with_grid_memory s m')=Returned (rnn_with_grid_memory next n') /\
 rnn_rebased_memory (rnn_grid_memory next) n'.
Proof.
 induction schedule as [|act rest IH];intros s m' next Align Rel H;cbn[run_grid_schedule] in *.
 - injection H as <-;eexists;split;[reflexivity|exact Rel].
 - destruct (grid_step act s) as [inter| | | |] eqn:Step;cbn[bind_execution] in H;try discriminate.
   destruct (rnn_rebased_grid_step _ _ _ _ Align Rel Step) as [middle[Sim[Next Settings]]].
   rewrite Sim;cbn[bind_execution];apply IH;[rewrite Settings;exact Align|exact Next|exact H].
Qed.
Lemma rnn_rebased_initialize_grid : forall settings caps body ps m s,
 initialize_grid settings caps body ps m=Returned s -> forall m',
 initialize_grid settings caps body ps m'=Returned (rnn_with_grid_memory s m') /\
 rnn_grid_memory s=m /\ collective_settings (grid_collective s)=settings.
Proof.
 intros settings caps body ps m s H m';unfold initialize_grid,initialize_interleaving in *.
 destruct (_ && _);[|discriminate]. destruct (check_launch _ _);cbn[bind_execution] in *;try discriminate.
 destruct (check_pool _ _);cbn[bind_execution] in *;try discriminate.
 destruct (owners_distinctb _);cbn[bind_execution machine_threads] in *;try discriminate.
 destruct (full_blocksb _ _);[|discriminate];injection H as <-;repeat split;reflexivity.
Qed.
Theorem rnn_rebased_execute_grid : forall settings caps body ps m m' schedule s,
 rnn_natural_alignment (settings_memory settings) -> rnn_rebased_memory m m' ->
 execute_grid settings caps body ps m schedule=Returned s ->
 exists n',execute_grid settings caps body ps m' schedule=Returned (rnn_with_grid_memory s n') /\
 rnn_rebased_memory (rnn_grid_memory s) n'.
Proof.
 intros settings caps body ps m m' schedule s Align Rel H;unfold execute_grid in *.
 destruct (initialize_grid settings caps body ps m) eqn:Init;cbn[bind_execution] in H;try discriminate.
 destruct (rnn_rebased_initialize_grid _ _ _ _ _ _ Init m') as [Init'[Memory Settings]].
 rewrite Init';cbn[bind_execution];unfold execute_grid_schedule in *.
 destruct (run_grid_schedule schedule value) eqn:Run;cbn[bind_execution] in H;try discriminate.
 destruct (grid_finishedb value0) eqn:Finished;[|discriminate];injection H as <-.
 destruct (rnn_rebased_grid_schedule _ _ _ _ ltac:(rewrite Settings;exact Align) ltac:(rewrite Memory;exact Rel) Run)
   as [n'[Simulation Final]].
 rewrite Simulation;cbn[bind_execution].
 change (grid_finishedb (rnn_with_grid_memory value0 n')) with (grid_finishedb value0).
 rewrite Finished;eauto.
Qed.

Definition rnn_grid_machine_outcome (l:grid_launch) init final :=
 exists schedule state,execute_grid (grid_launch_settings l) (grid_launch_capabilities l) (grid_launch_body l)
   (grid_launch_participants l) init schedule=Returned state /\
 global_memory_equiv (rnn_grid_memory state) final.
Theorem rnn_grid_machine_conforms : grid_barrier_conformance rnn_grid_machine_outcome.
Proof. intros l init final _ Run;exact Run. Qed.
Lemma rnn_rebased_global_result : forall original aligned final,
 rnn_rebased_memory original aligned -> global_memory_equiv original final -> global_memory_equiv aligned final.
Proof.
 intros original aligned final Rel Equiv id;rewrite Rel;specialize (Equiv id).
 destruct (original id) as [[dom base size live read write cells]|],(final id) as [b|];try exact Equiv.
 all:destruct dom;try exact Equiv.
 intros [Domain|Domain];[discriminate|].
 destruct (Equiv (or_intror Domain)) as [Header _]. destruct b;unfold allocation_header in Header;cbn in *;congruence.
Qed.
Theorem rnn_device_on_rebased_scratch : forall device,grid_barrier_conformance device ->
 forall l init aligned final,rnn_natural_alignment (settings_memory (grid_launch_settings l)) ->
 rnn_rebased_memory init aligned -> grid_barrier_launch_ok l init -> device l init final ->
 rnn_grid_machine_outcome l aligned final.
Proof.
 intros device P1 l init aligned final Align Rel Launch Run.
 destruct (P1 l init final Launch Run) as [schedule[state[Exec Observed]]].
 destruct (rnn_rebased_execute_grid _ _ _ _ _ _ _ _ Align Rel Exec) as [n'[Exec' Bytes]].
 exists schedule,(rnn_with_grid_memory state n');split;[exact Exec'|].
 change (global_memory_equiv n' final);eapply rnn_rebased_global_result;[exact Bytes|exact Observed].
Qed.
Lemma rnn_rebased_grid_contract : forall l init aligned,rnn_rebased_memory init aligned ->
 grid_runtime_contract l init -> grid_runtime_contract l aligned.
Proof.
 intros l init aligned Rel [Y Z BY BZ Blocks Full Counter Align Apart];constructor;try assumption.
 intros id a Found Domain;rewrite Rel in Found.
 destruct (init id) as [[dom b size live read write cells]|] eqn:A;[|discriminate].
 destruct dom;cbn[option_map rnn_aligned_allocation] in Found;injection Found as <-;try discriminate.
 eapply Apart;[exact A|reflexivity].
Qed.
