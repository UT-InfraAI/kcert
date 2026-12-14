(** The finite child-block batch is derived from the checked owner quotient. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Barrier.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedBarrierReadiness.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_child_blocks groups(parent:N):=map(fun slot=>Z.to_N(Z.of_N parent*groups+Z.of_nat slot))(seq 0(Z.to_nat groups)).
Theorem coalesced_child_blocks_membership:forall groups parent logical,
 0<groups->(In logical(coalesced_child_blocks groups parent)<->Z.of_N logical/groups=Z.of_N parent).
Proof.
 intros groups parent logical Positive;unfold coalesced_child_blocks;split.
 - intros Member;apply in_map_iff in Member as[slot[Identity Range]];apply in_seq in Range as[Lower Upper].
   pose proof(N2Z.is_nonneg parent);pose proof(Nat2Z.is_nonneg slot).
   assert(Slot:0<=Z.of_nat slot<groups).
   { cbn in Upper;apply Nat2Z.inj_lt in Upper;rewrite Z2Nat.id in Upper by lia;lia. }
   subst logical;rewrite Z2N.id by nia.
   rewrite Z.div_add_l by lia;rewrite Z.div_small by exact Slot;lia.
 - intros Quotient;pose proof(N2Z.is_nonneg logical);pose proof(N2Z.is_nonneg parent).
   pose proof(Z.mod_pos_bound(Z.of_N logical)groups Positive)as Range.
   pose proof(Z.div_mod(Z.of_N logical)groups ltac:(lia))as Split.
   apply in_map_iff;exists(Z.to_nat(Z.of_N logical mod groups));split.
   + rewrite Z2Nat.id by lia;replace(Z.of_N parent*groups+Z.of_N logical mod groups)with(Z.of_N logical)by nia;apply N2Z.id.
   + apply in_seq;split;[lia|apply Nat2Z.inj_lt;rewrite !Z2Nat.id by lia;lia].
Qed.
Theorem coalesced_child_blocks_unique:forall groups parent,
 0<groups->NoDup(coalesced_child_blocks groups parent).
Proof.
 intros groups parent Positive;unfold coalesced_child_blocks.
 assert(Injective:forall first second,Z.to_N(Z.of_N parent*groups+Z.of_nat first)=Z.to_N(Z.of_N parent*groups+Z.of_nat second)->first=second).
 { intros first second Equal;apply Nat2Z.inj;apply(f_equal Z.of_N)in Equal;
   rewrite !Z2N.id in Equal by(pose proof(N2Z.is_nonneg parent);pose proof(Nat2Z.is_nonneg first);pose proof(Nat2Z.is_nonneg second);nia);lia. }
 assert(Unique:NoDup(seq 0(Z.to_nat groups)))by apply seq_NoDup.
 induction Unique as[|head rest Absent Unique IH];cbn;constructor;[|exact IH].
 intro Member;apply in_map_iff in Member as[slot[Equal Present]];apply Absent;rewrite <-(Injective slot head Equal);exact Present.
Qed.
Lemma coalesced_child_blocks_selected:forall groups parent logical,
 0<groups->(existsb(N.eqb logical)(coalesced_child_blocks groups parent)=true<->Z.of_N logical/groups=Z.of_N parent).
Proof.
 intros;rewrite <-coalesced_child_blocks_membership by assumption;rewrite existsb_exists;split.
 - intros[block[Member Same]];apply N.eqb_eq in Same;congruence.
 - intros Member;exists logical;split;[exact Member|apply N.eqb_refl].
Qed.
Theorem coalesced_paired_block_selection:forall limits groups original first second parent,
 checked_coalesced_launch limits groups original->coalesced_barrier_pair limits groups original first second->
 existsb(N.eqb(block_of_thread first))(coalesced_child_blocks groups parent)=N.eqb(block_of_thread second)parent.
Proof.
 intros limits groups original first second parent Checked Pair.
 pose proof(coalesced_barrier_block_parent _ _ _ _ _ Checked Pair)as Quotient.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[_[Positive Rest]]].
 destruct(existsb(N.eqb(block_of_thread first))(coalesced_child_blocks groups parent))eqn:Selected;
 destruct(N.eqb(block_of_thread second)parent)eqn:Parent;try reflexivity;exfalso.
 - apply coalesced_child_blocks_selected in Selected;[|exact Positive].
   apply N.eqb_neq in Parent;apply Parent;apply N2Z.inj;congruence.
 - apply N.eqb_eq in Parent;subst parent.
   assert(SelectedTrue:existsb(N.eqb(block_of_thread first))(coalesced_child_blocks groups(block_of_thread second))=true).
   { apply coalesced_child_blocks_selected;assumption. }
   congruence.
Qed.
