(** The shared memory relation gives exact caller-visible byte observations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses Require Import coalesce.CoalescedMemoryRelation.
Import ListNotations.
Theorem coalesced_related_caller_result:forall input groups keys first second,
 coalesced_memory_related groups(map entry_identity(input_caller input))keys first second->
 byte_memory_equiv(caller_result input first)(caller_result input second).
Proof.
 intros input groups keys first second[Copied Slices]id;unfold caller_result.
 destruct(existsb(fun entry=>Nat.eqb id(entry_identity entry))(input_caller input))eqn:Present;[|exact I].
 apply existsb_exists in Present as[entry[Member Same]];apply Nat.eqb_eq in Same;subst id.
 destruct(Copied _ ltac:(apply in_map;exact Member))as[a[b[First[Second Equal]]]];rewrite First,Second;exact Equal.
Qed.
