(** Normalize a parser's SSA identities for the persistent kernel's gate/cell
    inputs. Check the complete nested region, its finite injection and ABI. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory KernelArguments LaunchContext ThreadStep.
From Kcert.Analyses.execution Require Import BoundedStructured ScopedStructuredRenaming.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Forms.rnn_persistent Require Import RnnFootPairs RnnLaunchApart.
Import ListNotations.
Open Scope nat_scope.

Definition rnn_body_transport original renamed := forall fuel iw cfg context expected types args m values final,
 argument_ids args=global_ids -> check_execution_context iw context=Returned tt ->
 eval_region_in_context fuel iw cfg context expected types original (argument_environment args) m=Returned (values,final) ->
 eval_region_in_context fuel iw cfg context expected types renamed (argument_environment args) m=Returned (values,final).
Lemma rnn_body_transport_id : forall original,rnn_body_transport original original.
Proof. intros original;unfold rnn_body_transport;auto. Qed.

Fixpoint rnn_rename_region (f:nat->nat) (body:structured_region) : option structured_region :=
 match body with
 | RegionEnd kind ids=>Some (RegionEnd kind (map f ids))
 | RegionDo instruction following=>
 let head:=match instruction with
 | ForInstruction lo hi step iv args initial results types inner=>
  option_map (ForInstruction (f lo) (f hi) (f step) (f iv) (map f args) (map f initial) (map f results) types) (rnn_rename_region f inner)
 | IfInstruction condition results types yes no=>
   match rnn_rename_region f yes,rnn_rename_region f no with Some y,Some n=>Some (IfInstruction (f condition) (map f results) types y n)
   | _,_=>None end
 | other=>vector_rename_instruction f other end in
 match head,rnn_rename_region f following with Some i,Some tail=>Some (RegionDo i tail) | _,_=>None end end.

Definition rnn_certify_renamed_body (original:structured_region) (rename:nat->nat)
 :option {renamed:structured_region | rnn_body_transport original renamed}.
Proof.
 destruct (rnn_rename_region rename original) as [renamed|];[|exact None].
 pose (support:=nodup Nat.eq_dec (global_ids++structured_region_identities original)).
 destruct (certify_scoped_structured_region support rename original renamed) as [Syntax|];[|exact None].
 destruct (scoped_injectiveb support rename) eqn:Inj;[|exact None].
 destruct (forallb (fun id=>if id<?8 then Nat.eqb (rename id) id else 8<=?rename id) support) eqn:ABI;[|exact None].
 refine (Some (exist _ renamed _));intros fuel iw cfg ctx expected types args m vals final Ids Context Exec.
 eapply scoped_structured_region_execution;[exact Context|apply scoped_injectiveb_sound;exact Inj| |exact Syntax|exact Exec].
 intros id Member;rewrite forallb_forall in ABI;specialize (ABI id Member).
 destruct (Nat.ltb_spec id 8) as [Small|Large].
 - apply Nat.eqb_eq in ABI;rewrite ABI;reflexivity.
 - apply Nat.leb_le in ABI.
   assert (Orig:~In id (argument_ids args)) by (rewrite Ids,rnn_global_small;lia).
   assert (Dest:~In (rename id) (argument_ids args)) by (rewrite Ids,rnn_global_small;lia).
   rewrite (lookup_argument_absent _ _ Orig),(lookup_argument_absent _ _ Dest);reflexivity.
Defined.
