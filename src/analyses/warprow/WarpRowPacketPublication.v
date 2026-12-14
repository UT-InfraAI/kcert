(** Packet publication is an address permutation of the existing logical
    launch log. The same trusted control machine, shuffles, physical action
    decoder, schedules, progress and termination proofs are reused. The
    observation here explicitly consumes the remapped log; it does not
    claim that the old word-strided stores are packet stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.Arith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import OrderedWarpRow OrderedWarpFold.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
From Kcert.Analyses.warprow Require Import WarpRowLaunch WarpRowPacketOwnership.
Import ListNotations.
Open Scope nat_scope.

Definition warp_row_packet_log kernel columns packet(log:list(nat*list Z)) :=
 map(fun entry=>(wrp_address(warp_row_width(warp_row_levels kernel))packet columns(fst entry),snd entry))log.
Definition warp_row_packet_publication kernel columns packet row lane(state:warp_row_state) :=
 map(fun column=>(row*columns+column,warp_row_finish kernel row(warp_row_roots(warp_row_lanes state lane))))
  (warp_row_packet_owned(warp_row_levels kernel)columns packet lane).

Theorem warp_row_packet_log_one:forall kernel columns log,0<columns->
 warp_row_packet_log kernel columns 1 log=log.
Proof.
 intros kernel columns log Columns;unfold warp_row_packet_log.
 rewrite <-(map_id log)at 2;apply map_ext;intros[output words];cbn[fst snd].
 unfold wrp_address;rewrite wrp_permute_one.
 - f_equal;pose proof(Nat.div_mod output columns ltac:(lia));nia.
 - unfold warp_row_width;pose proof(Nat.pow_nonzero 2(warp_row_levels kernel)ltac:(lia));lia.
Qed.

Section Publication.
Variable kernel:warp_row_kernel.
Variable columns active packet:nat.
Notation groups:=(warp_row_width(warp_row_levels kernel)).
Hypothesis kernel_ok:warp_row_kernel_ok kernel=true.
Hypothesis columns_positive:0<columns.
Hypothesis packet_positive:0<packet.
Hypothesis columns_packet_whole:columns mod(groups*packet)=0.

Lemma wrp_launch_groups_positive:0<groups.
Proof. unfold warp_row_width;pose proof(Nat.pow_nonzero 2(warp_row_levels kernel)ltac:(lia));lia. Qed.
Lemma wrp_launch_columns_whole:columns mod groups=0.
Proof.
 pose proof(wrp_columns_factor groups packet wrp_launch_groups_positive packet_positive columns columns_packet_whole)as Factor.
 replace columns with((packet*(columns/(groups*packet)))*groups)by nia.
 apply Nat.Div0.mod_mul.
Qed.
Theorem warp_row_packet_publication_matches:forall row lane state,lane<groups->
 warp_row_packet_log kernel columns packet(warp_row_publication kernel columns row lane state)=
 warp_row_packet_publication kernel columns packet row lane state.
Proof.
 intros row lane state Lane.
 unfold warp_row_packet_log,warp_row_publication,warp_row_packet_publication.
 rewrite(warp_row_packet_owned_permutation _ _ _ _ packet_positive Lane),!map_map.
 apply map_ext_in;intros column Member;cbn[fst snd].
 rewrite wrp_address_at;try reflexivity;try assumption;try exact wrp_launch_groups_positive.
 eapply(proj1(warp_row_owned_bound kernel columns wrp_launch_columns_whole lane column Lane Member)).
Qed.
Lemma warp_row_packet_log_roots:forall log,
 Forall(fun entry=>snd entry=warp_row_source_words kernel(fst entry/columns))log->
 Forall(fun entry=>snd entry=warp_row_source_words kernel(fst entry/columns))
  (warp_row_packet_log kernel columns packet log).
Proof.
 intros log Values;unfold warp_row_packet_log;apply Forall_map;apply Forall_forall.
 intros[output words]Member;rewrite Forall_forall in Values;specialize(Values(output,words)Member).
 cbn[fst snd]in Values|-*.
 rewrite wrp_address_row;try assumption;try exact wrp_launch_groups_positive.
Qed.
Theorem warp_row_packet_publication_order:forall state,
 warp_row_launch_reachable kernel columns active state->warp_row_launch_finished kernel active state->
 Permutation(map fst(warp_row_packet_log kernel columns packet(warp_row_write_log state)))(seq 0(active*columns)).
Proof.
 intros state Reach Finished.
 pose proof(warp_row_launch_publication_order kernel columns active kernel_ok wrp_launch_columns_whole state Reach Finished)as Order.
 unfold warp_row_packet_log;rewrite map_map.
 change(Permutation(map(fun entry=>wrp_address groups packet columns(fst entry))(warp_row_write_log state))(seq 0(active*columns))).
 rewrite <-(map_map fst(wrp_address groups packet columns)).
 eapply Permutation_trans.
 - apply Permutation_map;exact Order.
 - apply wrp_address_range_permutation;try assumption;exact wrp_launch_groups_positive.
Qed.
Theorem warp_row_complete_packet_launch_bytes:forall payload state,
 warp_row_launch_reachable kernel columns active state->warp_row_launch_finished kernel active state->
 (forall output,List.length(warp_row_source_payload kernel columns payload output)=4)->
 forall cells address,
 warp_fold_log_cells payload(warp_row_packet_log kernel columns packet(warp_row_write_log state))cells address=
 warp_fold_reference_cells(warp_row_source_payload kernel columns payload)(seq 0(active*columns))cells address.
Proof.
 intros payload state Reach Finished Length cells address.
 rewrite(warp_row_log_exact_payloads kernel columns payload(warp_row_packet_log kernel columns packet(warp_row_write_log state))).
 - apply warp_fold_reference_cells_permutation;[exact Length|apply warp_row_packet_publication_order;assumption].
 - apply warp_row_packet_log_roots.
   exact(proj2(proj2(proj2(proj2(warp_row_launch_reachable_valid kernel columns active kernel_ok wrp_launch_columns_whole state Reach))))).
Qed.

Variable warps grid:nat.
Hypothesis warps_positive:0<warps.
Hypothesis geometry:active<=warp_row_groups warps(warp_row_levels kernel)*grid.

(** Existence and every finite maximal physical execution have identical
    bytes under packet publication. No fairness, occupancy, or extra hardware
    property is introduced. *)
Theorem warp_row_packet_physical_bytes:forall payload,
 (forall output,List.length(warp_row_source_payload kernel columns payload output)=4)->
 (exists actions state,warp_row_physical_run kernel columns active warps grid actions(warp_row_launch_initial kernel)=Some state /\
  warp_row_launch_finished kernel active state /\forall cells address,
  warp_fold_log_cells payload(warp_row_packet_log kernel columns packet(warp_row_write_log state))cells address=
  warp_fold_reference_cells(warp_row_source_payload kernel columns payload)(seq 0(active*columns))cells address) /\
 (forall actions state,warp_row_physical_run kernel columns active warps grid actions(warp_row_launch_initial kernel)=Some state->
  (forall action next,warp_row_physical_step kernel columns active warps grid action state<>Some next)->
  warp_row_launch_finished kernel active state /\forall cells address,
  warp_fold_log_cells payload(warp_row_packet_log kernel columns packet(warp_row_write_log state))cells address=
  warp_fold_reference_cells(warp_row_source_payload kernel columns payload)(seq 0(active*columns))cells address).
Proof.
 intros payload Length.
 destruct(warp_row_physical_bytes kernel columns active kernel_ok wrp_launch_columns_whole warps grid warps_positive geometry payload Length)
  as[Exists Every];split.
 - destruct Exists as[actions[state[Run[Finished _]]]].
   exists actions,state;split;[exact Run|split;[exact Finished|]].
   apply warp_row_complete_packet_launch_bytes;try assumption.
   eapply warp_row_physical_run_reachable;[constructor|exact Run].
 - intros actions state Run Maximal;destruct(Every actions state Run Maximal)as[Finished _].
   split;[exact Finished|apply warp_row_complete_packet_launch_bytes;try assumption].
   eapply warp_row_physical_run_reachable;[constructor|exact Run].
Qed.
End Publication.
