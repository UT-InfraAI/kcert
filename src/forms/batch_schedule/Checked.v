(** * Propose and check a finite scheduling script without intermediate intake.
    Each position names the first instruction of an adjacent pair in the
    current body. The common prefix selects a possibly nested loop body. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations StaticTypes.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import execution.IterationControl rewrite.BatchScheduling memory.StoreSchedulingCheck memory.LoadSchedulingCheck.
From Kcert.Forms.store_schedule Require Import Rewrite.
From Kcert.Forms.load_schedule Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Inductive scheduling_move := StoreSink | LoadHoist | ReadonlySwap.
Definition decode_scheduling_move name :=
  if String.eqb name "store-sink" then Some StoreSink else
  if String.eqb name "load-hoist" then Some LoadHoist else
  if String.eqb name "readonly-swap" then Some ReadonlySwap else None.
Fixpoint decode_scheduling_script positions names : option (list (scheduling_move*nat)) :=
  match positions,names with
  | [],[]=>Some []
  | position::rest,name::more=>
      if Z.leb 0 position then match decode_scheduling_move name,decode_scheduling_script rest more with
        | Some mode,Some tail=>Some ((mode,Z.to_nat position)::tail) | _,_=>None end else None
  | _,_=>None end.
Definition scheduling_move_rewrite mode path source :=
  let parameters:={|parameter_sites:=path;parameter_integers:=[];parameter_strings:=[]|} in
  match mode with StoreSink=>store_rewrite_source parameters source
  | LoadHoist=>load_rewrite_source parameters source | ReadonlySwap=>sequence_rewrite_source parameters source end.
Definition scheduling_move_check mode parameters schema path first second := match mode with
  | StoreSink=>store_scheduling_path_check parameters schema path first second
  | LoadHoist=>readonly_scheduling_path_check true path first second
  | ReadonlySwap=>readonly_scheduling_path_check false path first second end.
Lemma scheduling_move_check_sound : forall mode parameters schema path first second,
  scheduling_move_check mode parameters schema path first second=true ->
  forall iw cfg values entries,input_contract_valid iw cfg (map snd parameters) schema values entries ->
  regions_batch_scheduled (parameter_environment parameters values) first second.
Proof.
  intros mode parameters schema path first second H iw cfg values entries Hcontract;destruct mode.
  - apply BatchScheduledStore;eapply store_scheduling_path_check_sound;eassumption.
  - apply BatchScheduledReadonly;eapply readonly_scheduling_path_check_sound;exact H.
  - apply BatchScheduledReadonly;eapply readonly_scheduling_path_check_sound;exact H.
Qed.
(** The model proposer changes only the selected adjacent pair. Final
    decoding and correspondence bind this proposal to the emitted MLIR. *)
Fixpoint rewrite_scheduling_model path (body:structured_region) {struct body} : option structured_region :=
  match path,body with
  | [0%nat],RegionDo first (RegionDo second tail)=>Some (RegionDo second (RegionDo first tail))
  | 0%nat::position::rest,RegionDo (ForInstruction lower upper step induction arguments initial results types local) following=>
      match rewrite_scheduling_model (position::rest) local with Some next=>
        Some (RegionDo (ForInstruction lower upper step induction arguments initial results types next) following)
      | None=>None end
  | S position::rest,RegionDo instruction following=>
      match rewrite_scheduling_model (position::rest) following with Some next=>Some (RegionDo instruction next) | None=>None end
  | _,_=>None end.
Fixpoint run_scheduling_script parameters schema prefix moves source body : option (normalized_module*structured_region) :=
  match moves with
  | []=>Some (source,body)
  | (mode,position)::rest=>
      let path:=prefix++[position] in
      match scheduling_move_rewrite mode path source,rewrite_scheduling_model path body with
      | Some next,Some next_body=>
          if scheduling_move_check mode parameters schema path body next_body then
            run_scheduling_script parameters schema prefix rest next next_body else None
      | _,_=>None end end.
Theorem run_scheduling_script_sound : forall moves parameters schema prefix source body next final_body,
  run_scheduling_script parameters schema prefix moves source body=Some (next,final_body) ->
  forall iw cfg values entries,input_contract_valid iw cfg (map snd parameters) schema values entries ->
  regions_batch_scheduled (parameter_environment parameters values) body final_body.
Proof.
  induction moves as [|[mode position] rest IH];intros parameters schema prefix source body next final_body Escript iw cfg values entries Hcontract.
  - cbn [run_scheduling_script] in Escript;inversion Escript;subst final_body;apply BatchScheduledIdentity.
  - cbn [run_scheduling_script] in Escript.
    destruct (scheduling_move_rewrite mode (prefix++[position]) source) as [middle|] eqn:Emiddle;[|discriminate].
    destruct (rewrite_scheduling_model (prefix++[position]) body) as [next_body|] eqn:Ebody;[|discriminate].
    destruct (scheduling_move_check mode parameters schema (prefix++[position]) body next_body) eqn:Hmove;[|discriminate].
    eapply BatchScheduledTrans;[eapply scheduling_move_check_sound;eassumption|eapply IH;eassumption].
Qed.
