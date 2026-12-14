(** * The warp programs of the warp rows (#1701)
    The same code as the deleted legacy row printers (emit/WarpRowPrinter.v,
    emit/WarpRowPacketPrinter.v and the LayerNorm and gathered rows), as
    warp program items: the oriented exchange levels and the packet softmax
    row. A builder has no theorem; the symbolic check decides if a program
    is emitted. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  NormalizedTernaryDot NormalizedVector NormalizedFloating FloatingConversions WarpProgram.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldNormalized.
From Kcert.Analyses.warprow Require Import WarpRowSingleFold WarpRowSingleCheck WarpRowSingleNormalized WarpRowPacketFold WarpRowPacketCheck
  WarpRowPacketNormalized WarpRowTail WarpRowSingleTail WarpRowLayerNormPlan WarpRowLayerNormNormalized WarpRowLayerNormShiftedTail WarpRowLayerNormShiftedPlan
  WarpRowLayerNormShiftedNormalized WarpRowLayerNormGatherPlan WarpRowLayerNormGatherNormalized WarpRowLayerNormGatherFold
  WarpRowLayerNormGatherElement WarpRowLayerNormGatherFinish WarpRowGatherFold WarpRowGatherPlan WarpRowGatherNormalized.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.warprow Require Import WarpRowNative.
From Kcert.Analyses.warprow Require Import WarpRowTailRun WarpRowCheck WarpRowNormalized.
From Kcert.Spec.ir Require Import StaticTypes.
From Kcert.Spec.machine Require Import VectorTransport.
From Kcert.Analyses.integer Require Import NormalizedI32Subgroup.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram WarpBuild.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.

Definition rb_i1 := NormalizedInteger 1 Signless.
Definition rb_select result condition yes no := wb_do (wp_primitive "arith.select" [(condition,rb_i1);(yes,wb_f32);(no,wb_f32)] [(result,wb_f32)] [] 0).
Definition rb_cmpf predicate result left right := wb_do (wp_primitive "arith.cmpf" [(left,wb_f32);(right,wb_f32)] [(result,rb_i1)]
  [("predicate",FloatingAttribute (FloatingPredicate predicate))] 0).

(** One oriented level, with 14 fresh names from [fresh]: both members of a pair evaluate [op(node[j],node[j+h])]. *)
Definition rb_level (maximum:bool) fresh lane zero delta current value : list wb_step :=
  let bits:=fresh in let answer:=fresh+1 in let other:=fresh+2 in let offset:=fresh+3 in let masked:=fresh+4 in
  let high:=fresh+5 in let left:=fresh+6 in let right:=fresh+7 in let greater:=fresh+8 in let unordered:=fresh+9 in let ordered:=fresh+10 in
  [WbItem (wb_bitcast current wb_f32 bits wp_i32);WbExchange {|wpx_result:=answer;wpx_word:=bits;wpx_delta:=delta|};
   WbItem (wb_bitcast answer wp_i32 other wb_f32);WbItem (wb_index_constant offset (Z.of_nat delta));
   WbItem (wsg_index "arith.andi" masked lane offset);WbItem (wsg_compare Ne high masked zero);
   WbItem (rb_select left high other current);WbItem (rb_select right high current other)]++
  map WbItem (if maximum then [rb_cmpf FloatOrderedGreater greater right left;rb_cmpf FloatUnordered unordered right right;
      rb_select ordered greater right left;rb_select value unordered right ordered]
    else [wb_float "arith.addf" value left right]).
Fixpoint rb_levels maximum fresh lane zero levels level (remaining:nat) current (root:nat) : list wb_step := match remaining with
  | O=>[]
  | S rest=>let value:=match rest with O=>root | _=>fresh+11 end in
    rb_level maximum fresh lane zero (warp_row_offset levels level) current value++rb_levels maximum (fresh+16) lane zero levels (S level) rest value root end.

Definition rb_renamed f operations := map (fun operation=>wb_do (wrs_rename f operation)) operations.

(** Check the actual renamed scalar operations before grouping them: a wide
    transport stands for the four scalar accesses it replaces. Moved from the
    deleted emit/WarpRowPacketPrinter.v (#1701). *)
Definition wrp_packet_memory_checkb transport scalar_indices operations:=
 list_equalb dot_primitive_eqb(map subgroup_primitive_shape operations)
  (map subgroup_primitive_shape(map(fun pair=>normalized_vector_print_lane_operation transport(fst pair)(snd pair))
    (combine scalar_indices(four_lanes(normalized_vector_lanes transport))))).

(** ** The packet softmax row of the deleted [wrp_native_body_using] *)
(** [printable] is the legacy fallback: a step whose wide transport the target cannot print stays scalar. *)
Definition rb_packet_program (printable:normalized_vector_transport->bool) source (native:wrp_native_plan) : option warp_program :=
  let recipe:=wpn_recipe native in let mapped:=wpr_mapped recipe in let outer:=wsm_outer_view mapped in
  let main:=wpr_main recipe in let plan:=wpr_plan recipe in let first:=wpp_first plan in
  let levels:=wpp_levels plan in let width:=warp_row_width levels in
  let packet:=wpp_packet plan in
  let steps:=Z.to_nat (wpr_count recipe)*packet in
  let owned:=Z.to_nat (wpr_columns recipe)/width in
  let s1:=wpp_shared1 plan in
  let c1:=wrp_renderer_component1 recipe in let c2:=wrp_renderer_component2 recipe in
  let head:=wpp_head plan in
  let sum_size:=width-1 in
  let after:=wsm_after mapped in
  let finish:=firstn (List.length (wpp_finish plan)) (skipn sum_size after) in
  let element:=skipn (sum_size+List.length (wpp_finish plan)) after in
  let rest:=firstn (List.length (wpp_rest plan)) (skipn 4 element) in
  let store:=last after (wfm_fold_yield outer) in
  let bound:=wrp_renderer_bound recipe in
  let fresh:=wrs_fresh bound in
  let lane:=fun k=>fresh (6*steps+k mod packet) 0 in
  let kconst:=fun k=>fresh (4*steps+k) 0 in
  let column_id:=fun k=>fresh (7*steps+k) 0 in
  let column_offset:=fun k=>fresh (8*steps+k) 0 in
  let kept:=fun k=>fresh (3*steps+k) (wc_value (c1 k)) in
  let kept_index:=fun k=>fresh (3*steps+k) (wc_index (c1 k)) in
  let seed1:=nth 0 (wf_initial first) 0 in
  let result1:=nth 0 (wf_results first) 0 in let result2:=nth 0 (wf_results main) 0 in
  let seed2:=nth 0 (wf_initial main) 0 in
  let fold1_ids:=fun k=>[ws_offset s1;ws_step_base s1;wc_index (c1 k);wc_value (c1 k);wc_first (c1 k);wc_second (c1 k);wc_third (c1 k);wc_result (c1 k)] in
  let step1:=fun k id=>if Nat.eqb id (ws_induction s1) then kconst k
    else if Nat.eqb id (wc_carry (c1 k)) then (match k with O=>seed1 | S previous=>fresh previous (wc_result (c1 previous)) end)
    else if Nat.eqb id (wc_column (c1 k)) then lane k
    else if wf_inb id (fold1_ids k) then fresh k id else id in
  let step2:=fun k id=>if Nat.eqb id (wc_value (c2 k)) then kept k
    else if Nat.eqb id (wc_carry (c2 k)) then (match k with O=>seed2 | S previous=>fresh (steps+previous) (wc_result (c2 previous)) end)
    else if Nat.eqb id (wc_result (c2 k)) then (if Nat.eqb (S k) steps then result2 else fresh (steps+k) id)
    else if Nat.eqb id (wc_first (c2 k)) || Nat.eqb id (wc_second (c2 k)) then fresh (steps+k) id else id in
  let step3:=wrp_renderer_element_rename recipe in
  let fold1_loads:=wrp_renderer_fold1_loads recipe in
  let fold1_steps:=fun k=>firstn 4 (skipn (4+6*(k mod packet)) (wfm_fold_body outer)) in
  let fold2_code:=fun k=>firstn 3 (skipn (4+5*(k mod packet)) (wsm_fold_body mapped)) in
  let scalar_load:=fun k=>rb_renamed (step1 k) (fold1_loads k) in
  (* The loads stay scalar: emit/NormalizedPrinter.v prints a value [scf.if] only when its regions are read-only
     primitives, which excludes a wide transport. *)
  let load_items:=flat_map scalar_load (seq 0 steps) in
  let rest_items:=fun k=>wsg_index "arith.muli" (column_offset k) (kconst k) (ws_pitch s1)::
    wsg_index "arith.addi" (column_id k) (column_offset k) (lane k)::rb_renamed (step3 k) rest in
  let scalar_element:=fun k=>rest_items k++rb_renamed (step3 k) [store] in
  let packet_element:=fun step=>let k:=step*4 in let transport:=wrp_renderer_store_transport recipe step in
    if printable transport && wrp_packet_memory_checkb transport (map (fun l=>kept_index (k+l)) (seq 0 4)) (map (fun l=>wrs_rename (step3 (k+l)) store) (seq 0 4))
    then flat_map (fun l=>rest_items (k+l)) (seq 0 4)++[WpVector transport]
    else flat_map (fun l=>scalar_element (k+l)) (seq 0 4) in
  let element_items:=if Nat.eqb packet 4 then flat_map packet_element (seq 0 (Z.to_nat (wpr_count recipe))) else flat_map scalar_element (seq 0 owned) in
  let block:=32*wpn_warps native in
  (* names of the head: after every slot of the renderer *)
  let top:=fresh (12*steps+2) 0 in
  let cwidth:=top in let crows:=top+1 in let zero:=top+2 in let bid:=top+3 in let tid:=top+4 in let group:=top+5 in
  let rlane:=top+6 in let cpacket:=top+7 in let packetbase:=top+8 in let blockbase:=top+9 in let active:=top+10 in
  let exchanges:=top+16 in
  let f32s:=fun ids=>map (fun id=>(id,wb_f32)) ids in let indices:=fun ids=>map (fun id=>(id,NormalizedIndex)) ids in
  Some (wb_program source (map WbItem (map wb_do (wfm_root outer)++
    [wb_index_constant cwidth (Z.of_nat width);wb_index_constant crows (Z.of_nat (block/width));wb_index_constant zero 0;
     wsg_query "gpu.block_id" bid;wsg_query "gpu.thread_id" tid;
     wsg_index "arith.divui" group tid cwidth;wsg_index "arith.remui" rlane tid cwidth;
     wb_index_constant cpacket (Z.of_nat packet);wsg_index "arith.muli" packetbase rlane cpacket]++
    map (fun l=>wsg_index "arith.addi" (lane l) packetbase (wc_column (c1 l))) (seq 0 packet)++
    [wsg_index "arith.muli" blockbase bid crows;wsg_index "arith.addi" (wf_row main) blockbase group;
     wsg_compare ULt active (wf_row main) (wf_rows main)]++
    map wb_do (wfm_row_prefix outer)++
    map (fun k=>wb_index_constant (kconst k) (Z.of_nat (k/packet))) (seq 0 steps)++
    [wb_if active (f32s (result1::map kept (seq 0 steps))++indices (map kept_index (seq 0 steps)))
      (load_items++flat_map (fun k=>rb_renamed (step1 k) (fold1_steps k)) (seq 0 steps))
      (f32s (fresh (steps-1) (wc_result (c1 (steps-1)))::map (fun k=>fresh k (wc_value (c1 k))) (seq 0 steps))++
       indices (map (fun k=>fresh k (wc_index (c1 k))) (seq 0 steps)))
      [] (f32s (repeat seed1 (S steps))++indices (repeat zero steps))])++
    rb_levels true exchanges rlane zero levels 0 levels result1 (wpp_max_root plan)++
    map WbItem (flat_map (fun k=>rb_renamed (step2 k) (fold2_code k)) (seq 0 steps))++
    rb_levels false (exchanges+16*levels) rlane zero levels 0 levels result2 (wpp_sum_root plan)++
    map WbItem (map wb_do finish++[wb_if active [] element_items [] [] []]))).

(** ** The gathered softmax row of the [wrgb] plan (its printer is deleted): the packet row with gathered loads and no wide transport *)
Definition rb_gather_program source (native:wrgb_native_plan) : option warp_program :=
  let recipe:=wrgb_recipe native in let mapped:=wrgn_mapped recipe in let outer:=wsm_outer_view mapped in
  let main:=wrgn_main recipe in let plan:=wrgn_plan recipe in let first:=wrgp_first plan in
  let levels:=wrgp_levels plan in let width:=warp_row_width levels in
  let packet:=wrgp_packet plan in
  let steps:=Z.to_nat (wrgn_count recipe)*packet in
  let owned:=Z.to_nat (wrgn_columns recipe)/width in
  let s1:=wrgp_shared1 plan in
  let c1:=wrgb_renderer_component1 recipe in let c2:=wrgb_renderer_component2 recipe in
  let head:=wrgp_head plan in let size:=List.length (gh_code head) in
  let sum_size:=width-1 in
  let after:=wsm_after mapped in
  let finish:=firstn (List.length (wrgp_finish plan)) (skipn sum_size after) in
  let element:=skipn (sum_size+List.length (wrgp_finish plan)) after in
  let rest:=firstn (List.length (wrgp_rest plan)) (skipn (2+size) element) in
  let store:=last after (wfm_fold_yield outer) in
  let bound:=wrgb_renderer_bound recipe in
  let fresh:=wrs_fresh bound in
  let lane:=fun k=>fresh (6*steps+k mod packet) 0 in
  let kconst:=fun k=>fresh (4*steps+k) 0 in
  let column_id:=fun k=>fresh (7*steps+k) 0 in
  let column_offset:=fun k=>fresh (8*steps+k) 0 in
  let kept:=fun k=>fresh (3*steps+k) (wc_value (c1 k)) in
  let kept_index:=fun k=>fresh (3*steps+k) (wc_index (c1 k)) in
  let seed1:=nth 0 (wf_initial first) 0 in
  let result1:=nth 0 (wf_results first) 0 in let result2:=nth 0 (wf_results main) 0 in
  let seed2:=nth 0 (wf_initial main) 0 in
  let fold1_ids:=fun k=>[ws_offset s1;ws_step_base s1;wc_index (c1 k);wc_value (c1 k);wc_first (c1 k);wc_second (c1 k);wc_third (c1 k);wc_result (c1 k)]++runtime_prefix_result_ids (wrg_code (wrgp_codes1 plan) (c1 k)) in
  let step1:=fun k id=>if Nat.eqb id (ws_induction s1) then kconst k
    else if Nat.eqb id (wc_carry (c1 k)) then (match k with O=>seed1 | S previous=>fresh previous (wc_result (c1 previous)) end)
    else if Nat.eqb id (wc_column (c1 k)) then lane k
    else if wf_inb id (fold1_ids k) then fresh k id else id in
  let step2:=fun k id=>if Nat.eqb id (wc_value (c2 k)) then kept k
    else if Nat.eqb id (wc_carry (c2 k)) then (match k with O=>seed2 | S previous=>fresh (steps+previous) (wc_result (c2 previous)) end)
    else if Nat.eqb id (wc_result (c2 k)) then (if Nat.eqb (S k) steps then result2 else fresh (steps+k) id)
    else if Nat.eqb id (wc_first (c2 k)) || Nat.eqb id (wc_second (c2 k)) then fresh (steps+k) id else id in
  let step3:=wrgb_renderer_element_rename recipe in
  let fold1_loads:=fun k=>firstn 2 (wfm_fold_body outer)++firstn (1+size) (skipn (2+(5+size)*(k mod packet)) (wfm_fold_body outer)) in
  let fold1_steps:=fun k=>firstn 4 (skipn (3+size+(5+size)*(k mod packet)) (wfm_fold_body outer)) in
  let fold2_code:=fun k=>firstn 3 (skipn (3+size+(4+size)*(k mod packet)) (wsm_fold_body mapped)) in
  let scalar_load:=fun k=>rb_renamed (step1 k) (fold1_loads k) in
  let load_items:=flat_map scalar_load (seq 0 steps) in
  let rest_items:=fun k=>wsg_index "arith.muli" (column_offset k) (kconst k) (ws_pitch s1)::
    wsg_index "arith.addi" (column_id k) (column_offset k) (lane k)::rb_renamed (step3 k) rest in
  let scalar_element:=fun k=>rest_items k++rb_renamed (step3 k) [store] in
  let element_items:=flat_map scalar_element (seq 0 owned) in
  let block:=32*wrgb_warps native in
  (* names of the head: after every slot of the renderer *)
  let top:=fresh (12*steps+2) 0 in
  let cwidth:=top in let crows:=top+1 in let zero:=top+2 in let bid:=top+3 in let tid:=top+4 in let group:=top+5 in
  let rlane:=top+6 in let cpacket:=top+7 in let packetbase:=top+8 in let blockbase:=top+9 in let active:=top+10 in
  let exchanges:=top+16 in
  let f32s:=fun ids=>map (fun id=>(id,wb_f32)) ids in let indices:=fun ids=>map (fun id=>(id,NormalizedIndex)) ids in
  Some (wb_program source (map WbItem (map wb_do (wfm_root outer)++
    [wb_index_constant cwidth (Z.of_nat width);wb_index_constant crows (Z.of_nat (block/width));wb_index_constant zero 0;
     wsg_query "gpu.block_id" bid;wsg_query "gpu.thread_id" tid;
     wsg_index "arith.divui" group tid cwidth;wsg_index "arith.remui" rlane tid cwidth;
     wb_index_constant cpacket (Z.of_nat packet);wsg_index "arith.muli" packetbase rlane cpacket]++
    map (fun l=>wsg_index "arith.addi" (lane l) packetbase (wc_column (c1 l))) (seq 0 packet)++
    [wsg_index "arith.muli" blockbase bid crows;wsg_index "arith.addi" (wf_row main) blockbase group;
     wsg_compare ULt active (wf_row main) (wf_rows main)]++
    map wb_do (wfm_row_prefix outer)++
    map (fun k=>wb_index_constant (kconst k) (Z.of_nat (k/packet))) (seq 0 steps)++
    [wb_if active (f32s (result1::map kept (seq 0 steps))++indices (map kept_index (seq 0 steps)))
      (load_items++flat_map (fun k=>rb_renamed (step1 k) (fold1_steps k)) (seq 0 steps))
      (f32s (fresh (steps-1) (wc_result (c1 (steps-1)))::map (fun k=>fresh k (wc_value (c1 k))) (seq 0 steps))++
       indices (map (fun k=>fresh k (wc_index (c1 k))) (seq 0 steps)))
      [] (f32s (repeat seed1 (S steps))++indices (repeat zero steps))])++
    rb_levels true exchanges rlane zero levels 0 levels result1 (wrgp_max_root plan)++
    map WbItem (flat_map (fun k=>rb_renamed (step2 k) (fold2_code k)) (seq 0 steps))++
    rb_levels false (exchanges+16*levels) rlane zero levels 0 levels result2 (wrgp_sum_root plan)++
    map WbItem (map wb_do finish++[wb_if active [] element_items [] [] []]))).

(** ** The plain softmax row of the deleted [wr_native_body]
    The legacy text's two loops are unrolled: the fold over the [wrr_count] steps carries the lane's maximum and sum
    components, and the owned loop stores the lane's [wrr_columns/width] columns. A capture of the column is the
    legacy [base + lane*scale]. *)
Definition rb_wr_program source (native:wr_native_plan) : option warp_program :=
  let recipe:=wrn_recipe native in let mapped:=wrr_mapped recipe in let syntax:=wrr_syntax recipe in let plan:=wrr_plan recipe in
  let levels:=wrp_levels plan in let width:=warp_row_width levels in
  let captures:=wrp_captures plan in
  let root:=filter (fun operation=>match primitive_results operation with
    | [(id,_)]=>negb (wf_inb id (map fst captures)) | _=>true end) (wfm_root mapped) in
  let body:=firstn (wrp_shared plan) (wfm_fold_body mapped)++firstn (wrp_size plan) (skipn (wrp_shared plan) (wfm_fold_body mapped)) in
  let after:=wfm_after mapped in
  let stats_size:=4*(width-1)+3*width+(width-1) in
  let term:=firstn 3 (skipn (4*(width-1)) after) in
  let finish:=firstn (List.length (wrp_finish plan)) (skipn stats_size after) in
  let element:=removelast (skipn (stats_size+List.length (wrp_finish plan)) after) in
  let store:=last after (wfm_fold_yield mapped) in
  let arg0:=nth 0 (wf_arguments syntax) 0 in let argw:=nth width (wf_arguments syntax) 0 in
  let seed0:=nth 0 (wf_initial syntax) 0 in let seedw:=nth width (wf_initial syntax) 0 in
  let yield0:=nth 0 (wf_yields syntax) 0 in let yieldw:=nth width (wf_yields syntax) 0 in
  let result0:=nth 0 (wf_results syntax) 0 in let resultw:=nth width (wf_results syntax) 0 in
  let term_root:=wrt_term (nth 0 (wrp_terms plan) wr_default_term) in
  let count:=Z.to_nat (wrr_count recipe) in let owned:=Z.to_nat (wrr_columns recipe)/width in
  let syntax_ids:=[wf_zero syntax;wf_one syntax;wf_rows syntax;wf_row syntax;wf_columns syntax;wf_column syntax;wf_count syntax;
    wf_induction syntax]++wf_arguments syntax++wf_initial syntax++wf_results syntax++wf_yields syntax in
  let bound:=Nat.max 8 (S (fold_right Nat.max 0 (flat_map wrs_primitive_ids (wfm_root mapped++wfm_row_prefix mapped++wfm_fold_body mapped++after)++
    map fst (decoded_function_parameters (wrr_decoded recipe))++syntax_ids))) in
  let fresh:=wrs_fresh bound in
  let defined:=fun operations=>flat_map (fun operation=>map fst (primitive_results operation)) operations in
  let body_ids:=defined body in let element_ids:=defined (element++[store]) in
  let kconst:=fun k=>fresh (count+k) 0 in
  let rec_carry:=fix carry (k:nat) (seed:nat) (yield:nat) {struct k} : nat :=
    match k with O=>seed | S previous=>
      let rename_previous:=fun id=>if Nat.eqb id (wf_induction syntax) then kconst previous
        else if wf_inb id body_ids then fresh previous id
        else if Nat.eqb id arg0 then carry previous seed0 yield0
        else if Nat.eqb id argw then carry previous seedw yieldw else id in
      rename_previous yield end in
  let step:=fun k id=>if Nat.eqb id (wf_induction syntax) then kconst k
    else if wf_inb id body_ids then fresh k id
    else if Nat.eqb id arg0 then rec_carry k seed0 yield0
    else if Nat.eqb id argw then rec_carry k seedw yieldw else id in
  let jconst:=fun j=>fresh (2*count+owned+j) 0 in let scaled:=fun j=>fresh (2*count+owned+j) 1 in
  let column:=fun j=>fresh (2*count+j) (wf_column syntax) in
  let place:=fun j id=>if Nat.eqb id (wf_column syntax) then column j else if wf_inb id element_ids then fresh (2*count+j) id else id in
  let top:=fresh (2*count+2*owned+1) 0 in
  let cwidth:=top in let crows:=top+1 in let zero:=top+2 in let bid:=top+3 in let tid:=top+4 in let group:=top+5 in
  let lane:=top+6 in let blockbase:=top+7 in let active:=top+8 in
  let exchanges:=top+16 in let capture_base:=exchanges+32*levels in
  let capture_items:=fix items (index:nat) (rest:list (nat*Z)) {struct rest} : option (list wp_item) := match rest with
    | []=>Some []
    | (name,scale)::others=>match wf_root_index_value (wf_root syntax) name,items (S index) others with
      | Some base,Some tail=>let slot:=capture_base+3*index in
        Some ([wb_index_constant slot scale;wsg_index "arith.muli" (slot+1) lane slot;wb_index_constant (slot+2) base;
          wsg_index "arith.addi" name (slot+2) (slot+1)]++tail)
      | _,_=>None end end in
  let f32s:=fun ids=>map (fun id=>(id,wb_f32)) ids in
  let block:=32*wrn_warps native in
  match capture_items 0 captures with
  | None=>None
  | Some capture_code=>Some (wb_program source (map WbItem (map wb_do root++
    [wb_index_constant cwidth (Z.of_nat width);wb_index_constant crows (Z.of_nat (block/width));wb_index_constant zero 0;
     wsg_query "gpu.block_id" bid;wsg_query "gpu.thread_id" tid;
     wsg_index "arith.divui" group tid cwidth;wsg_index "arith.remui" lane tid cwidth;
     wsg_index "arith.muli" blockbase bid crows;wsg_index "arith.addi" (wf_row syntax) blockbase group;
     wsg_compare ULt active (wf_row syntax) (wf_rows syntax)]++
    map wb_do (wfm_row_prefix mapped)++capture_code++
    map (fun k=>wb_index_constant (kconst k) (Z.of_nat k)) (seq 0 count)++
    [wb_if active (f32s [result0;resultw]) (flat_map (fun k=>rb_renamed (step k) body) (seq 0 count))
      (f32s [rec_carry count seed0 yield0;rec_carry count seedw yieldw]) [] (f32s [seed0;seedw])])++
    rb_levels true exchanges lane zero levels 0 levels result0 (wrp_max_root plan)++
    map WbItem (map wb_do term)++
    rb_levels false (exchanges+16*levels) lane zero levels 0 levels term_root (wrp_sum_root plan)++
    map WbItem (map wb_do finish++[wb_if active [] (flat_map (fun j=>[wb_index_constant (jconst j) (Z.of_nat j);
        wsg_index "arith.muli" (scaled j) (jconst j) cwidth;wsg_index "arith.addi" (column j) (scaled j) lane]++
        rb_renamed (place j) (element++[store])) (seq 0 owned)) [] [] []])))
  end.

(** ** The LayerNorm rows of emit/WarpRowLayerNorm{,Shifted,Gather}Printer.v
    The three printers differ only in their parts; [rb_layernorm] prints the shared shape. *)
Record rb_norm := {
  rbn_root:list normalized_primitive; rbn_row_prefix:list normalized_primitive; rbn_steps:nat; rbn_owned:nat; rbn_levels:nat; rbn_block:nat;
  rbn_fresh:nat->nat->nat; rbn_lane:nat; rbn_row:nat; rbn_rows:nat; rbn_pitch:nat;
  rbn_step1:nat->nat->nat; rbn_step2:nat->nat->nat; rbn_step3:nat->nat->nat;
  rbn_loads:list normalized_primitive; rbn_fold1:list normalized_primitive; rbn_fold2:list normalized_primitive;
  rbn_mean:list normalized_primitive; rbn_finish:list normalized_primitive; rbn_rest:list normalized_primitive; rbn_store:normalized_primitive;
  rbn_seed1:nat; rbn_result1:nat; rbn_result2:nat; rbn_value:nat; rbn_index:nat; rbn_carry:nat;
  rbn_rawsum:nat; rbn_sum:nat;
  (* shifted rows: the anchor code and its kept value and index, before and after the guard *)
  rbn_anchor:list normalized_primitive; rbn_anchored:option (nat*nat*nat*nat) }.
Definition rb_layernorm source (n:rb_norm) : warp_program :=
  let steps:=rbn_steps n in let fresh:=rbn_fresh n in let levels:=rbn_levels n in let width:=warp_row_width levels in
  let kconst:=fun k=>fresh (4*steps+k) 0 in
  let kept:=fun k=>fresh (3*steps+k) (rbn_value n) in
  let kept_index:=fun k=>fresh (3*steps+k) (rbn_index n) in
  let top:=fresh (12*steps+2) 0 in
  let cwidth:=top in let crows:=top+1 in let zero:=top+2 in let bid:=top+3 in let tid:=top+4 in let group:=top+5 in
  let rlane:=top+6 in let blockbase:=top+7 in let active:=top+8 in let exchanges:=top+16 in
  let f32s:=fun ids=>map (fun id=>(id,wb_f32)) ids in let indices:=fun ids=>map (fun id=>(id,NormalizedIndex)) ids in
  let anchor_results:=match rbn_anchored n with Some (value,index,_,_)=>([value],[index]) | None=>([],[]) end in
  let anchor_yields:=match rbn_anchored n with Some (_,_,value,index)=>([value],[index]) | None=>([],[]) end in
  let anchor_defaults:=match rbn_anchored n with Some _=>([rbn_seed1 n],[zero]) | None=>([],[]) end in
  (* the owned column [k*pitch+lane]; the legacy text subtracts the row base from the kept index instead *)
  let element:=fun k=>wsg_index "arith.muli" (fresh (8*steps+k) 0) (kconst k) (rbn_pitch n)::
    wsg_index "arith.addi" (fresh (5*steps+k) 0) (fresh (8*steps+k) 0) (rbn_lane n)::
    rb_renamed (rbn_step3 n k) (rbn_rest n++[rbn_store n]) in
  wb_program source (map WbItem (map wb_do (rbn_root n)++
    [wb_index_constant cwidth (Z.of_nat width);wb_index_constant crows (Z.of_nat (rbn_block n/width));wb_index_constant zero 0;
     wsg_query "gpu.block_id" bid;wsg_query "gpu.thread_id" tid;
     wsg_index "arith.divui" group tid cwidth;wsg_index "arith.remui" rlane tid cwidth;
     wsg_index "arith.addi" (rbn_lane n) rlane zero;
     wsg_index "arith.muli" blockbase bid crows;wsg_index "arith.addi" (rbn_row n) blockbase group;
     wsg_compare ULt active (rbn_row n) (rbn_rows n)]++
    map wb_do (rbn_row_prefix n)++
    map (fun k=>wb_index_constant (kconst k) (Z.of_nat k)) (seq 0 steps)++
    [wb_if active (f32s (rbn_result1 n::fst anchor_results++map kept (seq 0 steps))++indices (snd anchor_results++map kept_index (seq 0 steps)))
      (map wb_do (rbn_anchor n)++flat_map (fun k=>rb_renamed (rbn_step1 n k) (rbn_loads n)) (seq 0 steps)++
       flat_map (fun k=>rb_renamed (rbn_step1 n k) (rbn_fold1 n)) (seq 0 steps))
      (f32s (fresh (steps-1) (rbn_carry n)::fst anchor_yields++map (fun k=>fresh k (rbn_value n)) (seq 0 steps))++
       indices (snd anchor_yields++map (fun k=>fresh k (rbn_index n)) (seq 0 steps)))
      [] (f32s (repeat (rbn_seed1 n) (S steps)++fst anchor_defaults)++indices (snd anchor_defaults++repeat zero steps))])++
    rb_levels false exchanges rlane zero levels 0 levels (rbn_result1 n) (rbn_rawsum n)++
    map WbItem (map wb_do (rbn_mean n)++flat_map (fun k=>rb_renamed (rbn_step2 n k) (rbn_fold2 n)) (seq 0 steps))++
    rb_levels false (exchanges+16*levels) rlane zero levels 0 levels (rbn_result2 n) (rbn_sum n)++
    map WbItem (map wb_do (rbn_finish n)++[wb_if active [] (flat_map element (seq 0 (rbn_owned n))) [] [] []])).

Definition rb_rlnb_program source (native:rlnb_native_plan) : warp_program :=
  let recipe:=rlnb_recipe native in let mapped:=rlnn_mapped recipe in let outer:=wsm_outer_view mapped in
  let main:=rlnn_main recipe in let plan:=rlnn_plan recipe in let first:=rlnp_first plan in
  let levels:=rlnp_levels plan in let width:=warp_row_width levels in
  let steps:=Z.to_nat (rlnn_count recipe) in
  let s1:=rlnp_shared1 plan in let c1:=nth 0 (rlnp_comps1 plan) wrs_default_component in
  let c2:=nth 0 (rlnp_comps2 plan) wrs_default_component in
  let head:=rlnp_head plan in let sum_size:=width-1 in let after:=wsm_after mapped in
  let element:=skipn (sum_size+List.length (rlnp_finish plan)) after in
  let all:=wfm_root outer++wfm_row_prefix outer++wfm_fold_body outer++wsm_mid mapped++wsm_fold_body mapped++after in
  let fresh:=wrs_fresh (rlnb_ids_bound recipe all) in
  let lane:=fresh (6*steps) 0 in
  let seed1:=nth 0 (wf_initial first) 0 in let seed2:=nth 0 (wf_initial main) 0 in
  let fold1_ids:=[ws_offset s1;ws_step_base s1;wc_index c1;wc_value c1;wc_result c1] in
  let rest_ids:=wh_index head::runtime_prefix_result_ids (rlnp_rest plan) in
  rb_layernorm source {|rbn_root:=wfm_root outer;rbn_row_prefix:=wfm_row_prefix outer;rbn_steps:=steps;
    rbn_owned:=Z.to_nat (rlnn_columns recipe)/width;rbn_levels:=levels;rbn_block:=32*rlnb_warps native;rbn_fresh:=fresh;rbn_lane:=lane;
    rbn_row:=wf_row main;rbn_rows:=wf_rows main;rbn_pitch:=ws_pitch s1;
    rbn_step1:=fun k id=>if Nat.eqb id (ws_induction s1) then fresh (4*steps+k) 0
      else if Nat.eqb id (wc_carry c1) then (match k with O=>seed1 | S previous=>fresh previous (wc_result c1) end)
      else if Nat.eqb id (wc_column c1) then lane else if wf_inb id fold1_ids then fresh k id else id;
    rbn_step2:=fun k id=>if Nat.eqb id (wc_value c2) then fresh (3*steps+k) (wc_value c1)
      else if Nat.eqb id (wc_carry c2) then (match k with O=>seed2 | S previous=>fresh (steps+previous) (wc_result c2) end)
      else if Nat.eqb id (wc_result c2) then (if Nat.eqb (S k) steps then nth 0 (wf_results main) 0 else fresh (steps+k) id)
      else if Nat.eqb id (wc_first c2) || Nat.eqb id (wc_second c2) then fresh (steps+k) id else id;
    rbn_step3:=fun k id=>if Nat.eqb id (wh_difference head) then fresh (steps+k) (wc_first c2)
      else if Nat.eqb id (wf_column main) then fresh (5*steps+k) 0
      else if Nat.eqb id (wh_index head) then fresh (3*steps+k) (wc_index c1)
      else if wf_inb id rest_ids then fresh (2*steps+k) id else id;
    rbn_loads:=firstn 2 (wfm_fold_body outer)++firstn 2 (skipn 2 (wfm_fold_body outer));
    rbn_fold1:=firstn 1 (skipn 4 (wfm_fold_body outer));rbn_fold2:=firstn 3 (skipn 4 (wsm_fold_body mapped));
    rbn_mean:=[last (wsm_mid mapped) (wfm_fold_yield outer)];rbn_finish:=firstn (List.length (rlnp_finish plan)) (skipn sum_size after);
    rbn_rest:=firstn (List.length (rlnp_rest plan)) (skipn 3 element);rbn_store:=last after (wfm_fold_yield outer);
    rbn_seed1:=seed1;rbn_result1:=nth 0 (wf_results first) 0;rbn_result2:=nth 0 (wf_results main) 0;
    rbn_value:=wc_value c1;rbn_index:=wc_index c1;rbn_carry:=wc_result c1;
    rbn_rawsum:=rlnp_rawsum_root plan;rbn_sum:=rlnp_sum_root plan;rbn_anchor:=[];rbn_anchored:=None|}.

Definition rb_rlnhb_program source (native:rlnhb_native_plan) : warp_program :=
  let recipe:=rlnhb_recipe native in let mapped:=rlnhn_mapped recipe in let outer:=wsm_outer_view mapped in
  let main:=rlnhn_main recipe in let shifted:=rlnhn_plan recipe in let plan:=rlnhp_base shifted in let first:=rlnp_first plan in
  let anchor:=rlnhp_anchor shifted in
  let levels:=rlnp_levels plan in let width:=warp_row_width levels in
  let steps:=Z.to_nat (rlnhn_count recipe) in
  let s1:=rlnp_shared1 plan in let c1:=nth 0 (rlnp_comps1 plan) wrs_default_component in
  let c2:=nth 0 (rlnp_comps2 plan) wrs_default_component in
  let head:=rlnp_head plan in let sum_size:=width-1 in let after:=wsm_after mapped in
  let element:=skipn (sum_size+List.length (rlnp_finish plan)) after in
  let all:=wfm_root outer++wfm_row_prefix outer++wfm_column_prefix outer++wfm_fold_body outer++wsm_mid mapped++wsm_fold_body mapped++after in
  let fresh:=wrs_fresh (rlnhb_ids_bound recipe all) in
  let lane:=fresh (6*steps) 0 in
  let anchor_local:=fun id=>fresh (6*steps+1) id in
  let anchor_map:=fun id=>if wf_inb id [rha_index anchor;rha_value anchor] then anchor_local id else id in
  let seed1:=nth 0 (wf_initial first) 0 in let seed2:=nth 0 (wf_initial main) 0 in
  let fold1_ids:=[ws_offset s1;ws_step_base s1;wc_index c1;wc_value c1;wc_first c1;wc_result c1] in
  let rest_ids:=wh_index head::runtime_prefix_result_ids (rlnp_rest plan) in
  rb_layernorm source {|rbn_root:=wfm_root outer;rbn_row_prefix:=wfm_row_prefix outer;rbn_steps:=steps;
    rbn_owned:=Z.to_nat (rlnhn_columns recipe)/width;rbn_levels:=levels;rbn_block:=32*rlnhb_warps native;rbn_fresh:=fresh;rbn_lane:=lane;
    rbn_row:=wf_row main;rbn_rows:=wf_rows main;rbn_pitch:=ws_pitch s1;
    rbn_step1:=fun k id=>if Nat.eqb id (rha_value anchor) then anchor_local id
      else if Nat.eqb id (ws_induction s1) then fresh (4*steps+k) 0
      else if Nat.eqb id (wc_carry c1) then (match k with O=>seed1 | S previous=>fresh previous (wc_result c1) end)
      else if Nat.eqb id (wc_column c1) then lane else if wf_inb id fold1_ids then fresh k id else id;
    rbn_step2:=fun k id=>if Nat.eqb id (wc_value c2) then fresh (3*steps+k) (wc_value c1)
      else if Nat.eqb id (wc_carry c2) then (match k with O=>seed2 | S previous=>fresh (steps+previous) (wc_result c2) end)
      else if Nat.eqb id (wc_result c2) then (if Nat.eqb (S k) steps then nth 0 (wf_results main) 0 else fresh (steps+k) id)
      else if Nat.eqb id (wc_first c2) || Nat.eqb id (wc_second c2) then fresh (steps+k) id else id;
    rbn_step3:=fun k id=>if Nat.eqb id (wh_difference head) then fresh (steps+k) (wc_first c2)
      else if Nat.eqb id (wf_column main) then fresh (5*steps+k) 0
      else if Nat.eqb id (wh_index head) then fresh (3*steps+k) (wc_index c1)
      else if wf_inb id rest_ids then fresh (2*steps+k) id else id;
    rbn_loads:=firstn 2 (wfm_fold_body outer)++firstn 2 (skipn 2 (wfm_fold_body outer));
    rbn_fold1:=firstn 2 (skipn 4 (wfm_fold_body outer));rbn_fold2:=firstn 3 (skipn 4 (wsm_fold_body mapped));
    rbn_mean:=skipn sum_size (wsm_mid mapped);rbn_finish:=firstn (List.length (rlnp_finish plan)) (skipn sum_size after);
    rbn_rest:=firstn (List.length (rlnp_rest plan)) (skipn 3 element);rbn_store:=last after (wfm_fold_yield outer);
    rbn_seed1:=seed1;rbn_result1:=nth 0 (wf_results first) 0;rbn_result2:=nth 0 (wf_results main) 0;
    rbn_value:=wc_value c1;rbn_index:=wc_index c1;rbn_carry:=wc_result c1;
    rbn_rawsum:=rlnp_rawsum_root plan;rbn_sum:=rlnp_sum_root plan;
    rbn_anchor:=map (wrs_rename anchor_map) (wfm_column_prefix outer);
    rbn_anchored:=Some (rha_value anchor,rha_index anchor,anchor_local (rha_value anchor),anchor_local (rha_index anchor))|}.

Definition rb_rlgb_program source (native:rlgb_native_plan) : warp_program :=
  let recipe:=rlgb_recipe native in let mapped:=rlgn_mapped recipe in let outer:=wsm_outer_view mapped in
  let main:=rlgn_main recipe in let plan:=rlgn_plan recipe in let first:=rlgp_first plan in
  let levels:=rlgp_levels plan in let width:=warp_row_width levels in
  let steps:=Z.to_nat (rlgn_count recipe) in
  let s1:=rlgp_shared1 plan in let c1:=nth 0 (rlgp_comps1 plan) rlgf_default_component in
  let c2:=nth 0 (rlgp_comps2 plan) rlgf_default_component in
  let head:=rlgp_head plan in let size:=List.length (gh_code head) in let sum_size:=width-1 in let after:=wsm_after mapped in
  let element:=skipn (sum_size+List.length (rlgp_finish plan)) after in
  let all:=wfm_root outer++wfm_row_prefix outer++wfm_fold_body outer++wsm_mid mapped++wsm_fold_body mapped++after in
  let fresh:=wrs_fresh (rlgb_ids_bound recipe all) in
  let lane:=fresh (6*steps) 0 in
  let seed1:=nth 0 (wf_initial first) 0 in let seed2:=nth 0 (wf_initial main) 0 in
  let fold1_ids:=[ws_offset s1;ws_step_base s1;gfc_index c1;gfc_result c1]++runtime_prefix_result_ids (gfc_code c1) in
  let rest_ids:=gh_index head::runtime_prefix_result_ids (rlgp_rest plan) in
  rb_layernorm source {|rbn_root:=wfm_root outer;rbn_row_prefix:=wfm_row_prefix outer;rbn_steps:=steps;
    rbn_owned:=Z.to_nat (rlgn_columns recipe)/width;rbn_levels:=levels;rbn_block:=32*rlgb_warps native;rbn_fresh:=fresh;rbn_lane:=lane;
    rbn_row:=wf_row main;rbn_rows:=wf_rows main;rbn_pitch:=ws_pitch s1;
    rbn_step1:=fun k id=>if Nat.eqb id (ws_induction s1) then fresh (4*steps+k) 0
      else if Nat.eqb id (gfc_carry c1) then (match k with O=>seed1 | S previous=>fresh previous (gfc_result c1) end)
      else if Nat.eqb id (gfc_column c1) then lane else if wf_inb id fold1_ids then fresh k id else id;
    rbn_step2:=fun k id=>if Nat.eqb id (gfc_value c2) then fresh (3*steps+k) (gfc_value c1)
      else if Nat.eqb id (gfc_carry c2) then (match k with O=>seed2 | S previous=>fresh (steps+previous) (gfc_result c2) end)
      else if Nat.eqb id (gfc_result c2) then (if Nat.eqb (S k) steps then nth 0 (wf_results main) 0 else fresh (steps+k) id)
      else if Nat.eqb id (gfc_first c2) || Nat.eqb id (gfc_second c2) then fresh (steps+k) id else id;
    rbn_step3:=fun k id=>if Nat.eqb id (gh_difference head) then fresh (steps+k) (gfc_first c2)
      else if Nat.eqb id (wf_column main) then fresh (5*steps+k) 0
      else if Nat.eqb id (gh_index head) then fresh (3*steps+k) (gfc_index c1)
      else if wf_inb id rest_ids then fresh (2*steps+k) id else id;
    rbn_loads:=firstn 2 (wfm_fold_body outer)++firstn (1+size) (skipn 2 (wfm_fold_body outer));
    rbn_fold1:=firstn 1 (skipn (3+size) (wfm_fold_body outer));rbn_fold2:=firstn 3 (skipn (3+size) (wsm_fold_body mapped));
    rbn_mean:=[last (wsm_mid mapped) (wfm_fold_yield outer)];rbn_finish:=firstn (List.length (rlgp_finish plan)) (skipn sum_size after);
    rbn_rest:=firstn (List.length (rlgp_rest plan)) (skipn (2+size) element);rbn_store:=last after (wfm_fold_yield outer);
    rbn_seed1:=seed1;rbn_result1:=nth 0 (wf_results first) 0;rbn_result2:=nth 0 (wf_results main) 0;
    rbn_value:=gfc_value c1;rbn_index:=gfc_index c1;rbn_carry:=gfc_result c1;
    rbn_rawsum:=rlgp_rawsum_root plan;rbn_sum:=rlgp_sum_root plan;rbn_anchor:=[];rbn_anchored:=None|}.
