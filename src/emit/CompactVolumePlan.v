(** Module plan and TMA maps wrapper for [analyses/plans/CompactVolumePlan.v]. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.plans Require Export CompactVolumePlan.
From Kcert.Emit Require Import ContractBoundsPrinter WgmmaCompactVolumePrinter WgmmaPhaseStorePrinter.
Import ListNotations.

Definition wcv_module_plan origin bits width parameters schema dimensions source :=
  match wci_scheduled_module dimensions source,
    contract_native_bound_plan width parameters schema source,
    contract_native_alignment_plan parameters schema source with
  | Some virtual,Some sites,Some aligned=>
    match module_items virtual with
    | [GpuModuleItem gpu]=>
      match gpu_module_functions gpu with
      | [function]=>
        let flags:=native_noalias_mask (map snd parameters) schema in
        match wcv_native_plan_of origin bits flags aligned sites function with
        | Some (plan,recipe)=>Some (virtual,sites,aligned,plan,recipe)
        | None=>None end
      | _=>None end
    | _=>None end
  | _,_,_=>None end.

Definition wcv_module_maps origin bits width parameters schema dimensions source :=
  match wcv_module_plan origin bits width parameters schema dimensions source with
  | Some (_,_,_,plan,_)=>wcvc_maps plan
  | None=>[] end.
