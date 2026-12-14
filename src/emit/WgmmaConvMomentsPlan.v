(** Module plan and TMA maps wrapper for [analyses/plans/WgmmaConvMomentsPlan.v]. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.plans Require Export WgmmaConvMomentsPlan.
From Kcert.Emit Require Import ContractBoundsPrinter WgmmaConvPrinter WgmmaPhaseStorePrinter.
Import ListNotations.

Definition wcmm_module_plan origin bits iw parameters schema dims source :=
  match wci_scheduled_module dims source,contract_native_bound_plan iw parameters schema source with
  | Some virtual,Some sites=>match module_items virtual with
    | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
      | [f]=>let flags:=native_noalias_mask (map snd parameters) schema in
        match wcmm_native_plan_of origin bits flags sites f with
        | Some (p,r)=>Some (virtual,sites,p,r) | None=>None end
      | _=>None end | _=>None end
  | _,_=>None end.

Definition wcmm_module_maps origin bits iw parameters schema dims source :=
  match wcmm_module_plan origin bits iw parameters schema dims source with
  | Some (_,_,plan,_)=>wc_tma_maps (wcmmp_conv plan) | None=>[] end.
