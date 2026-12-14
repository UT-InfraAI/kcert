# Contributing and citing

This page explains how to extend KCert with new kernels, admission rules and proved passes, how changes are checked before a merge, and how to cite the project.

## Kinds of contribution

| Contribution | What it adds | Where it lives |
| --- | --- | --- |
| Kernel package | A workload: MLIR source, caller contract, witness, tests, plan and results | [`bench/`](https://github.com/ut-infraai/kcert/tree/main/bench) |
| Admission rule | Support for a new source construct, with a semantic certificate | `src/analyses/`, `src/core/` |
| Analysis | A logical fact, produced by a sound checker | `src/analyses/` |
| Pass | A rewrite with a checked source-step record and a refinement proof | `src/forms/`, registered in `src/core/` or `src/numerics/` |
| Target profile | Capability contracts and laws for another GPU | `src/spec/`, `runtime/target_profiles.json` |

Shared proofs stay in compiler modules.
Kernel packages keep only workload data, caller conditions, plans, measurements and result checks.
Production proofs import no benchmark module.

## Architecture in brief

Each Rocq root is one layer.
A module can import only modules of its own layer or a lower layer, and `ci/check_layers.py` enforces this rule.

| Rank | Layer | Responsibility |
| --- | --- | --- |
| 0 | `src/spec/` | Trusted semantics: IR, machine, target contracts, caller contracts, numerical references and the compiler guarantee |
| 1 | `src/analyses/` | Sound fact generation: admission, memory, execution and numerical analyses |
| 2 | `src/emit/` | Normalized source and contract printers |
| 3 | `src/framework/` | Pass interfaces: source stages and steps, refinement and execution catalogs |
| 4 | `src/domains/` | Shared domain proofs |
| 5 | `src/forms/` | Concrete passes and their correctness proofs |
| 6 | `src/core/` | Pass records, the strict pass catalog, stage composition and acceptance |
| 7 | `src/numerics/` | Numerical output proofs and the complete pass catalog |
| 8 | `src/extract/` | Extraction and the sealed public OCaml interface |
| 9 | `src/policies/` | Per-problem numerical policies (`Kcert.Policies`) |

`runtime/` (Python intake, replay, build and launch) sits above the extracted checker and outside the Rocq layers.
[docs/ARCHITECTURE.md](https://github.com/ut-infraai/kcert/blob/main/docs/ARCHITECTURE.md) gives the full description.

## Add a kernel

1. Read the [kernel user guide](../get-started/your-kernel.md).
2. Create a package under `bench/` with MLIR source, a caller contract, a witness, independent reference checks and a runner.
3. Record the compiler identity, and run intake before you select passes.
4. If intake rejects the source, classify the first failing layer and open a capability request with a minimal example.
5. Use admitted sources and registered passes to construct candidates.
   Replay each selected candidate from the unchanged source.
6. Compare complete small observations before you measure performance.

Use the *kernel optimization* issue template, and link each missing capability as a sub-issue.

## Add a proved pass

A pass must supply these properties:

1. Its rewrite is the actual new normalized program.
2. The new stage has valid execution evidence and launch evidence.
3. Its parameter signature equals the signature of the preceding stage.
4. Its complete modeled observations refine the preceding stage under the unchanged caller contract.

The procedure:

1. **Specify the rewrite.** Define the accepted fragment, the data parameters and the before/after MLIR.
2. **Implement the checker and the rewrite.** Keep the parameter signature and generate fresh identifiers.
3. **Construct candidate admission.** Show that every permitted caller has a complete, valid candidate execution.
4. **Prove complete refinement.** Prove that candidate observations refine the source observations.
5. **Register the pass.** Add one `kdsl_pass` record to `kdsl_strict_passes` in `src/core/StrictPassCatalog.v`, or to `kdsl_numerical_passes` in `src/numerics/registry/PassCatalog.v` for a numerical pass.
   Every catalog, description list and replay function is generated from these records.
6. **Validate reuse.** Test at least two different source bodies, rejected parameters, stale requests, replay and emission.

A serial pass whose candidate completes whenever the source completes can use `certify_forward_serial_step`, which re-admits the candidate and builds the source step for you.

Read these guides before you start:

- [Form authoring guide](https://github.com/ut-infraai/kcert/blob/main/docs/FORM_AUTHORING_GUIDE.md): admission rules, analyses, passes, registration and validation.
- [Formal development guide](https://github.com/ut-infraai/kcert/blob/main/docs/FORM_AUTHORING_GUIDE.md): the proof obligations and how a pass constructs its certificate.
- [Pass catalogue](../reference/passes.md): existing passes to reuse or copy.

Use the *compiler capability* or *verified pass* issue template.

## Pull requests and the merge gate

A pull request links its issue and describes the final supported fragment.
It names the theorem, the checked premises, the validation commands and the remaining limits.
The pull request template has sections for correctness, validation and remaining work.

GitHub Actions runs the checks that need no proof compiler and no GPU:

- protected paths match the manifest;
- no `Admitted` or `admit`;
- no new upward layer imports;
- extraction directives match the allow-list;
- no axiom declarations;
- the local Python tests.

The full merge gate needs the pinned Rocq and OCaml toolchain, so it runs locally.
Run it on the merged tree before a merge:

```sh
python3 -B scripts/merge_gate.py
```

The gate checks the protected paths, runs the source policy checks, builds the complete proof library, runs the assumption audit and builds the native public compiler from its extraction.
The assumption audit requires that:

- the strict statements are closed under the global context;
- the numerical results have exactly their reviewed axiom sets;
- the hardware hypotheses are used by exactly the listed theorems.

[docs/GITHUB_WORKFLOW.md](https://github.com/ut-infraai/kcert/blob/main/docs/GITHUB_WORKFLOW.md) and [docs/MERGE_GATE_CACHE.md](https://github.com/ut-infraai/kcert/blob/main/docs/MERGE_GATE_CACHE.md) describe the gate and its proof cache.
[docs/REPRODUCTION_GUIDE.md](https://github.com/ut-infraai/kcert/blob/main/docs/REPRODUCTION_GUIDE.md) lists the other checks.

!!! warning "Trusted text needs maintainer approval"
    Changes to trusted text need the explicit approval of the maintainer.
    Trusted text includes `src/spec/**`, the device premises and the hypothesis policies.
    These files define what the proofs mean, so a change to them changes the guarantee itself.
    [`docs/protected_manifest.json`](https://github.com/ut-infraai/kcert/blob/main/docs/protected_manifest.json) records their hashes, and CI checks them.

## Documentation

- Write in the style of [docs/DOCUMENTATION_STYLE.md](https://github.com/ut-infraai/kcert/blob/main/docs/DOCUMENTATION_STYLE.md): ASD-STE100 rules and the project terms.
- Show concrete before/after MLIR for each new pass.
- Run `python3 docs/check_manual.py` to check local links and heading anchors in the manual.
- This site lives in [`docs/`](https://github.com/ut-infraai/kcert/tree/main/docs).
  Build it with `pip install -r docs/requirements.txt` and `mkdocs build --strict`.

## License

KCert is licensed under the GNU Affero General Public License, version 3 or (at your option) any later version (SPDX `AGPL-3.0-or-later`).
See [LICENSE](https://github.com/ut-infraai/kcert/blob/main/LICENSE).

## Cite KCert

The [technical report](https://github.com/ut-infraai/kcert/blob/main/docs/FORMAL_VERIFICATION_REPORT.tex) describes the architecture and the first A100 case studies, at the October 8, 2026 checkpoint.

```bibtex
@techreport{kcert2026,
  title       = {Reusable Correctness Proofs for {GPU} Kernel Transformations:
                 The {KCert} Architecture and {A100} Case Studies},
  author      = {{KCert project}},
  institution = {KCert project},
  year        = {2026},
  month       = oct,
  note        = {Technical report. Citation details will be updated on publication.}
}
```

## Further reading

- [Trust boundary](../concepts/trust-boundary.md): what a change to each layer means for the guarantee.
- [Python API and CLI](../reference/api.md): the interfaces that a pass exposes.
