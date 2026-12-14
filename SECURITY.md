# Security and Soundness Policy

KCert is a formally verified GPU kernel compiler. A soundness bug — any mechanism that causes an accepted rewrite, emission, or launch to violate its stated specification or trust boundary — is treated with the same rigor as a security vulnerability.

## Scope

Please report issues in any part of the trusted computing base (see [docs/TRUST_BOUNDARY.md](docs/TRUST_BOUNDARY.md)), including:

- **`src/spec/`** — IR semantics, machine models, target contracts, caller contracts, numerical references, or top-level compiler guarantees.
- **`src/extract/`** — Rocq-to-OCaml extraction directives, public OCaml wrappers, or sealed compiler interfaces.
- **`src/emit/`** — Printers that translate verified IR/terms to MLIR/PTX text.
- **`runtime/`** — Python intake, replay, build, tensor-map construction, or GPU launch wrappers.
- **`ci/`** — Axiom audits, layer checks, extraction allowlists, or protected-path checks.

## Reporting an Issue

If you discover a soundness flaw, proof-audit bypass, or security issue:

1. **Do not** open a public issue if the flaw enables code-execution vulnerabilities in downstream runners or bypasses verification silently. Instead, use GitHub's private Security Advisory ("Report a vulnerability") on the repository, or contact the maintainers privately.
2. For non-exploitable specification gaps, misstated hardware premises, or reproducible compiler counterexamples, please open a GitHub issue with a minimal MLIR/contract reproducer and the exact compiler commit.

Please include:
- A minimal reproducer (MLIR source, caller contract, recipe, and target profile).
- The exact KCert version/commit and toolchain pins (`docs/toolchain_pins.json`).
- Observed behavior versus the stated theorem or trust-boundary guarantee.
