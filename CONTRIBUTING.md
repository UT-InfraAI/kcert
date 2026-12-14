# Contributing to KCert

Thank you for your interest in contributing to KCert!

For the full contribution guide — including the layered Rocq architecture, how to add kernel packages, admission rules, analyses, or proved passes, and how to run the local merge gate — see [docs/project/contributing.md](docs/project/contributing.md).

## Quick checklist before opening a PR

1. **Zero axioms / zero `Admitted`:** All proofs must close cleanly under the repository's axiom audit (`python3 ci/audit_axioms.py` and `python3 ci/check_admitted.py`).
2. **Layer discipline:** Modules may only import from their own layer or lower layers (`python3 ci/check_layers.py`).
3. **Protected paths:** Changes to trusted specifications (`src/spec/`, `src/emit/`, `src/extract/public/`, `runtime/`, etc.) require updating `docs/protected_manifest.json` (`python3 ci/check_protected_paths.py`) and explicit justification in the PR description.
4. **Public hygiene:** Do not commit local paths, hostnames, GPU UUIDs, credentials, or `.log` files (`python3 ci/check_public_hygiene.py`).
5. **Run the merge gate:**
   ```sh
   python3 -B scripts/merge_gate.py --with-freeze
   ```

## Further reading

- [Architecture overview](docs/ARCHITECTURE.md)
- [Trust boundary](docs/TRUST_BOUNDARY.md)
- [Form authoring guide](docs/FORM_AUTHORING_GUIDE.md)
- [API stability](docs/API_STABILITY.md)
