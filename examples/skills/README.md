# KCert Agent Skills (`examples/skills/`)

Drop-in `SKILL.md` playbooks teaching any coding agent CLI (**Antigravity (`agy`)**, **Claude Code**, **Codex**, **Cursor**, **Gemini CLI**) how to author, optimize, build, and verify GPU kernels with KCert's formally verified compiler.

## Included Skills

| Skill | Purpose |
| --- | --- |
| [`kcert-optimize/`](kcert-optimize/SKILL.md) | Optimize an existing `source.mlir` + `contract.json` using KCert's `Session` API (pass ordering, A100/H100/GH200 pass selection, refusal debugging, build & timing) |
| [`kcert-author-kernel/`](kcert-author-kernel/SKILL.md) | Write an admissible KCert `source.mlir` and caller `contract.json` (bounds, alignment, disjointness, optional value premises) and verify admission |
| [`kcert-verify-and-bench/`](kcert-verify-and-bench/SKILL.md) | Run `pipeline.py`, check `emission_assurance(stage)`, execute with poison guards, benchmark CUDA Graph vs Events against PyTorch, and run `merge_gate.py` |

## Installation

All skills use the standard `SKILL.md` format (YAML frontmatter `name` + `description` with progressive disclosure).

### Antigravity (`agy`)
- **Workspace-scoped (recommended):**
  ```bash
  mkdir -p .agents/skills
  cp -r examples/skills/kcert-* .agents/skills/
  ```
- **Global (all projects):**
  ```bash
  mkdir -p ~/.gemini/config/skills
  cp -r examples/skills/kcert-* ~/.gemini/config/skills/
  ```

### Claude Code
```bash
mkdir -p .claude/skills   # or ~/.claude/skills
cp -r examples/skills/kcert-* .claude/skills/
```

### Other Agent CLIs (Codex, Cursor, Gemini CLI)
Copy or symlink `examples/skills/kcert-*` into your CLI's skills directory (for example `.agents/skills/` or `~/.codex/skills/`), or point your agent directly at `examples/skills/kcert-optimize/SKILL.md`.
