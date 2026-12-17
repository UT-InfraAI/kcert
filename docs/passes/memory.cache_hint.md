# `memory.cache_hint`

Attach target-checked L2 cache / eviction hints (`L1::evict_first`, `L1::evict_last`, `L1::evict_normal`, `L1::evict_unchanged`, `L1::no_allocate`, `L2::64B`, `L2::128B`, `L2::256B`) to global memory loads and `cp.async` transfers.

## Signature

- **Pass name:** `memory.cache_hint`
- **Version:** `1`
- **Class:** Exact (`CacheHintEmission.cache_hint_emit_proved_sound`)
- **Targets:** `a100@v0` (`sm_80`), `h100@v0` (`sm_90a`)
- **Parameters:** `hints=[...]` (or `strings=[...]`) naming valid PTX cache-hint qualifiers for the selected target profile.

## Guarantee

Because L2/L1 eviction and prefetch hints do not alter architectural values or synchronization semantics (`CacheHintsTheory.v`), `memory.cache_hint` preserves the exact behavior of the preceding candidate while annotating eligible 1D static global memory loads (skipping local `memref.alloca` buffers) during emission. Invalid hint combinations or unsupported targets are refused eagerly in `apply`.
