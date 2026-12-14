# Exact serial loop tiling

`loop.tile_serial` accepts a source loop path and integers `[width, stride]`,
where width is 2 through 64. It reuses the exact ordered full-group/cleanup
construction from `loop_tile_ordered` on ordinary admitted serial stages.
The selected loop may carry arbitrary admitted scalar types. It must have a
source-derived positive constant stride, lower lane in `[0,stride)`, bounded
upper index, fresh identities and representable generated controls.

The callback is copied unchanged, preserving each multiplication, addition,
FMA, carry initialization and increasing iteration order. The cleanup executes
only actual source iterations, including empty reductions and short tails.
It introduces no numerical policy or arithmetic reassociation. Parameters and
the original caller contract stay fixed; re-admission and exact complete-memory
refinement are required before accepting a source step.

The source path may pass through admitted preceding instructions and nested
void output loops. Source-derived facts stay scoped, and initialized-memory
invariants survive earlier iterations and stores. Carried or conditional
ancestors currently refuse; selected loops may themselves carry values.
A changed callback, forged decoded candidate, wrong site, mismatched stride,
invalid width or captured fresh identity also refuses.

```python
compiler.apply(compiler.propose("loop.tile_serial", [5, 2, 0], integers=[32, 1]))
```

This is the serial K-tiling component of issue #252. It does not yet construct
cooperative shared copies, CTA barriers or register output tiles. Those remain
separate exact compiler transformations. No speedup is implied by acceptance.

Validation: `make serial-tile-regression` checks both FMA and separate mul/add
consumers, nested contexts and refusals. `test/serial_tile_source.py` exercises
the public API, complete caller memory and independent fresh replay.
