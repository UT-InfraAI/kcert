`loop.map_output_folds_lanes/v1` maps two independent serial output loops and
their retained ordered readonly folds onto a complete one-dimensional launch.
Propose the outer source-loop site with integers `[G, T, R, C]` and no strings.
The physical grid is `G*T`, and each block has `R*C` threads. The executed
prefix gives physical `(block, thread)` these logical owners and strides:

```
row    = (block / T)*R + thread / C       row stride    = G*R
column = (block % T)*C + thread % C       column stride = T*C
```

All divisions/remainders are checked unsigned index operations on nonnegative
bounded values. The checker derives source bounds and index capacity from the
immutable caller schema, checks the actual source skeleton and candidate
body, and rechecks contextual typed execution, caller access/write separation,
launch limits, initialization and complete physical collective admission.
Unsupported shapes, extra parameters, overlapping output ownership and missing
caller separation refuse. Input A/B aliases remain allowed when their source
contract permits them.

The original prefix, readonly row setup, reduction callback order, typed carry
seeds/results, FMA or separate multiply/add operations, tail conditions and
stores remain in the candidate. Bounded source loop annotations survive.
There is no numerical reassociation, dtype conversion or new numerical policy.
The source-step proof retains arbitrary complete caller memory and termination.

[GroupedLoopMapping](../../analyses/mapping/GroupedLoopMapping.v) constructs an
actual complete trace from executed prefix and ownership facts.
[LaneGroupMapping](../../analyses/mapping/LaneGroupMapping.v) binds that engine
to the GPU-derived lane prefix and complete logical groups. Participant pool
permutation constructs the canonical physical trace with the same finished
memory; it does not claim event-log or phase-invariant transport. The
[admission proof](Admission.v) separately establishes ownership, indices,
caller frames, access independence and the phase certificate directly on the
actual physical complete launch. [SourceRefinement](SourceRefinement.v) uses
that admitted stage to extend canonical memory equality to all complete
executions. [Extension](Extension.v) returns the registered `source_step`.

The public runner `test/lane_output_source.py` compares every allocation byte
against an independent FMA or strict mul/add oracle for three geometries,
partial and empty work, negative zero, rounding and readonly aliases. It also
checks fresh replay, pinned parser acceptance, malformed/stale/resource
refusals, missing separation and overlapping source stores. The native runner
composes mapping, the exact owned bridge and FP32 input caches, retaining
four-byte-only alignment, exact allocations and complete memory checks.

`test/lane_output_full.py` reuses the original-shape bounded-buffer validator
and matched pinned eager/torch.compile timing protocol. It compares the prior
registered column mapping with the new lane mapping, both after exact ordered
K tiling. Each native artifact is rebuilt from the supplied own-tree compiler;
input/oracle files are data with checked hashes, never borrowed executables or
receipts. All CUDA phases acquire a GPU timing lock file and require
a dedicated GPU device.

This is a #252 staging prerequisite. It introduces no shared K-window or
private carry fusion. Those transformations and a registered original-shape
PyTorch win remain required; #252 and #240 stay open.

[REPORT.md](REPORT.md) records the complete original-shape checks, matched
baselines, retained timing loss, resource counts and remaining obligations.
