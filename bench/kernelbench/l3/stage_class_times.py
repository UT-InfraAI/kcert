"""Per-stage-class CUDA-graph times of a #34 configuration (issue #1368), on the resident activations.

usage: stage_class_times.py BEAM_JSON TRACK OUT_JSON   (KCERT_L3_RNN_SPLIT=0 for the old record and config)
Each class (plan kind of the groups' first stage) is timed as one graph of all its groups in config order; the
whole configuration is timed as one graph too. GPU phases through runner.gpu_phase (no outer flock)."""
import collections
import json
import sys

from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
sys.path.insert(0, str(HERE))
import torch  # noqa: E402
import engine  # noqa: E402
import runner as R  # noqa: E402

beam, track, out = sys.argv[1], sys.argv[2], sys.argv[3]
config = json.load(open(beam))['tracks'][track]['config']
ex = engine.Executor(torch, 34, jobs=16)
classes = collections.OrderedDict()
for g in config:
    plan = g['plan']
    name = plan['kind'] + (f"/{plan.get('mode')}" if plan.get('mode') else '')
    classes.setdefault(name, []).append(g)
ex.load_all(ex.config_kernels(config, allocate=False))
with R.gpu_phase('stage-times'):
    whole = ex._config_launcher(config)
    runs = {'whole': whole}
    for name, groups in classes.items():
        launchers = [ex.launcher(ex.group_kernels(g)) for g in groups]

        def run(launchers=launchers):
            for launch in launchers:
                launch()
        runs[name] = run
    with ex.preserved(config):
        ms = ex._time(runs, repetitions=20, rounds=2)
    torch.cuda.empty_cache()
result = {'track': track, 'beam': beam, 'groups': {k: len(v) for k, v in classes.items()},
          'graph_ms': ms, 'per_group_us': {k: 1000 * ms[k] / len(v) for k, v in classes.items()}}
print(json.dumps(result, indent=1))
open(out, 'w').write(json.dumps(result, indent=1))
