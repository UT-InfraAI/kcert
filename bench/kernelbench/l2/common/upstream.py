"""Pinned KernelBench Level 2 problems (#479, #481).

The 100 problem files are not committed. Fetch them from the pinned tree
(https://github.com/ScalingIntelligence/KernelBench/tree/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2)
into a directory of their own. `load` refuses any file whose SHA-256 differs from
`kernelbench_l2_survey/upstream_sha256.txt`, then imports it by path. Run the importing process with
`python -I -B` from an empty work directory, as the survey did.

The evaluator's settings: PyTorch defaults (`cudnn.allow_tf32` True, matmul `allow_tf32` False), the module
in training mode (the evaluator never calls `eval()`), `torch.no_grad()`, and `set_seed(42)`
(`torch.manual_seed` and `torch.cuda.manual_seed`) before the model is built.
"""
from __future__ import annotations
import hashlib
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
TABLE = Path(__file__).resolve().with_name('upstream_sha256.txt')
REVISION = '423217d9fda91e0c2d67e4a43bf62f96f6d104f1'
WEIGHT_SEED = 42


def pinned():
    """{problem number: (sha256, git blob sha1, file name)}."""
    result = {}
    for line in TABLE.read_text().splitlines():
        if line.startswith('#') or not line.strip():
            continue
        sha, blob, name = line.split()
        result[int(name.split('_')[0])] = (sha, blob, name)
    return result


def path(directory, problem):
    sha, _, name = pinned()[problem]
    file = Path(directory) / name
    digest = hashlib.sha256(file.read_bytes()).hexdigest()
    if digest != sha:
        raise ValueError(f'{file}: SHA-256 {digest} differs from the pinned {sha}')
    return file, sha


def load(directory, problem):
    file, sha = path(directory, problem)
    spec = importlib.util.spec_from_file_location(f'kernelbench_l2_{problem}', file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.PINNED_SHA256 = sha
    return module


def model(torch, module):
    """The evaluator's model: set_seed(42), then Model(*get_init_inputs()) in training mode."""
    torch.manual_seed(WEIGHT_SEED)
    torch.cuda.manual_seed(WEIGHT_SEED)
    return module.Model(*module.get_init_inputs())


def tf32_on_modes(torch):
    """The TF32-on evaluation setting (a100-eval-cells): assert the PyTorch defaults, then set both TF32 flags True. Call
    before the model is built and compiled. Returns the modes in force."""
    pinned_modes(torch)
    torch.backends.cuda.matmul.allow_tf32 = True
    torch.backends.cudnn.allow_tf32 = True
    modes = {'cudnn.allow_tf32': torch.backends.cudnn.allow_tf32,
             'matmul.allow_tf32': torch.backends.cuda.matmul.allow_tf32,
             'cudnn.benchmark': torch.backends.cudnn.benchmark,
             'cudnn.deterministic': torch.backends.cudnn.deterministic}
    if modes != {'cudnn.allow_tf32': True, 'matmul.allow_tf32': True, 'cudnn.benchmark': False,
                 'cudnn.deterministic': False}:
        raise AssertionError(f'unexpected PyTorch TF32-on modes {modes}')
    return modes


def pinned_modes(torch):
    modes = {'cudnn.allow_tf32': torch.backends.cudnn.allow_tf32,
             'matmul.allow_tf32': torch.backends.cuda.matmul.allow_tf32,
             'cudnn.benchmark': torch.backends.cudnn.benchmark,
             'cudnn.deterministic': torch.backends.cudnn.deterministic}
    if modes != {'cudnn.allow_tf32': True, 'matmul.allow_tf32': False, 'cudnn.benchmark': False,
                 'cudnn.deterministic': False}:
        raise AssertionError(f'unexpected PyTorch default precision modes {modes}')
    return modes
