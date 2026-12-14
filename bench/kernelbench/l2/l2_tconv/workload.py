"""KernelBench Level 2 transposed-convolution chains with a TF32 strided transposed convolution (#496).

Seven Level 2 problems of the tracker #479 start with a strided transposed convolution whose pinned eager
reference runs in TF32 (#2, #20, #26, #74) or that an exact FP32 conv cannot bring to the baselines (#44, #78,
#100). Each problem here is one checked mixed `SourcePipeline`:

- stage 1 (`a100-tf32-mma/v1`): the bias-free TF32 gather source of the transposed convolution
  (kernelbench_conv_transpose_common/workload.py, `source(g, rounded=True)`), mapped by the registered
  `contraction.tf32_mma [grid]` phase plan (#442) and emitted as the persistent sub-pixel kernel. The mixed
  pipeline admits it as a budget stage (MixedSourcePipeline.tq_pipeline_plan, relation
  `tf32-phase-conv-output-budget/v1`, Tf32PipelineStage.tq_mixed_stage_sound, #496);
- the later stages (exact): the module bias and the problem's ops, in the model's order, with strict
  nearest-even FP32 arithmetic (stages.py).

The pinned upstream files are in upstream/ (SHA-256 as in kernelbench_l2_survey/upstream_sha256.txt).
"""
from __future__ import annotations
import hashlib
import importlib.util
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose  # noqa: E402

PACKAGE = Path(__file__).resolve().parent
REVISION = '423217d9fda91e0c2d67e4a43bf62f96f6d104f1'
WEIGHT_SEED = 42
POLICY = 'a100-tf32-mma/v1'
PASS = 'contraction.tf32_mma'
SEEDS = (20261026, 20261154)
KERNEL_MARK = b'%ktq_'


def _v(upstream, sha, batch, ic, oc, spatial, kernel, stride, padding, output_padding, chain, attribute='conv_transpose'):
    dims = len(spatial)
    return dict(upstream=upstream, upstream_sha256=sha, batch=batch, ic=ic, oc=oc, spatial=tuple(spatial),
                kernel=(kernel,) * dims, stride=(stride,) * dims, padding=(padding,) * dims,
                output_padding=(output_padding,) * dims, chain=chain, attribute=attribute)


VARIANTS = {
    2: _v('2_ConvTranspose2d_BiasAdd_Clamp_Scaling_Clamp_Divide.py',
          '2b69e31d12d28d291fb5b56634176269ba6513e8d240fc01d6f8a7b706abc109',
          128, 64, 64, (128, 128), 3, 2, 1, 1, 'conv + b0 + bias -> clamp(0, 1) -> *2 -> clamp(0, 1) -> /2'),
    20: _v('20_ConvTranspose3d_Sum_ResidualAdd_Multiply_ResidualAdd.py',
           'd5977ca8e549aac43aa5b4fd78dcbfc11784961891668ed5008fb0978d3e4a61',
           16, 32, 64, (16, 32, 32), 3, 2, 1, 1, 'o = conv + b0; ((o + bias) + o) * o + o'),
    26: _v('26_ConvTranspose3d_Add_HardSwish.py',
           '807660889baed4d0c4abade85efaec7f9c1c0c2897b812a281c6f8d0d3748852',
           128, 32, 64, (16, 16, 16), 3, 2, 1, 1, 'v = conv + b0 + add_input; v * hardswish(v)'),
    44: _v('44_ConvTranspose2d_Multiply_GlobalAvgPool_GlobalAvgPool_Mean.py',
           '8b08cbe307167cb006a00e6f8309bce56dad016b9bc5346c4484b315cfdb411d',
           16, 64, 128, (128, 128), 3, 2, 1, 1, 'mean_hw((conv + b0) * 0.5), then a mean over 1x1'),
    74: _v('74_ConvTranspose3d_LeakyReLU_Multiply_LeakyReLU_Max.py',
           '7d05e9bcc2a444487b190089498e25fdcfd236ea00b844a5459ac13ce8121833',
           16, 16, 32, (16, 32, 32), 3, 2, 1, 1, 'maxpool2(leaky(leaky(conv + b0) * m))'),
    78: _v('78_ConvTranspose3d_Max_Max_Sum.py',
           '72724f4f417c8e598702d327ecb7f22356bde897235b2ac93f0f303b6d9bfefe',
           16, 32, 64, (32, 32, 32), 5, 2, 2, 0, 'sum_c(maxpool3(maxpool2(conv + b0)))'),
    100: _v('100_ConvTranspose3d_Clamp_Min_Divide.py',
            '1f9ce1ae75f5e9986156c1d6e40b525db04d89c11e825c159ef2cc108f7e132e',
            16, 64, 128, (24, 48, 48), 3, 2, 1, 0, 'clamp(conv + b0, min=-1) / 2'),
}
ORDER = sorted(VARIANTS)


def geometry(problem, batches=None, ic=None, oc=None, spatial=None) -> ConvTranspose:
    """The bias-free transposed convolution of `problem` (its module bias is the next stage's first op). `ic`, `oc`
    and `spatial` override the original channels and input extent (the small checked capacities)."""
    v = VARIANTS[problem]
    b = v['batch'] if batches is None else batches
    oc = v['oc'] if oc is None else oc
    return ConvTranspose(b * oc, oc, v['ic'] if ic is None else ic, v['spatial'] if spatial is None else tuple(spatial),
                         v['kernel'], v['stride'], v['padding'], v['output_padding'])


def upstream_path(problem):
    v = VARIANTS[problem]
    path = PACKAGE / 'upstream' / v['upstream']
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != v['upstream_sha256']:
        raise ValueError(f'{path}: SHA-256 {digest} differs from the pinned {v["upstream_sha256"]}')
    return path


def upstream_module(problem):
    spec = importlib.util.spec_from_file_location(f'pinned_kernelbench_l2_{problem}', upstream_path(problem))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def load_model(torch, problem):
    """The evaluator's model: set_seed(42), then Model(*get_init_inputs()) (training mode, never eval())."""
    module = upstream_module(problem)
    torch.manual_seed(WEIGHT_SEED)
    torch.cuda.manual_seed(WEIGHT_SEED)
    with torch.no_grad():
        model = module.Model(*module.get_init_inputs())
    return model
