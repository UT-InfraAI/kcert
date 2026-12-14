"""Guard the attention caller and verify that a captured kernel writes its output."""
from statistics import median

SENTINEL = 0x5A17C4E3
GUARD_WORDS = 64


def guarded_tensor(torch, template, *, initialized):
    raw = torch.full((template.numel() + 2 * GUARD_WORDS,), SENTINEL,
                     dtype=torch.int32, device=template.device)
    view = raw[GUARD_WORDS:-GUARD_WORDS].view(torch.float32).view_as(template)
    if initialized:
        view.copy_(template)
    else:
        view.fill_(float("nan"))
    return view, (raw[:GUARD_WORDS], raw[-GUARD_WORDS:])


def check_caller(torch, guards, inputs):
    for prefix, suffix in guards:
        if not (bool((prefix == SENTINEL).all()) and bool((suffix == SENTINEL).all())):
            raise RuntimeError("attention kernel modified a caller guard")
    for name, actual, expected in inputs:
        if not torch.equal(actual.view(torch.int32), expected.view(torch.int32)):
            raise RuntimeError(f"attention kernel modified {name}")


def graph_median_ms(torch, launch, repeats, out=None):
    side = torch.cuda.Stream()
    side.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(side):
        for _ in range(3):
            launch()
    torch.cuda.current_stream().wait_stream(side)
    graph = torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph, stream=side):
        launch()
    if out is not None:
        expected = out.clone()
        if not bool(torch.isfinite(expected).all()):
            raise RuntimeError("direct attention output contains a non-finite word")
        out.fill_(float("nan"))
        graph.replay()
        if not torch.equal(out.view(torch.int32), expected.view(torch.int32)):
            raise RuntimeError("captured attention kernel did not reproduce its full output")
    events = []
    for _ in range(repeats):
        start, end = (torch.cuda.Event(enable_timing=True) for _ in range(2))
        start.record()
        graph.replay()
        end.record()
        events.append((start, end))
    torch.cuda.synchronize()
    return median(start.elapsed_time(end) for start, end in events)
