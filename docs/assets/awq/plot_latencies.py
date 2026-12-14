from pathlib import Path
import csv
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent
BASE = ROOT / 'bench/problems/awq_dequantize'
baseline = json.loads((BASE / 'wide/optimizations/baseline/measurements.json').read_text())
packet = json.loads((BASE / 'wide/optimizations/packets/measurements.json').read_text())
small = json.loads((BASE / 'optimizations/output_group/measurements.json').read_text())

plt.rcParams.update({
    'font.family': 'DejaVu Sans', 'font.size': 12,
    'axes.spines.top': False, 'axes.spines.right': False,
    'axes.spines.left': False, 'axes.spines.bottom': False,
    'axes.labelcolor': '#344054', 'text.color': '#182230',
    'xtick.color': '#475467', 'ytick.color': '#182230',
    'figure.facecolor': 'white', 'axes.facecolor': 'white',
    'svg.fonttype': 'none', 'svg.hashsalt': 'kcert-awq-latencies',
})
blue, teal, gray, purple = '#5283B6', '#138776', '#A2ACB8', '#836CB0'
rows = []
for point in baseline['points']:
    rows.append({
        'label': f"Scalar · {point['shape'][0]:,} × {point['shape'][1]}",
        'candidate': point['candidate_median_ms'] * 1000,
        'reference': point['reference_median_ms'] * 1000,
        'variant': 'scalar', 'phase': 'Initial wide search',
        'source': 'wide/optimizations/baseline/measurements.json',
    })
for name in ['scalar-g8192-b256', 'g2048-b256', 'g8192-b256']:
    point = next(p for p in packet['points'] if p['name'] == name)
    suffix = ' (fresh control)' if point['variant'] == 'scalar' else (' (selected)' if name == 'g8192-b256' else '')
    rows.append({
        'label': f"{point['variant'].capitalize()} · {point['shape'][0]:,} × {point['shape'][1]}{suffix}",
        'candidate': point['candidate_us'], 'reference': point['reference_us'],
        'variant': point['variant'], 'phase': 'Final wide search',
        'source': 'wide/optimizations/packets/measurements.json',
    })

fig, ax = plt.subplots(figsize=(12.2, 7.2))
fig.subplots_adjust(left=0.355, right=0.97, top=0.77, bottom=0.225)
ys = [0, 1, 2, 3, 4.35, 5.35, 6.35]
for y, row in zip(ys, rows):
    color = teal if row['variant'] == 'packets' else blue
    ax.barh(y - 0.16, row['candidate'], height=0.28, color=color, zorder=3)
    ax.barh(y + 0.16, row['reference'], height=0.28, color=gray, zorder=3)
    ax.text(row['candidate'] + 1.9, y - 0.16, f"{row['candidate']:.1f}", va='center', fontsize=11.5, color=color, fontweight='bold')
    ax.text(row['reference'] + 1.9, y + 0.16, f"{row['reference']:.1f}", va='center', fontsize=11, color='#657180')
ax.set_yticks(ys, [row['label'] for row in rows], fontsize=11.5)
ax.tick_params(axis='y', length=0, pad=13)
ax.tick_params(axis='x', length=0, pad=9)
ax.set_xlim(0, 171)
ax.set_ylim(6.93, -0.62)
ax.set_xticks([0, 30, 60, 90, 120, 150])
ax.xaxis.grid(True, color='#E7EBF0', linewidth=0.8, zorder=0)
ax.axhline(3.72, color='#DCE2E8', linewidth=1)
ax.set_xlabel('Median GPU event interval per kernel (µs) — lower is faster', fontsize=12, labelpad=15)
fig.text(0.035, 0.945, 'Wide AWQ: all tested launch choices', fontsize=21, weight='bold')
fig.text(0.035, 0.898, '4096 × 4096 matrix · INT4 to FP16 · A100 80 GB PCIe', fontsize=13, color='#475467')
fig.text(0.035, 0.847, 'Selected: 31.5 µs  |  4.24× faster than fresh scalar  |  2.7% above matched vLLM', fontsize=13, color=teal, weight='bold')
fig.legend(handles=[Patch(color=blue, label='Our scalar kernel'), Patch(color=teal, label='Our packet kernel'), Patch(color=gray, label='Paired pinned vLLM')], loc='upper left', bbox_to_anchor=(0.03, 0.815), ncol=3, frameon=False, fontsize=11.5)
fig.text(0.035, 0.072, 'Each launch is blocks × threads/block. Upper four rows: Oct 11; lower three: Oct 12.', fontsize=10.5, color='#667085')
fig.text(0.035, 0.040, '60 samples per binary; 64 resident graph launches per sample. Includes device launch and graph scheduling; compiler setup is excluded.', fontsize=10.2, color='#667085')
fig.savefig(OUT / 'wide-latencies.png', dpi=180)
fig.savefig(OUT / 'wide-latencies.svg', metadata={'Date': None})
plt.close(fig)

fig, ax = plt.subplots(figsize=(10.5, 4.8))
fig.subplots_adjust(left=0.245, right=0.96, top=0.72, bottom=0.325)
names = ['serial', 'g1-b64', 'g1-b128', 'g2-b128']
labels = ['Serial · 1 × 1', 'Mapped · 1 × 64', 'Mapped · 1 × 128', 'Mapped · 2 × 128']
for y, name in enumerate(names):
    for fmt, shift, color in [('f16', -0.16, blue), ('f32', 0.16, purple)]:
        point = next(p for p in small['records'] if p['name'] == name and p['format'] == fmt)
        value = point['device_event_median_ms'] * 1000
        ax.barh(y + shift, value, height=0.28, color=color, zorder=3)
        ax.text(value + 1.3, y + shift, f'{value:.3f}', va='center', color=color, fontsize=11, weight='bold')
ax.set_yticks(range(4), labels, fontsize=12)
ax.tick_params(axis='both', length=0, pad=9)
ax.set_ylim(3.6, -0.6)
ax.set_xlim(0, 100)
ax.xaxis.grid(True, color='#E7EBF0', linewidth=0.8, zorder=0)
ax.set_xlabel('Median single-launch event interval (µs) — lower is faster', labelpad=15)
fig.text(0.035, 0.935, 'Early AWQ: serial versus grouped mapping', fontsize=20, weight='bold')
fig.text(0.035, 0.865, '256 × 8 matrix · group size 128 · A100 80 GB PCIe', fontsize=12.5, color='#475467')
fig.legend(handles=[Patch(color=blue, label='FP16'), Patch(color=purple, label='FP32')], loc='upper left', bbox_to_anchor=(0.03, 0.82), ncol=2, frameon=False)
fig.text(0.035, 0.095, '60 samples per point. These single-launch event intervals include host submission gaps.', fontsize=10.5, color='#667085')
fig.text(0.035, 0.049, 'This smaller workload and timing method differ from the wide graph-batched study. Compare within each study.', fontsize=10.5, color='#667085')
fig.savefig(OUT / 'small-latencies.png', dpi=180)
fig.savefig(OUT / 'small-latencies.svg', metadata={'Date': None})
plt.close(fig)

with (OUT / 'latencies.csv').open('w', newline='') as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(['study', 'configuration', 'format', 'implementation', 'median_us', 'method', 'source_record'])
    for row in rows:
        for implementation, value in [('our_compiler', row['candidate']), ('pinned_vllm', row['reference'])]:
            writer.writerow(['wide', row['label'], 'f16', implementation, value, 'graph_batch_64', row['source']])
    for point in small['records']:
        writer.writerow(['small', point['name'], point['format'], 'our_compiler', point['device_event_median_ms'] * 1000, 'single_launch', 'optimizations/output_group/measurements.json'])
for name in ['small-latencies.svg', 'wide-latencies.svg']:
    path = OUT / name
    path.write_text('\n'.join(line.rstrip() for line in path.read_text().splitlines()) + '\n')
print('Created wide and small latency plots, SVG copies, and latencies.csv in', OUT)
