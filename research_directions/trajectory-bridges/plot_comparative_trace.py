#!/usr/bin/env python3
"""Plot the exact finite trace; logarithms are only for visualization."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import math

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

from verify_comparative_trace import odd_trace

ROOT = Path(__file__).resolve().parent
receipt_path = ROOT / 'comparative_trace_receipt.json'
receipt = json.loads(receipt_path.read_text())
assert receipt['status'] == 'passed'
z = int(receipt['source']['normalized_source_z'])
N = int(receipt['source']['N'])
actual = odd_trace(z, receipt['actual']['valuation_word'])
formal_word = [a for a, copies in receipt['formal']['valuation_word_rle']
               for _ in range(copies)]
formal = odd_trace(z, formal_word)
first_bit = receipt['formal']['source_bits_matched_exactly']
first_mismatch = receipt['formal']['first_valuation_mismatch']
assert first_bit == 52 and first_mismatch == 17

plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 9,
                     'axes.spines.top': False, 'axes.spines.right': False,
                     'axes.titleweight': 'bold', 'pdf.fonttype': 42})
fig, axes = plt.subplots(2, 1, figsize=(7.0, 5.5), sharex=True,
                         gridspec_kw={'height_ratios': [1, 1.05]},
                         layout='constrained')
blue, amber, purple = '#1769A8', '#BA5A0B', '#6A3D9A'
indices = list(range(len(actual)))
for data, label, color, style in (
    (actual, 'Actual integer orbit', blue, '-'),
    (formal, 'Formal near-word', amber, '--')):
    heights = [math.log2(float(row['X'] / N)) for row in data]
    axes[0].plot(indices, heights, label=label, color=color, linestyle=style,
                 linewidth=1.7)
axes[0].axhline(0, color='#555555', linewidth=0.8)
axes[0].annotate('Original descent threshold', xy=(340, 0),
                 xytext=(340, 9), ha='right', fontsize=8,
                 color='#444444')
axes[0].axvline(216, color=blue, linewidth=0.8, alpha=0.5)
axes[0].annotate('First odd descent: 216', xy=(216, 0),
                 xytext=(202, 41), ha='left', color=blue, fontsize=8,
                 arrowprops={'arrowstyle': '-', 'color': blue, 'lw': 0.8})
axes[0].set_ylabel(r'$\log_2(x_n/N)$')
axes[0].set_title('The same two paths in real size and source precision',
                  loc='left', fontsize=10)
axes[0].legend(loc='upper right', frameon=False, fontsize=8)
axes[0].grid(axis='y', color='#E5E5E5', linewidth=0.6)

actual_precision = [row['S'] + 1 for row in actual]
formal_required = [row['S'] + 1 for row in formal]
formal_retained = [row['S'] + 1 if row['j'] < first_mismatch else first_bit
                   for row in formal]
axes[1].plot(indices, actual_precision, color=blue, linewidth=1.7,
             label='Actual: required bits all match')
axes[1].plot(indices, formal_required, color=amber, linestyle='--',
             linewidth=1.7, label='Formal: bits required')
axes[1].plot(indices, formal_retained, color=purple, linewidth=2,
             label='Formal: source bits matched')
axes[1].axvline(17, color=purple, linewidth=0.8, alpha=0.6)
axes[1].annotate('First invalid odd checkpoint: 17', xy=(17, 52),
                 xytext=(100, 145), fontsize=8, color=purple,
                 arrowprops={'arrowstyle': '-', 'color': purple, 'lw': 0.8})
axes[1].annotate('52 bits', xy=(340, 52), xytext=(340, 84),
                 ha='right', color=purple, fontsize=8)
axes[1].set_ylabel('Binary source precision (bits)')
axes[1].set_xlabel('Odd checkpoint index n')
axes[1].set_ylim(0, 760)
axes[1].legend(loc='upper left', bbox_to_anchor=(0.23, 1.0),
               frameon=False, fontsize=8)
axes[1].grid(axis='y', color='#E5E5E5', linewidth=0.6)
axes[1].set_xlim(0, 346)

pdf = ROOT / 'trajectory_comparison.pdf'
png = ROOT / 'trajectory_comparison.png'
fig.savefig(pdf, metadata={'CreationDate': None, 'ModDate': None,
                          'Title': 'The r=4 actual orbit and formal near-word'})
fig.savefig(png, dpi=180)
plt.close(fig)
record = {'status': 'passed',
          'scope': 'Visualization of an exact finite receipt; real logarithms use floating point for drawing only.',
          'driver_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
          'input_sha256': sha256(receipt_path.read_bytes()).hexdigest(),
          'outputs_sha256': {p.name: sha256(p.read_bytes()).hexdigest() for p in (pdf, png)}}
(ROOT / 'plot_receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record, indent=2))
