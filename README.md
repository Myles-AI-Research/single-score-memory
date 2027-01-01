# Sharp Capacity of Single-Score Memory with Noisy Queries

[简体中文](README.zh.md)

A clerk moves a scarf twice, then someone asks about it using different words. Can a memory give its latest location, still find a second scarf and recognize that a third was never entered? Adding all records into a single vector makes edits cheap. Enough small responses from unrelated objects can add up to a confident false answer.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [PDF build](BUILD.md) · [Proof scope](Verification.md) · [Experiment protocol](Protocol.md) · [Methods and costs](Methods.md)

**Version 1.2.0** retypesets all 21 sections in the official JMLR preprint style and adds a linked bibliography. The theorem numbers, proofs, experimental records and Lean coverage are unchanged. The [previous edition](https://github.com/Myles-AI-Research/single-score-memory/releases/tag/v1.1.0) remains available.

## Result

Earlier work treats [cleaned overwrites](https://proceedings.mlr.press/v284/liu25b.html), [Delta retention, lookup and key drift](https://arxiv.org/abs/2612.13272v1) and [thresholded bundling](https://arxiv.org/abs/2010.07426v3). Here the question is the largest **simultaneously safe load** over all preselected pairs of unit-ball feature maps. A query sees just one noisy scalar. All sparse signed tables must work, including missing entries. The same test characterizes arbitrary histories of thresholded deletion and replacement at stable write addresses.

For d² random 2d-bit addresses, each with one fixed alternative query at bit correlation ρ, the leading load is **(ρ² − 2η)d/ln d** when ρ³ ≤ 2η < ρ². The read error radius η and correlation are fixed. Widening alone cannot improve the upper bound. Distinct read and write maps double the best leading constant for identical maps. The paper treats the endpoints and other catalogue sizes. Below the cubic boundary, d² cells attain order d/√(ln d). This is optimal for a fixed polynomial degree cap of at least three on either side. A logarithmic gap remains for unrestricted features.

Multiple comparisons change the interface. An archive using prefixes can store order d²/ln d active records in order d² bits in the stated random model. With changing write cues even a single repeatedly deleted entry can defeat the additive rule. Neither result predicts average accuracy on natural language.

In a controlled held-out replay, rule-normalized exact lookup answered 864 of 864 reordered questions, while the fitted role encoder with the same lookup answered 317. The rules know the grammar. The small trained controller is tested on synthetic text. No improvement to a general language model is established.

## What a finite memory can actually do

The factor of two concerns the leading asymptotic capacity under a worst-case guarantee. It is not a measured improvement in answer quality. The original sign scan in the relevant error regime failed the single-entry test for both quadratic systems on all 12 catalogues.

Revision 1.1.0 keeps the original scores and corrects their interpretation. The systems scoring 841 and 762 used different read thresholds. At shared thresholds the direction of the offset effect even reverses for the fitted encoder. See [the full post hoc grid](results/grid.csv) and Section 19. The paper also compares the criterion with [Barnfield et al.](https://arxiv.org/abs/2605.05189v2).

Sections 20 and 21 give a preflight check for two exact square kernels using equal-length prefixes. At d=98,304, ρ=0.8 and η=0.28, one fixed shifted kernel supports 159 entries while the plain square fails at that load for every threshold, jointly with probability above 98.5%. The direct dense counter representation at that load takes about 10.1 GiB. This is a distributional calculation for a large synthetic example. No large memory was allocated. See [finite results](results/finite.csv), [per-load bounds](results/loads.csv), the [integer check](certificate.py) and the [method](Methods.md). To verify just this witness with Python, run `python -B certificate.py results`.

## Reproduce

Version 1.2.0. Run in an extracted copy, with Python optimization disabled. No model downloads or accelerator are involved. The reference data run used CPython 3.13.7, NumPy 2.3.2 and one CPU thread. Use a separate environment with [requirements.txt](requirements.txt). The manifest check alone uses just Python.

```sh
python -B verify.py manifest
python -B verify.py
python -B verify.py full
```

The first checks [SHA256SUMS](SHA256SUMS), local links and stored axiom reports. The second also validates the reference tables, independently reconstructs the main ground truth from raw paragraphs and recomputes summaries. Full mode retrains the small models, selects all configurations again and replays the entire experiment, follow-up, integer and rational checks and random sign diagnostics. Temporary results are compared and removed. Require exact replay of predictions, grid scores and tables, with tolerance 1e-8 on learned gate coefficients. Report a mismatch if numeric libraries change the decisions. Full mode also runs the complete post hoc threshold grid, finite search and independent integer certificate. These commands do not compile the proof or rerender the paper.

For a fresh optional timing run use `python -B profile_run.py new-timing.csv`. Keep the included [reference times](results/timing.csv). Warm wall times and allocation peaks are machine-dependent.

## Lean proofs

*I need someone to Lean on*

[Memory.lean](Memory.lean) proves the history equivalence and a finite dimension-independent obstruction from the actual product law (Cue.randomCatalogue, Proposition 3). It also checks deterministic recovery for the block construction given overlap bounds, a finite tail bound and several ingredients for drift and the low-noise result. The sharp asymptotic argument, full random construction, rank estimates and archive analysis remain on paper. See [declarations, assumptions and gaps](Verification.md). In a built Lean 4.36.0 environment with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 run

```sh
LEAN_NUM_THREADS=1 lean -j1 --stdin < Memory.lean
```

Compare with [results/lean.txt](results/lean.txt). Append [Finite.lean](Finite.lean) in the same input stream for four additional finite estimates, as documented in [Verification.md](Verification.md). This is an independent action from the Python checks.

## Paper build

Follow the [build instructions](BUILD.md) in a working copy. The [source](paper.tex) builds a 20-page preprint. With Tectonic and the [build dependencies](requirements-build.txt) installed, run

```sh
python -B get_style.py
python -B build.py
python -B check_pdf.py
```

The first step obtains and verifies the pinned upstream style. The [legacy source](paper.typ) stays available for comparison. The quick verifier checks the section sequence, cited links and data rows against both editions. The full verifier runs the experiments independently of the paper build.

## Reuse

- The [MIT license](LICENSE) covers the original Python and Lean source files. Retain its copyright and permission notice in copies or substantial portions. The collective project designation is used for the notice.
- The AI4Math 2.0 starter, build.py and check_pdf.py carry the separate [MIT notice](STYLE-LICENSE). The official JMLR style is obtained separately under its upstream terms. See [provenance and digest](BUILD.md).
- Original manuscript text and tables in paper.tex, paper.pdf and paper.typ, original Markdown documentation, and original generated records under results where rights apply are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit *Sharp Capacity of Single-Score Memory with Noisy Queries*, [version 1.2.0](https://github.com/Myles-AI-Research/single-score-memory/tree/v1.2.0), preserve the source location, link the license and indicate changes. The manifest and dependency pins are functional metadata.
- References, underlying third-party works, software dependencies, their output conventions and font resources retain their original terms. No third-party source tree, corpus, weights or standalone fonts are distributed. The PDF includes font subsets from its typesetting stack. The project licenses do not relicense those resources or confer rights in third-party material. Outside source links are citations.
- Development, writing and checking used OpenAI Codex. The material is provided for inspection and replication. It carries no external endorsement or peer-review claim.
