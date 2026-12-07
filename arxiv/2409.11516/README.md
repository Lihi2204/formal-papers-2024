# Learning-Augmented Frequency Estimation in Sliding Windows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Learning-Augmented Frequency Estimation in Sliding Windows* by
Rana Shahout, Ibrahim Sabek, and Michael Mitzenmacher (`arXiv:2409.11516`). Every compiled
mathematical definition, theorem, and structural claim in `main.tex`
is proved unconditionally under standard Lean axioms. Section 5 of the paper presents empirical
evaluations (CAIDA traces and synthetic Zipf benchmarks), which are outside the formal theorem
scope.

## Source & Attribution

- **Title**: *Learning-Augmented Frequency Estimation in Sliding Windows*
- **Author(s)**: Rana Shahout, Ibrahim Sabek, Michael Mitzenmacher
- **Copyright**: Copyright © 2024 Rana Shahout, Ibrahim Sabek, Michael Mitzenmacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11516 (`arXiv:2409.11516v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Formalized Results

All declarations live in `namespace Papers.arxiv_2409_11516` and are built on the canonical
one-pass streaming algorithm carrier `Cslib.Streaming.Algorithm`
(`CslibFrontier.Computability.Streaming.Basic`).

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 2, `f_i^W` (`main.tex:479`) | `Papers.arxiv_2409_11516.slidingWindow`, `Papers.arxiv_2409_11516.windowFreq` | Last `W` arrivals of a finite stream and item frequency $f_i^W$ |
| Definition 1 (`definition:wfrequency_error_guarantee`, `main.tex:488-493`) | `Papers.arxiv_2409_11516.WFrequencyGuarantee`, `Papers.arxiv_2409_11516.SolvesWFrequency`, `Papers.arxiv_2409_11516.SolvesOptionWFrequency` | $(W, \varepsilon)$-WFrequency guarantee $f_i^W \le \widehat{f_i^W} \le f_i^W + W\varepsilon$ |
| Section 3, WCSS (`main.tex:547-564`) | `Papers.arxiv_2409_11516.wcss`, `Papers.arxiv_2409_11516.wcss_queues_le`, `Papers.arxiv_2409_11516.wcss_solves_option_wfrequency`, `Papers.arxiv_2409_11516.wcss_solves_wfrequency` | Concrete Window Compact Space-Saving (`k` blocks of size `s`, `W = k * s`), `≤ k + 1` active block queues, and $(W, \varepsilon)$-WFrequency guarantee for $4/k \le \varepsilon$ |
| Section 3 & 4, Window–frame overlap (`main.tex:550, 913, 975`) | `Papers.arxiv_2409_11516.window_overlaps_at_most_two_frames` | Any window of `W > 0` consecutive arrivals intersects at most two frames of size `W` |
| Section 4.1, Per-frame Bloom filter & LWCSS (`main.tex:884-914`) | `Papers.arxiv_2409_11516.BloomState`, `Papers.arxiv_2409_11516.bloomFilter`, `Papers.arxiv_2409_11516.bloomFilter_noFalseNegatives`, `Papers.arxiv_2409_11516.lwcss`, `Papers.arxiv_2409_11516.lwcssBloom` | Concrete hash-based Bloom filter (proved no false negatives) and LWCSS wrapper flushing the filter at frame boundaries and adding `+ 2` on queries |
| Section 4.1, At-most-2 undercount (`main.tex:911-913, 975`) | `Papers.arxiv_2409_11516.single_frame_undercount_le_one`, `Papers.arxiv_2409_11516.windowFreq_le_filteredStream_add_two` | Each item is dropped at most once per frame and at most twice per sliding window of size `W` |
| Theorem 1 (`theorem:allow_correctness`, `main.tex:969-984`) | `Papers.arxiv_2409_11516.theorem_allow_correctness`, `Papers.arxiv_2409_11516.theorem_allow_correctness_bloom`, `Papers.arxiv_2409_11516.theorem_allow_correctness_wcss` | Robustness: if $\mathcal{A}$ solves $(W, \varepsilon - 2/W)$-WFrequency, then LWCSS solves $(W, \varepsilon)$-WFrequency for any predictor (plus concrete Bloom filter and end-to-end concrete WCSS instantiations) |
| Section 4.1, Tightness of `+ 2` (`main.tex:911-913, 975`) | `Papers.arxiv_2409_11516.lwcss_undercount_sharp` | Undercount of `2` is achieved across a frame boundary for every `W ≥ 2` |
| Section 4.1, Bloom-filter necessity (`main.tex:893-894`) | `Papers.arxiv_2409_11516.noFilter_violates_wfrequency` | Without a Bloom filter, mispredicting a heavy item causes unbounded underestimation error `W - 2` |
| Section 1 & 4.1, Single-occurrence filtering (`main.tex:448-449, 884-887`) | `Papers.arxiv_2409_11516.filteredStream_getElem_eq_none_of_predicted_nonEssential` | Items predicted non-essential and absent from the frame's Bloom filter are omitted (`none`) from the underlying sketch |
| Non-degenerate witnesses | `Papers.arxiv_2409_11516.bloomFilter_has_false_positive`, `Papers.arxiv_2409_11516.theorem_allow_correctness_nonvacuous` | Concrete false-positive witness on a 4-bit 2-hash Bloom filter and joint-hypothesis inhabitation of Theorem 1 on concrete `wcss 8 2` (`W = 16`, `ε = 3/4`) |

## Module Structure

- [Papers/arxiv_2409_11516.lean](Papers/arxiv_2409_11516/): package re-export entry point.
- [Papers/arxiv_2409_11516/Defs.lean](Papers/arxiv_2409_11516/Defs.lean): sliding window frequency, Definition 1 (`SolvesWFrequency`, `SolvesOptionWFrequency`), general and concrete hash-based Bloom filters, next-occurrence oracle constructors, and `lwcss` / `lwcssBloom`.
- [Papers/arxiv_2409_11516/Robustness.lean](Papers/arxiv_2409_11516/Robustness.lean): filtered-stream trace semantics, frame-overlap arithmetic, per-frame and window undercount bounds, Theorem 1 (`theorem_allow_correctness`, `theorem_allow_correctness_bloom`), tightness of `+ 2`, Bloom-filter necessity, and single-occurrence filtering.
- [Papers/arxiv_2409_11516/SpaceSaving.lean](Papers/arxiv_2409_11516/SpaceSaving.lean): `k`-counter Space-Saving summary (`ssStep`, `ssQuery`, `SSInv`) and single-frame overflow tracking with universal `±(s - 1)` suffix bounds (`frame_suffix_bounds`).
- [Papers/arxiv_2409_11516/WCSS.lean](Papers/arxiv_2409_11516/WCSS.lean): concrete Window Compact Space-Saving (`wcss`), `k + 1` queue bound (`wcss_queues_le`), correctness (`wcss_solves_option_wfrequency`, `wcss_solves_wfrequency`), end-to-end concrete LWCSS+WCSS theorem (`theorem_allow_correctness_wcss`), and non-degenerate witnesses.

## Formalization Notes

- **Window-size positivity (`0 < W`)**: Theorem 1 (`main.tex:969-972`) uses the parameter $\varepsilon - 2/W$. In Lean's totalized real division ($2 / 0 = 0$), $W = 0$ would make the $+ 2$ query offset exceed $f_i^0 + 0 \cdot \varepsilon = 0$, so `0 < W` is recorded explicitly as a standing window-size hypothesis.
- **Frame-aligned filtered ticks (`Option α`)**: Section 4.1 (`main.tex:884-886`) and Section 4.3 (`main.tex:964`) specify that LWCSS wraps a frame-based sliding window algorithm $\mathcal{A}$ (exemplified by WCSS) by excluding filtered non-essential arrivals from the inner sketch while continuing to advance the frame/block window clock. We model this faithfully via streams over `Option α` (`some x` for counted arrivals, `none` for filtered ticks advancing the window clock), and prove both that any `(W, ε)`-WFrequency algorithm on `Option α` yields `SolvesOptionWFrequency` (`SolvesWFrequency.toOption`) and that concrete WCSS (`wcss k s`) directly satisfies `SolvesOptionWFrequency` while skipping Space-Saving updates on `none`.
- **Concrete WCSS block-size parameterization**: For concrete WCSS (`WCSS.lean`), we parameterize the window size as `W = k * s` with `0 < k` blocks of integer size `0 < s`, matching Section 3 (`main.tex:549`) where each frame of size `W` is partitioned into `k` equal-sized blocks of size `W / k`, and prove the exact Ben Basat et al. error bound `4 * s ≤ W * ε` for `4 / k ≤ ε`.
