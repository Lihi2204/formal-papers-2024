# Formalization of *Fast and Exact Similarity Search in less than a Blink of an Eye* (`arXiv:2411.17483`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fast and Exact Similarity Search in less than a Blink of an Eye*
- **Author(s)**: Patrick Schäfer, Jakob Brand, Ulf Leser, Botao Peng, Themis Palpanas
- **Copyright**: Copyright © 2024 Patrick Schäfer, Jakob Brand, Ulf Leser, Botao Peng, Themis Palpanas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17483 (`arXiv:2411.17483v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, lower-bounding distance theorems,
algorithms, and exact similarity search guarantees of Schäfer, Brand, Leser, Peng, and Palpanas
(`arXiv:2411.17483`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`.

Specifically, the formalization covers all mathematical content from Sections 2, 3, and 4.5 of
`main.tex`:

- Definitions 1–4 (Data Series, z-normalized Euclidean distance, Summarization, Lower Bounding
  Distance), exact 1-NN and `k`-NN specifications, and Tightness of Lower Bound (TLB).
- Unitary Discrete Fourier Transform Parseval identity, conjugate symmetry for real data series,
  Equation (1) (`eq:DFT`), generalization to variance-selected subsets of half-spectrum real and
  imaginary Fourier coefficients, and the Piecewise Aggregate Approximation (PAA) lower bound.
- Multiple Coefficient Binning (Algorithm 1, `alg:mcb`), variance-based `k-argmax` feature
  selection, SFA Transform (Algorithm 2, `alg:sfa_transform`), Equation (`eq:dist_i`) `mind`,
  the SFA Euclidean lower bound (`eq:dftsax2`), and refinement monotonicity of `d_{SFA}` and TLB.
- SIMD conditional branching masks (`UPPER`, `LOWER`, `ZERO`) and chunked early-abandoning
  equivalence and pruning soundness (Algorithm 3, `alg:min_dist_fft_sfa`).
- GEMINI exact range search, hierarchical MESSI/SOFA index tree invariants, binary leaf
  splitting, multi-queue priority-queue branch-and-bound with early queue abandonment, and
  end-to-end exact 1-NN and `k`-NN search theorems for the full SOFA pipeline.

Section 4's empirical timing benchmarks, hardware measurements, and dataset runtime plots (Tables
1–5 and Figures 7–13, `main.tex:492-795`) are experimental evaluations rather than mathematical
theorems and are outside the scope of proof formalization, while the mathematical definition and
monotonicity properties of the Section 4.5 TLB metric (`main.tex:732`) are formalized in full.

## Module Structure

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2411_17483.lean` | Root umbrella re-exporting all package modules |
| `Papers/arxiv_2411_17483/Defs.lean` | Definitions 1–4, z-normalization, z-ED, 1-NN/`k`-NN, TLB |
| `Papers/arxiv_2411_17483/FourierLBD.lean` | Unitary DFT, Parseval, Equation (1), feature-selected DFT LBD, PAA LBD |
| `Papers/arxiv_2411_17483/SFAQuantization.lean` | Quantization bins, `mind`, Algorithms 1–2, variance `k-argmax`, SFA LBD, TLB monotonicity |
| `Papers/arxiv_2411_17483/SIMDLowerBound.lean` | Algorithm 3 branch masks, lane equivalence to `mind`, early abandoning |
| `Papers/arxiv_2411_17483/ExactSearch.lean` | GEMINI range search, `IndexTree`, priority-queue 1-NN and `k`-NN search |
| `Papers/arxiv_2411_17483/SOFAIndex.lean` | SOFA node summaries, leaf splitting, end-to-end exactness, non-vacuity witness |

## Correspondence with Source Paper

All declarations live in `namespace Papers.arxiv_2411_17483`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1: Data Series (`main.tex:110-114`) | `TimedDataSeries`, `DataSeries` |
| Definition 2: z-ED (`main.tex:116-122`) | `zNormalize`, `zEdSq`, `zEd`, `zEd_eq_sqrt_zEdSq`, `zEd_affine_invariant` |
| Exact 1-NN & `k`-NN (`main.tex:124, 215`) | `IsNearestNeighbor`, `IsKNearestNeighbors`, `isKNearestNeighbors_singleton_iff` |
| Definitions 3–4: Summarization & LBD (`main.tex:128-139`) | `Summarization`, `IsLowerBoundingDistance`, `IsAsymLowerBoundingDistance` |
| GEMINI exact search (`main.tex:141-150`) | `geminiCandidates`, `geminiRangeSearch`, `gemini_superset`, `gemini_rangeSearch_exact` |
| PAA LBD (`main.tex:139, 224-228, 234`) | `paa`, `paaLbdSq_le_edSq`, `paaLbd_isLowerBoundingDistance` |
| MCB bins & equi-width (`main.tex:266-272, 356-360`) | `QuantBin`, `BreakpointTable`, `BreakpointTable.containsHalfOpen_quantize`, `equiWidthBreakpoints`, `equiWidthBreakpoints_width`, `equiWidthBreakpoints_refines_double` |
| Variance feature selection (`main.tex:287-295, 351-354`) | `featureVariance`, `selectTopVarianceFeatures`, `selectTopVarianceFeatures_ge`, `selectTopVarianceFeatures_sum_var_ge` |
| Equation (1) `eq:DFT` (`main.tex:296-305`) | `unitaryDft_parseval`, `unitaryDft_zero_zNormalize`, `selectedDftLbdSq_le_edSq`, `dftLbdSq_le_edSq`, `dftLbdSq_le_edSq_of_lt_half`, `dftLbd_le_ed` |
| Equations `eq:dftsax2` & `eq:dist_i` (`main.tex:305-320`) | `mind`, `mind_ofFinite`, `mind_le_abs_sub`, `sfaLbdSq_le_selectedDftLbdSq`, `sfaLbdSq_le_edSq`, `sfaLbd_isAsymLowerBoundingDistance`, `sfaLbd_zNormalize_le_zEd`, `sfaLbdSq_dc_term_eq_zero` |
| Algorithms 1–2 (`alg:mcb`, `alg:sfa_transform`, `main.tex:339-388`) | `SFAModel`, `mcbQuantization`, `sfaTransform` |
| Algorithm 3 (`alg:min_dist_fft_sfa`, `main.tex:421-489`) | `simdMaskLower`, `simdMaskUpper`, `simdMaskZero`, `simdMasks_disjoint`, `simdMasks_exhaustive`, `simdMasks_sum_eq_one`, `simdLaneDist_eq_mind`, `simdSfaLbdSq`, `simdSfaLbdSq_le_sfaLbdSq`, `simdSfaLbdSq_eq_sfaLbdSq_of_le`, `simdSfaLbdSq_gt_iff`, `simdSfaLbdSq_pruning_sound` |
| MESSI/SOFA index & exact 1-NN/`k`-NN (`main.tex:197-215, 390-419`) | `IndexTree`, `IndexTree.pruneCollect_sound`, `exact_1nn_tree_search`, `exact_knn_tree_search`, `SOFATree.IsWellFormed`, `sofaTree_isValidLBD`, `sofaSplitLeaf_wellFormed`, `sofa_pipeline_exact_1nn`, `sofa_pipeline_exact_knn`, `sofa_pipeline_zEd_exact_1nn`, `sofa_end_to_end_nonvacuity_witness` |
| TLB metric & refinement (`main.tex:732, 769`) | `tightnessOfLowerBound_mem_Icc`, `tightnessOfLowerBound_eq_one_iff`, `tightnessOfLowerBound_mono`, `sfaLbdSq_mono_of_refines`, `tlb_mono_of_refines` |

## Upstream Library Reuse

- **`Mathlib`**: `EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) as the
  canonical data-series carrier; `ZMod.dft`, `ZMod.dft_dft`, and `ZMod.stdAddChar`
  (`Mathlib.Analysis.Fourier.ZMod`) for the unitary DFT.
- **`TauCeti`**: `TauCeti.finiteMean` (`TauCeti.Analysis.Convex.FiniteMean`) for empirical series
  mean, variance, and feature variance.
- **`CslibFrontier`**: `Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self`
  (`CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2`) for proving Parseval's identity
  from the unitarity of the normalized DFT matrix.

## Formalization Notes

All mathematical claims of `arXiv:2411.17483` hold as intended; the following notes document
minor typographical or boundary discrepancies in the compiled text of `main.tex` together with
compiling Lean 4 witnesses proved under standard Lean axioms:

1. **Nearest-neighbor inequality (`main.tex:124`)**: The text writes
   `∀ S_o ∈ S, S_o ≠ S_c : d(S_c, S_q) ≤ d(S_o, S_c)`, with `S_c` rather than `S_q` in the
   right-hand distance. `Papers.arxiv_2411_17483.not_isNearestNeighbor_of_literal_tex_ineq`
   exhibits three pairwise distinct non-constant z-normalized series in `DataSeries 4` satisfying
   the literal inequality for which `S_c` is strictly farther from `S_q` than `S_o` is. The
   formalization uses the intended nearest-neighbor specification `∀ o ∈ S, d c q ≤ d o q`
   (`IsNearestNeighbor`).
2. **GEMINI pruning direction in prose (`main.tex:147`)**: Section 2.1 states that the exact
   distance between `A` and `Q` is calculated "only ... if the lower-bounding distance exceeds the
   current best-so-far exact distance", whereas Section 3.1 (`main.tex:211`) states the intended
   condition ("if this lower-bound distance is less than the BSF").
   `Papers.arxiv_2411_17483.not_exact_of_inverted_gemini_pruning` confirms on z-normalized
   `DataSeries 4` series that evaluating only candidates with `LBD > BSF` skips the true nearest
   neighbor.
3. **Cumulative chunk aggregation in Algorithm 3 (`main.tex:468` vs `main.tex:479`)**: Line 9 of
   Algorithm 3 (`alg:min_dist_fft_sfa`, `main.tex:468`) writes `D_C ← Sum(V_D)`, overwriting `D_C`
   on each chunk, while the accompanying prose (`main.tex:479`) specifies cumulative aggregation
   ("if the cumulative sum exceeds the best-so-far distance").
   `Papers.arxiv_2411_17483.not_exact_simdLiteralOverwrite` demonstrates on `DataSeries 4` with
   two chunks that overwriting `D_C` disagrees with `sfaLbdSq` and fails to trigger pruning when
   `bsf < sfaLbdSq`. `simdSfaLbdSq` formalizes the intended cumulative sum `D_C ← D_C + Sum(V_D)`.
4. **Quantization boundary conventions and Nyquist threshold (`main.tex:267, 299-319, 347`)**:
   - In `eq:dist_i` (`main.tex:314-319`), the three branches cover `b'_i ∈ [β_i(a-1), β_i(a))`,
     `b'_i < β_i(a-1)`, and `b'_i > β_i(a)`, omitting the single boundary point `b'_i = β_i(a)`;
     `mind` continuously extends `mind bin u = 0` (`mind_eq_zero_at_upper`).
   - Because MCB learns bins on a 1% subsample (`main.tex:347, 393`), outermost bins must remain
     unbounded (`(-∞, β_1)` and `[β_{α-1}, +∞)`) so out-of-sample points preserve lower bounding;
     `not_lowerBound_of_clamped_finite_bin` shows that clamping out-of-sample values into finite
     bins violates `mind ≤ |a - b|`.
   - In Equation (1) (`eq:DFT`, `main.tex:299-302`), the DFT is the unitary `(√n)⁻¹`-normalized
     transform and the half-spectrum threshold `l < n / 2` (sharply `2 * (l - 1) < n`) excludes
     the self-conjugate Nyquist frequency `k = n / 2`; `dftLbdSq_nyquist_sharpness` exhibits
     z-normalized series in `DataSeries 4` where doubling the `k = 2` term strictly exceeds
     `edSq A B` (`32 > 16`).
