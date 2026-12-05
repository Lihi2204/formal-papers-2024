# Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms (`arXiv:2408.08494`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Yi Li, Honghao Lin, and David P. Woodruff,
*"Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms"* (`arXiv:2408.08494`),
proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms*
- **Author(s)**: Yi Li, Honghao Lin, David P. Woodruff
- **Copyright**: Copyright © 2024 Yi Li, Honghao Lin, David P. Woodruff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08494 (`arXiv:2408.08494`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All compiled mathematical definitions, lemmas, corollaries, algorithms, and theorems from Sections 2–4
of `main.tex` are formalized under `namespace Papers.arxiv_2408_08494`
and re-exported by `Papers/arxiv_2408_08494.lean` (Section 5 reports empirical Python experiments and
contains no formal mathematical claims).

### Theorem Inventory (1:1 with `main.tex`)

| Source item (`main.tex`) | Module (`Papers/arxiv_2408_08494/`) | Lean declaration (`Papers.arxiv_2408_08494.*`) |
| :--- | :--- | :--- |
| §2 Rank-`k` residual & `ℓ_p` tail (`L354–370`) | `Preliminaries.lean` | `rankKResidualSq`, `rankKResidual`, `lpNormPow`, `lpNorm`, `IsKSparse`, `bestKSparse`, `tailVec` |
| Lemma 2.1 (`lem:gaussian_singular_values`, `L373–375`) | `Preliminaries.lean` | `lem_gaussian_singular_values` |
| Lemma 2.2 (`lem:weyl`, `L377–379`) | `Preliminaries.lean` | `lem_weyl`, `lem_weyl_one_indexed` |
| Theorem 3.1 (`thm:lower_bound`, `L388–391`) | `LowRankLowerBound.lean` | `thm_lower_bound` (witness: `thm_lower_bound_joint_witness`) |
| Lemma 3.2 (`lem:lb_tvd`, `L409–411`) | `LowRankTVD.lean` | `lem_lb_tvd`, `lem_lb_tvd_explicit` |
| Theorem 3.3 (`thm:lower_bound_one_side`, `L437–440`) | `LowRankLowerBound.lean` | `thm_lower_bound_one_side` |
| Definition 3.4 (Column PCP, `L487–489`) | `PCPCore.lean` | `IsOrthProjRank`, `IsColumnPCP` |
| Lemma 3.5(1) (`lem:pcps`, Dense JL, `L491–495`) | `DenseJLPCP.lean` | `denseJL_isColumnPCP`, `denseJL_isColumnPCP_explicit` |
| Lemma 3.5(2) (`lem:pcps`, CountSketch, `L496`) | `CountSketchPCP.lean` | `countSketch_isColumnPCP`, `countSketch_isColumnPCP_explicit` |
| Lemma 3.5(3) (`lem:pcps`, OSNAP, `L497`) | `OSNAPPCP.lean` | `osnap_isColumnPCP` (see Formalization Notes) |
| PCP composition remark (`L500`) | `PCPCore.lean` | `pcp_comp` |
| Lemma 3.6 (`lem:one_side`, `L504–510`) | `PCPCore.lean` | `lem_one_side`, `lem_one_side_rescaled` (see Formalization Notes) |
| Theorem 3.7 (Bilinear upper bound, `L523–529`) | `LowRankUpperBound.lean` | `thm_bilinear_upper_bound` (witness: `thm_bilinear_upper_bound_witness`) |
| Algorithm 1 (`alg:Fp`, `L642–667`) | `FpEstimatorCore.lean`, `FpCoarse.lean`, `FpFineCore.lean`, `FpFine.lean`, `FpResidualUpper.lean` | `alg1Matrix`, `alg1Decode`, `alg1Prob`, `coarseFp_guarantee`, `fpSketch_guarantee` |
| Lemma 4.1 (CountSketch guarantee, `L675–678`) | `LpCountSketch.lean` | `countSketch_tail_guarantee` (see Formalization Notes) |
| Corollary 4.2 (`lem:error`, `L680–683`) | `LpCountSketch.lean` | `cor_countSketch_lp_error` |
| Lemma 4.3 (`S_J ≥ S_I - O(ε^{1-1/p}) ‖x_{-k}‖_p^p`, `L686–688`) | `LpCountSketch.lean` | `lem_S_J_ge_S_I_sub`, `lem_S_J_ge_S_I_sub_sharp`, `lem_residual_hat_x_J_approx` |
| Theorem 4.4 (`ℓ_p` residual error upper bound, `L733–735`) | `FpResidualUpper.lean` | `thm_fp_residual_upper` (witness: `thm_fp_residual_upper_witness`) |
| Theorem 4.5 (`ℓ_p` sparse recovery upper bound, `L742–744`) | `LpCountSketch.lean` | `thm_lp_sparse_recovery_upper` (witness: `thm_lp_sparse_recovery_upper_witness`) |
| Definition 4.6 (Gap-infinity problem, `L748–750`) | `GapInfinityCore.lean` | `GapInfinityZero`, `GapInfinityOne`, `GapInfinityOneUnique`, `GapInfinityRel`, `GapInfinityUniqueRel`, `MultiGapInfinityRel`, `MultiGapInfinityUniqueRel` |
| Theorem 4.7 (`[BJKS04]` Gap-infinity lower bound, `L752–754`) | `GapInfinityTwoWay.lean` | `thm_gap_infinity_lb`, `thm_gap_infinity_lb_nine_tenths` (witness: `thm_gap_infinity_lb_witness`) |
| Corollary 4.8 (`lem:gap`, Multi-instance Gap-infinity, `L758–761`) | `GapInfinityTwoWay.lean`, `GapInfinityOneWay.lean` | `cor_multi_gap_infinity_lb`, `cor_multi_gap_infinity_oneWay_lb` (witness: `cor_multi_gap_infinity_lb_witness`; see Formalization Notes) |
| Theorem 4.9 (`ℓ_p` sparse recovery bit lower bound, `L765–771`) | `LpLowerBoundCore.lean` | `thm_lp_sparse_recovery_bit_lb` (witness: `thm_lp_sparse_recovery_bit_lb_witness`) |
| Lemma 4.10 (`[pw11]` Lemma 5.2, `L775–777`) | `LpLowerBound.lean` | `lem_bit_lb_to_measurement_lb` |
| Theorem 4.11 (`ℓ_p` sparse recovery measurement lower bound, `L781–783`) | `LpLowerBound.lean` | `thm_lp_sparse_recovery_measurement_lb` (witness: `thm_lp_sparse_recovery_measurement_lb_witness`) |

## Formalization Notes

During formalization of `arXiv:2408.08494`, five intermediate statements or proof steps in the source
preprint required minor hypothesis or phrasing refinements to hold verbatim. In every case, the
headline theorem stands as stated; we prove a concrete counterexample or sharpness witness to the
literal phrasing under standard Lean axioms alongside the sharpened theorem and all downstream proofs.

1. **Conditional total variation step in Lemma 3.2 (`main.tex:428–429`, `arXiv:2408.08494`)**:
   In the proof of Lemma 3.2, after conditioning on a fixed rank-`(k - 1)` matrix `B ∈ S_good`, the
   kernel direction `v ∈ ker(B)` is determined up to sign. A linear sketch `S` that reads `r = Θ(1/ε²)`
   coordinates of `M v` (independent of `k`) therefore distinguishes `G + c √ε B` from
   `G + c √ε B + c α √ε u vᵀ` with total variation distance exceeding `1 / 9` even when `s ≪ k² / ε²`,
   as verified by `Papers.arxiv_2408_08494.conditional_tvd_given_B_counterexample`
   (`LowRankLowerBound.lean`). The unconditional mixture bound of Lemma 3.2 itself holds as stated and
   is proved directly without conditioning on `B` in `Papers.arxiv_2408_08494.lem_lb_tvd`
   (`LowRankTVD.lean`, via the χ² Gaussian overlap calculation in `GaussianMixtureTVD.lean`), yielding
   Theorems 3.3 and 3.1 unconditionally.

2. **OSNAP column sparsity in Lemma 3.5(3) (`main.tex:497`, `arXiv:2408.08494`)**:
   The statement of Lemma 3.5(3) writes column sparsity `s = O(log(1 / ε))` (independent of `k` and
   `δ`) alongside `m = O(k log(k / δ) / ε²)`. For fixed `ε = 1 / 4`, `k = 1`, and `A = I₂`, any
   block-OSNAP with `s ≤ C_s log(1 / ε)` and `s * b ≤ C_m log(1 / δ) / ε²` incurs a column-collision
   failure probability exceeding `δ` for sufficiently small `δ > 0`, as established by
   `Papers.arxiv_2408_08494.osnap_literal_sparsity_counterexample` (`OSNAPCore.lean`). With
   logarithmic sparsity `s = O(log(k / δ) log(k / (ε δ)) / ε)` (matching `[NN13]` / `[CEM+15]` up
   to a logarithmic factor in `k / δ`), we prove the full OSNAP column-PCP guarantee unconditionally
   in `Papers.arxiv_2408_08494.osnap_isColumnPCP` (`OSNAPPCP.lean`, using Lieb's concavity theorem
   and Tropp's matrix Chernoff bound in `OSNAPLieb.lean`–`OSNAPSpectralCond.lean`).

3. **Unscaled lower bound in Lemma 3.6 (`main.tex:508`, `arXiv:2408.08494`)**:
   Lemma 3.6 states `‖A - A_k‖_F² ≤ ‖S A - [S A]_k‖_F² + c ≤ (1 + ε) ‖A - A_k‖_F²` for an
   `(ε, c, k)`-column PCP (also containing the typographical phrase "PCP of `SA`" on line 506 instead
   of "PCP of `A`"). Because Definition 3.4 only guarantees `(1 - ε) ‖A (I - P)‖_F² ≤ ‖S A (I - P)‖_F² + c`,
   scaling `S = √(1 - ε) I₂` on `A = diag(2, 1)` gives a valid `(ε, 0, 1)`-PCP with
   `‖S A - [S A]_1‖_F² = 1 - ε < 1 = ‖A - A_1‖_F²`, verified in
   `Papers.arxiv_2408_08494.lem_one_side_literal_counterexample` (`PCPCore.lean`). The sharp
   two-sided guarantee `(1 - ε) ‖A - A_k‖_F² ≤ ‖S A - [S A]_k‖_F² + c ≤ (1 + ε) ‖A - A_k‖_F²` is
   proved in `Papers.arxiv_2408_08494.lem_one_side` (`PCPCore.lean`), and rescaling `S` by
   `(1 - ε / 3)^{-1/2}` (`Papers.arxiv_2408_08494.lem_one_side_rescaled`) recovers the exact
   unscaled inequality `‖A - A_k‖_F² ≤ ‖S A T - [S A T]_k‖_F² ≤ (1 + ε) ‖A - A_k‖_F²` of Theorem 3.7
   (`Papers.arxiv_2408_08494.thm_bilinear_upper_bound`, `LowRankUpperBound.lean`).

4. **Bucket-count lower bound in Lemma 4.1 (`main.tex:676`, `arXiv:2408.08494`)**:
   Lemma 4.1 states the CountSketch guarantee `|x̂_i - x_i| ≤ ‖x_{-k}‖_2 / √b` without explicitly
   including the bucket-count hypothesis `b = Ω(k)` (which is satisfied in Corollary 4.2 and Theorems
   4.4–4.5). Without `b = Ω(k)`, taking `n = 2, k = 2, b = 1` and `x = (1, 1)` gives `‖x_{-2}‖_2 = 0`,
   yet every CountSketch repetition collides both coordinates into the sole bucket so the success
   probability is at most `1 / 2 < 9 / 10` for all `ℓ ≥ 1`, as proved in
   `Papers.arxiv_2408_08494.countSketch_small_buckets_counterexample` (`LpCountSketch.lean`). Adding
   the explicit threshold `8 * k ≤ b` yields the full simultaneous guarantee in
   `Papers.arxiv_2408_08494.countSketch_tail_guarantee` (`LpCountSketch.lean`), from which
   Corollary 4.2, Lemma 4.3, Theorem 4.4, and Theorem 4.5 follow unconditionally.

5. **Majority-fraction threshold in Corollary 4.8 (`main.tex:758–761`, `arXiv:2408.08494`)**:
   Corollary 4.8 states that solving "a constant fraction" `γ` of `t` independent Gap-infinity
   instances with probability at least `1 - δ` requires `Ω(t n / s²)` bits of communication. For
   `γ = 1 / 2`, a `0`-bit constant protocol (`Protocol.output (fun _ ↦ false)`) already succeeds on
   at least `t / 2` instances whenever at least half of the instances are `0`-instances, as witnessed
   by `Papers.arxiv_2408_08494.cor_multi_gap_infinity_half_witness` (`GapInfinityCore.lean`). Under
   the sharp threshold `2 * (1 - δ) * γ > 1` (satisfied in particular by `γ = 3 / 4, δ < 1 / 3` as
   used in Theorems 4.9 and 4.11), we prove both the full two-way `Ω(t n / s²)` lower bound
   (`Papers.arxiv_2408_08494.cor_multi_gap_infinity_lb`, `GapInfinityTwoWay.lean`) and the one-way
   counterpart (`Papers.arxiv_2408_08494.cor_multi_gap_infinity_oneWay_lb`, `GapInfinityOneWay.lean`).

## Upstream Reuse

The formalization builds directly on canonical carriers and theorems from four upstream libraries:

- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart` (ordered singular
  values, Eckart–Young–Mirsky truncation optimality, and Weyl's singular-value inequality).
- **`TauCeti`**: matrix Frobenius and `ℓ₂` operator norms, matrix exponential/logarithm, functional
  calculus, and strong subadditivity (`TauCeti.Analysis.Matrix.*`); sphere nets
  (`TauCeti.Analysis.InnerProductSpace.QuadraticForm.Net`); multivariate Gaussian, matrix normal,
  Beta, Rademacher, and uniform sphere distributions (`TauCeti.Probability.Distributions.*`); and
  sub-Gaussian and Hanson–Wright concentration (`TauCeti.Probability.Moments.*`).
- **`CslibFrontier`**: two-party communication protocols, public-coin protocols, rectangle
  factorization, and information cost (`CslibFrontier.Computability.Communication.*`); randomized
  turnstile streaming algorithms and space bounds (`CslibFrontier.Computability.Streaming.Basic`);
  discrete `PMF` mutual information, Hellinger distance, and divergence
  (`CslibFrontier.Probability.*`); finite-set medians (`CslibFrontier.Foundations.Data.Finset.Median`);
  and Gaussian exponential-square integrals (`CslibFrontier.Foundations.Probability.Gaussian.ExpSq`).
- **`Mathlib`**: linear algebra, inner product spaces, `PiLp`/`EuclideanSpace`, measure theory,
  Bochner integration, Lebesgue/Haar measure, and real analysis.

## Module Map

- `Preliminaries.lean` — Section 2 definitions (`rankKResidualSq`, `lpNorm`, `tailVec`), sphere nets,
  Lemma 2.1, Lemma 2.2.
- `GaussianMixtureTVD.lean`, `LowRankTVD.lean`, `LowRankLowerBound.lean` — Section 3.1 lower bounds
  (Lemma 3.2, Theorem 3.3, Theorem 3.1, and `conditional_tvd_given_B_counterexample`).
- `PCPCore.lean`, `DenseJLCore.lean`, `DenseJLPCP.lean`, `CountSketchPCP.lean`, `OSNAPLieb.lean`,
  `OSNAPMoments.lean`, `OSNAPCore.lean`, `OSNAPSpectral.lean`, `OSNAPSpectralCond.lean`,
  `OSNAPPCP.lean`, `LowRankUpperBound.lean` — Section 3.2 upper bounds (Definition 3.4, Lemma 3.5,
  Lemma 3.6, Theorem 3.7, and witnesses/counterexamples).
- `LpCountSketch.lean`, `FpEstimatorCore.lean`, `FpCoarse.lean`, `FpFineCore.lean`, `FpFine.lean`,
  `FpResidualUpper.lean` — Section 4.1 upper bounds (Algorithm 1, Lemma 4.1, Corollary 4.2,
  Lemma 4.3, Theorem 4.4, Theorem 4.5, and witnesses/counterexamples).
- `GapInfinityCore.lean`, `GapInfinityOneWay.lean`, `GapInfinityTwoWay.lean`,
  `LpLowerBoundCore.lean`, `LpLowerBound.lean` — Section 4.2 lower bounds (Definition 4.6,
  Theorem 4.7, Corollary 4.8, Theorem 4.9, Lemma 4.10, Theorem 4.11, and witnesses).
