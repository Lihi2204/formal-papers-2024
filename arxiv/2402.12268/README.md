# Formalization of *The quantitative fractional Helly theorem* (`arXiv:2402.12268`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Nóra Frankl, Attila Jung, and István Tomon, *The quantitative fractional Helly theorem* (`arXiv:2402.12268`, *Israel Journal of Mathematics*, DOI `10.1007/s11856-025-2862-7`).

## Scope & Overview

All formalizable sections of `arXiv:2402.12268` (Sections 1–6) are formalized unconditionally under standard Lean axioms on canonical `EuclideanSpace ℝ (Fin d)` carriers equipped with Lebesgue volume (`MeasureTheory.volume`) and extended metric diameter (`Metric.ediam`), with every declaration isolated inside `namespace Papers.arxiv_2402_12268`:

1. **Quantitative Fractional Helly theorem for `(2 * d)`-tuples (Theorem 1.1 / `thm:QFH_2d`)**: proved in `Papers/arxiv_2402_12268/Section3.lean` via halfspace volume truncation (`CoveringHalfspace.lean`), John ellipsoid outer inclusion, and induction on dimension using the discrete fractional Helly theorem (`Convex.fractional_helly_linear`).
2. **Sparsification and Weak Quantitative Colorful Helly theorem (Lemmas 4.1 and 4.2)**: proved in `Papers/arxiv_2402_12268/Section4.lean` using circumscribing simplices (`Convex.exists_simplex_containing_volume_le_pow`), hyperplane arrangement region bounds (`HyperplaneArrangement.card_faceOfDim_top_le`), and `d`-partite hypergraph Ramsey (`TauCeti.UniformHypergraph.exists_monochromatic_complete_partite`).
3. **Quantitative Fractional Helly theorem for `(d + 1)`-tuples (Theorem 1.2 / `thm:QFH_d+1`)**: proved in `Papers/arxiv_2402_12268/Section4.lean` by combining Lemma 4.2 (`s = 2 * d`), Erdős–Simonovits hypergraph supersaturation (`TauCeti.UniformHypergraph.exists_supersaturation_complete_partite`), and Theorem 1.1 via uniform volume scaling.
4. **Quantitative `(p, d + 1)`-theorem for volume (Theorem 1.3 / `thm:pqsmallp`)**: proved in `Papers/arxiv_2402_12268/Section5.lean` via rational LP strong duality (`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`) between quantitative fractional `v`-transversals and `v`-matchings, the bounded fractional `v`-transversal lemma (Lemma 5.2), and Jung–Naszódi's quantitative weak `ε`-net theorem for ellipsoids (`Convex.exists_weak_eps_net_ellipsoid`).
5. **Diameter counterparts (Section 6: Claim 6.2, Theorem 1.4 / `thm:QFHdiameter_d+1`, and Theorem 1.5 / `thm:diamter_pq`)**: proved in `Papers/arxiv_2402_12268/Section6.lean` and `Papers/arxiv_2402_12268/Section6PQ.lean` using Gale's circumscribing diameter simplex lemma (`Convex.exists_affineSimplex_containing_diam_le_of_le`), Claim 6.2 (`half_le_ediam_sdiff_iUnion_of_le`), segment-cutting across hyperplane arrangement sign strata, Soberón's `(2 * d)`-tuple diameter fractional Helly theorem (`Convex.fractional_helly_diameter_two_mul`), LP strong duality for line segments of fixed diameter, and Soberón's quantitative weak `ε`-net theorem for diameter (`Convex.exists_weak_eps_net_diameter`).

## Module & Section Correspondence

| Source Section / Statement | Lean Module | Key Declarations (`Papers.arxiv_2402_12268.*`) |
|:--- |:--- |:--- |
| Top-level umbrella export | `Papers/arxiv_2402_12268.lean` | Re-exports all modules below |
| Section 2, Lemma 2.1 (`lemma:colorful`) | `Papers/arxiv_2402_12268/Section2.lean` | `colorful_helly_finset`, `colorful_helly_finset_witness_finTwo` |
| Section 2, Lemma 2.2 (`lemma:quantitative`) | `Papers/arxiv_2402_12268/Section2.lean` | `quantitative_helly_finset`, `exists_const_quantitative_helly_finset` |
| Section 2, Lemma 2.3 (`lemma:smallest_simplex`) | `Papers/arxiv_2402_12268/Section2.lean` | `exists_simplex_containing_of_isBounded_volume_le` |
| Section 2, Lemma 2.4 (`lemma:ellipsoid`) | `Papers/arxiv_2402_12268/Section2.lean` | `subset_smul_of_isJohnEllipsoid_centered`, `subset_smul_of_maximal_volume_ellipsoid_centered`, `exists_isEllipsoid_subset_of_isConvexBody_volume_ge` |
| Section 2, Lemma 2.5 (`lemma:hyperplane_cutting`) | `Papers/arxiv_2402_12268/Section2.lean` | `momentArrangement`, `card_regions_le_sum_choose`, `card_momentArrangement_regions`, `exists_arrangement_card_regions_eq_sum_choose`, `card_regions_le_add_one_pow`, `sum_choose_le_pow_iff`, `card_regions_le_pow_of_two_le`, `momentArrangement_finOne_card_regions_gt_pow` |
| Section 2, Lemma 2.6 (`lemma:Ramsey`) | `Papers/arxiv_2402_12268/Section2.lean` | `exists_monochromatic_complete_partite_of_card_le` |
| Section 2, Lemma 2.7 (`lemma:saturation`) | `Papers/arxiv_2402_12268/Section2.lean` | `exists_supersaturation_fin` |
| Section 3, Halfspace & ball truncation | `Papers/arxiv_2402_12268/CoveringHalfspace.lean` | `exists_halfspace_covering_half_volume`, `exists_ball_truncate_half_volume` |
| Section 3, Theorem 1.1 (`thm:QFH_2d`) | `Papers/arxiv_2402_12268/Section3.lean` | `quantitative_fractional_helly_two_mul`, `quantitative_fractional_helly_two_mul_finset`, `exists_quantitative_fractional_helly_two_mul` |
| Section 4, Lemma 4.1 (`lemma:sparsify`) | `Papers/arxiv_2402_12268/Section4.lean` | `IsRainbowTuple`, `exists_sparsify_rainbow` |
| Section 4, Lemma 4.2 (`lemma:QCFH`) | `Papers/arxiv_2402_12268/Section4.lean` | `weak_quantitative_colorful_helly` |
| Section 4, Theorem 1.2 (`thm:QFH_d+1`) | `Papers/arxiv_2402_12268/Section4.lean` | `quantitative_fractional_helly_succ`, `quantitative_fractional_helly_succ_finset`, `exists_quantitative_fractional_helly_succ` |
| Section 5, LP duality & Lemma 5.2 (`lemma:boundedvtransversal`) | `Papers/arxiv_2402_12268/Section5.lean` | `ellipsoidsOfVolume`, `IsQuantTransversal`, `IsQuantFracTransversal`, `quantFracTransversalNumber`, `IsQuantFracMatching`, `quantFracMatchingNumber`, `quantFracMatchingNumber_eq_quantFracTransversalNumber`, `quantFracTransversalNumber_lt_of_pq_inter_ellipsoid` |
| Section 5, Theorem 1.3 (`thm:pqsmallp`) | `Papers/arxiv_2402_12268/Section5.lean` | `quantitative_pq_ellipsoid`, `quantitative_pq_volume` |
| Section 6, Gale simplex & Claim 6.2 | `Papers/arxiv_2402_12268/Section6.lean` | `exists_simplex_containing_of_ediam_le`, `half_le_ediam_sdiff_iUnion_of_le` |
| Section 6, Diameter sparsification & Colorful Helly | `Papers/arxiv_2402_12268/Section6.lean` | `IsDiameterRainbowTuple`, `exists_sparsify_rainbow_diameter`, `weak_quantitative_colorful_helly_diameter` |
| Section 6, Theorem 1.4 (`thm:QFHdiameter_d+1`) | `Papers/arxiv_2402_12268/Section6.lean` | `quantitative_fractional_helly_diameter_succ`, `quantitative_fractional_helly_diameter_succ_finset`, `exists_quantitative_fractional_helly_diameter_succ` |
| Section 6, Theorem 1.5 (`thm:diamter_pq`) | `Papers/arxiv_2402_12268/Section6PQ.lean` | `segmentsOfDiam`, `IsDiamQuantTransversal`, `IsDiamQuantFracTransversal`, `diamQuantFracTransversalNumber`, `IsDiamQuantFracMatching`, `diamQuantFracMatchingNumber`, `quantitative_diameter_pq`, `exists_quantitative_diameter_pq` |

## Formalization Notes

1. **Section 2, Lemma 2.5 (`\label{lemma:hyperplane_cutting}`, line 163 of `main.tex`) — Secondary polynomial upper bound `n^d` in dimension `d = 1` or for `n < 2`**:
   - **Note**: Lemma 2.5 states that the maximum number of regions into which `n` hyperplanes can divide `ℝ^d` is `∑_{k=0}^d \binom{n}{k} ≤ n^d`. While the exact formula `∑_{k=0}^d \binom{n}{k}` holds for all `n, d ≥ 0` (and is bounded above by `(n + 1)^d` for all `n, d ≥ 0`), the secondary inequality `∑_{k=0}^d \binom{n}{k} ≤ n^d` fails in dimension `d = 1` for every `n ≥ 1` (since `n` distinct points divide `ℝ^1` into `n + 1 > n = n^1` open intervals) and also fails when `n < 2` and `d ≥ 1` (e.g., `n = 0, d ≥ 1` gives `1 > 0`, and `n = 1, d ≥ 1` gives `2 > 1`). All downstream applications in Section 4 (`exists_sparsify_rainbow`) remain unaffected once `(n + 1)^d` is used in place of `n^d`.
   - **Formalized counterexample**: `Papers.arxiv_2402_12268.momentArrangement_finOne_card_regions_gt_pow` in `Papers/arxiv_2402_12268/Section2.lean` exhibits an explicit arrangement `momentArrangement n 1` of `n` distinct hyperplanes with nonzero normals in `EuclideanSpace ℝ (Fin 1)` having `n + 1 > n ^ 1` full-dimensional regions for every `n : ℕ`.
   - **Sharp amended statements**:
     - `Papers.arxiv_2402_12268.card_regions_le_sum_choose` and `Papers.arxiv_2402_12268.exists_arrangement_card_regions_eq_sum_choose` prove the exact maximum `∑_{k=0}^d n.choose k` for all `n` and `1 ≤ d`.
     - `Papers.arxiv_2402_12268.card_regions_le_add_one_pow` proves the universal bound `Fintype.card (FaceOfDim A d) ≤ (n + 1) ^ d` for all `n, d : ℕ`.
     - `Papers.arxiv_2402_12268.sum_choose_le_pow_iff` and `Papers.arxiv_2402_12268.card_regions_le_pow_of_two_le` prove that `∑_{k=0}^d n.choose k ≤ n ^ d` holds if and only if `d = 0` or `(2 ≤ d ∧ 2 ≤ n)`.

## Source & Attribution

- **Title**: *The quantitative fractional Helly theorem*
- **Authors**: Nóra Frankl, Attila Jung, István Tomon
- **Source**: `arXiv:2402.12268v2` (<https://arxiv.org/abs/2402.12268>); published in *Israel Journal of Mathematics* (2025), DOI: <https://doi.org/10.1007/s11856-025-2862-7>
- **Copyright**: Copyright © 2025 Nóra Frankl, Attila Jung, István Tomon (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modification Notice**: The Lean 4 files `Papers/arxiv_2402_12268.lean` and `Papers/arxiv_2402_12268/*.lean`, together with `Papers/arxiv_2402_12268/README.md`, constitute an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this formalization.
