# Optimal Delivery with a Faulty Drone (`arXiv:2404.17711`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Optimal Delivery with a Faulty Drone** by Jared Coleman,
Danny Krizanc, Evangelos Kranakis, and Oscar Morales-Ponce (`arXiv:2404.17711`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal Delivery with a Faulty Drone*
- **Author(s)**: Jared Coleman, Danny Krizanc, Evangelos Kranakis, Oscar Morales-Ponce
- **Copyright**: \Copyright{Jared Coleman and Evangelos Kranakis and Danny Krizanc and Oscar Morales-Ponce}
- **Source**: https://arxiv.org/abs/2404.17711 (`arXiv:2404.17711v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization models the plane as `EuclideanSpace ℝ (Fin 2)` (`Plane`), the starter drone's
unit-speed motion along the line segment `\overline{ST}` from `S = (0, 0)` to `T = (1, 0)`
stopping at an unknown failure time `t ∈ [0, 1]`, and arbitrary unit-speed (`LipschitzWith 1`)
online search trajectories starting at the command station `P = (x, y)`.

All compiled definitions, lemmas, theorems, and algorithm constructions in
`main.tex` are formalized without `sorry` under standard Lean
axioms, together with the Section 4 decision-region partition and bang-bang separating curve
and the Section 5 global upper bound of `3`. Numerical plots and the approximate minimax value
`≈ 1.74197` in Sections 4–5 are computational observations outside the proved theorems.

### Module Structure

- [Papers/arxiv_2404_17711.lean](Papers/arxiv_2404_17711/): root export module.
- [Defs.lean](Papers/arxiv_2404_17711/Defs.lean): Euclidean plane primitives (`Plane`, `point`, `segmentST`, `openDisk`,
  `closedDisk`), starter trajectory `starterPos`, exact offline optimum `optTime`
  (`optTime_le_of_offline_delivery`, `exists_offline_delivery_eq_optTime`), unit-speed online
  algorithms (`OnlineAlgorithm`), competitive ratio (`crAt`, `crENN`, `competitiveRatio`), and
  the projection shortcut onto `\overline{ST}` (`exists_directSegment_le`).
- [Candidates.lean](Papers/arxiv_2404_17711/Candidates.lean): explicit unit-speed constructions and exact delivery-time
  formulas for `𝒜₀` (`algA0`), `𝒜₁` (`algA1`), `𝒜_d` (`algAd`), and hybrid Algorithm 1
  (`algHybrid`).
- [CandidateRatios.lean](Papers/arxiv_2404_17711/CandidateRatios.lean): competitive ratios of `𝒜₀`, `𝒜₁`, and `𝒜_d`
  (Theorems 1–3), comparison of `𝒜_d` and `𝒜₁` (Lemma 2), and boundary counterexamples at
  `(2, 0)` and `(3, 0)`.
- [Optimality.lean](Papers/arxiv_2404_17711/Optimality.lean): lower bounds inside and outside `D(1, 1)` (Lemmas 3–4),
  optimality of Algorithm 1 (Theorem 4), existence of an optimal direct-to-segment algorithm
  (Lemma 1), Section 4 decision regions and bang-bang curve, Section 5 global bound `3`, and
  concrete non-degenerate witnesses.

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2404_17711.*`) | Notes |
| :--- | :--- | :--- |
| Offline optimum (`main.tex:267`) | `optTime`, `optTime_le_of_offline_delivery`, `exists_offline_delivery_eq_optTime` | Exact minimum over all 1-Lipschitz offline trajectories |
| Lemma 1 (`\label{lm:alg_class}`, `main.tex:275`) | `exists_directSegment_le`, `exists_optimal_directSegmentAlg` | Shortcut reduction and optimal direct-to-segment algorithm |
| Lemma 2 (`\label{lm:Ad_vs_AT}`, `main.tex:299`) | `crENN_algAd_le_crENN_algA1_iff`, `competitiveRatio_algAd_le_competitiveRatio_algA1_iff`, `crENN_algAd_le_crENN_algA1_of_mem_closedDisk` | Sharp equivalence under `0 < x, 0 < y`; see Formalization Notes (`ad_vs_a1_counterexample_three_zero`) |
| Theorem 1 (`\label{thm:CR:A0}`, `main.tex:339`) | `competitiveRatio_algA0` | Sharp formula under `y ≠ 0 ∨ x ≤ 0`; see Formalization Notes (`cr_a0_counterexample_two_zero`) |
| Theorem 2 (`\label{thm:CR:A1}`, `main.tex:366`) | `worstFailTimeA1`, `competitiveRatio_algA1` | Exact for all `(x, y) ∉ D(1, 1)` with `0 ≤ y` |
| Theorem 3 (`\label{thm:CR:Ad}`, `main.tex:449`) | `worstFailTimeAd`, `competitiveRatio_algAd`, `competitiveRatio_algAd_of_mem_halfDisk`, `competitiveRatio_algAd_of_not_mem_halfDisk` | Exact for all `(x, y) ∈ \overline{D}(1, 1)` with `0 < x` (`(x, y) ≠ (0, 0)`) |
| Algorithm 1 (`\label{alg:hybrid}`, `main.tex:579`) | `algHybrid`, `crENN_algHybrid_outside`, `crENN_algHybrid_inside` | Selects the minimum competitive ratio candidate |
| Lemma 3 (`\label{lm:lower_inside}`, `main.tex:603`) | `min_crENN_algAd_algA0_le`, `min_competitiveRatio_algAd_algA0_le` | Lower bound over all 1-Lipschitz online algorithms |
| Lemma 4 (`\label{lm:lower_outside}`, `main.tex:725`) | `min_crENN_algA1_algA0_le`, `min_competitiveRatio_algA1_algA0_le` | Lower bound over all 1-Lipschitz online algorithms |
| Theorem 4 (`main.tex:761`) | `algHybrid_optimal`, `competitiveRatio_algHybrid_le` | Optimality of Algorithm 1 for all `0 ≤ y` |
| Section 4 regions & curve (`main.tex:802-843`) | `regionA0`, `regionA1`, `regionAd`, `regions_pairwise_disjoint`, `regions_union_univ`, `bangBangCurve_eq` | Partition of `ℝ²` and separating curve equation |
| Section 5 bound `3` (`main.tex:850`) | `crENN_algA0_le_three`, `crENN_algA1_le_three`, `crENN_algHybrid_le_three` | Global upper bound `≤ 3` |

## Formalization Notes

Two boundary refinements on the collinear horizontal axis `y = 0` arise under the paper's
standing assumption `y ≥ 0` (`main.tex:181, 204`) and face-to-face co-location exchange model
(`main.tex:207`):

1. **Theorem 1 (`\label{thm:CR:A0}`, `main.tex:339-345`, `arXiv:2404.17711`)**: The derivation at
   `main.tex:337` assumes `𝒜₀` always takes delivery time `1 + √(x² + y²)`. When `y = 0` and
   `x > 0`, the straight segment from `P = (x, 0)` to `S = (0, 0)` sweeps `\overline{ST}` en
   route to `S`, so under face-to-face co-location the finisher intercepts the starter before
   reaching `S` and delivers in optimal time `Opt(x, 0, t)`. At `P = (2, 0)` (which satisfies
   `0 ≤ y`), `Papers.arxiv_2404_17711.cr_a0_counterexample_two_zero` proves under standard Lean
   axioms that `competitiveRatio (algA0 2 0) = 1`, whereas the stated closed form evaluates to
   `3`. Under the sharp condition `y ≠ 0 ∨ x ≤ 0`, `Papers.arxiv_2404_17711.competitiveRatio_algA0`
   recovers the exact stated formula; all downstream optimality results (`algHybrid_optimal`,
   Lemmas 3–4, and Lemma 1) hold unconditionally for all `y ≥ 0`.
2. **Lemma 2 (`\label{lm:Ad_vs_AT}`, `main.tex:299-301`, `arXiv:2404.17711`)**: The definition
   of `𝒜_d` (`d = (x² + y²) / (2x)`) requires `x > 0`, and on the collinear ray `y = 0, x > 2`
   (where `d = x / 2 > 1` is well-defined and `(x, 0) ∉ \overline{D}(1, 1)`), the strict
   triangle inequality in `main.tex:328` becomes an equality `A_d(t) = A₁(t) = x + 1 - 2t`.
   At `P = (3, 0)` (with `0 < 3`, `0 ≤ 0`, `d = 3/2 > 1`, and `(3, 0) ∉ \overline{D}(1, 1)`),
   `Papers.arxiv_2404_17711.ad_vs_a1_counterexample_three_zero` proves under standard Lean
   axioms that `competitiveRatio (algAd 3 0 _) = 1 = competitiveRatio (algA1 3 0)`, so
   `CR_{𝒜_d} ≤ CR_{𝒜₁}` still holds outside `\overline{D}(1, 1)`. Under the sharp condition
   `0 < x` and `0 < y`, the exact equivalence is established in
   `Papers.arxiv_2404_17711.crENN_algAd_le_crENN_algA1_iff` and
   `Papers.arxiv_2404_17711.competitiveRatio_algAd_le_competitiveRatio_algA1_iff`; the backward
   implication inside `\overline{D}(1, 1)` holds for all `0 < x` and all `y ∈ ℝ`
   (`Papers.arxiv_2404_17711.crENN_algAd_le_crENN_algA1_of_mem_closedDisk`).

Additional modeling remarks:

- For Theorem 3, `0 < x` excludes only the origin `P = S = (0, 0)` from
  `\overline{D}(1, 1)` so that `d = (x² + y²) / (2x)` is well-defined without division by zero;
  at `(0, 0)`, every online algorithm meets the starter immediately at `τ = 0` with competitive
  ratio `1` (`Papers.arxiv_2404_17711.crENN_eq_one_at_origin`).
- Competitive ratios of arbitrary online algorithms are defined in `ℝ≥0∞` (`crENN`) so that
  algorithms with unbounded delivery time have ratio `⊤` rather than real `sSup` default `0`;
  for all bounded-ratio algorithms (including `algA0`, `algA1`, `algAd`, and `algHybrid`),
  `crENN_eq_ofReal_competitiveRatio` identifies `crENN` with `ENNReal.ofReal (competitiveRatio)`.
- Theorems 2 and 3 are proved algebraically via Cauchy–Schwarz tangency and norm convexity,
  providing self-contained kernel-checked proofs of the extremum steps derived with computer
  algebra in the source preprint.
