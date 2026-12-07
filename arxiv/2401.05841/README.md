# On the number of iterations of the DBA algorithm (`arXiv:2401.05841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all theoretical results (Sections 1–4) of *On the number of iterations of the DBA algorithm* by Frederik Brüning, Anne Driemel, Alperen Ergür, and Heiko Röglin (`arXiv:2401.05841v1`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms. Sections 5–7 and the appendices of the paper report empirical experiments on the M5 and UCR data sets and contain no formal mathematical claims.

## Source & Attribution

- **Title**: *On the number of iterations of the DBA algorithm*
- **Author(s)**: Frederik Brüning, Anne Driemel, Alperen Ergür, and Heiko Röglin
- **Copyright**: Copyright (c) 2024 Frederik Brüning, Anne Driemel, Alperen Ergür, and Heiko Röglin
- **Source**: https://arxiv.org/abs/2401.05841 (`arXiv:2401.05841v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2401_05841` across the modules in [`Papers/arxiv_2401_05841/`](Papers/arxiv_2401_05841/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2401_05841/Defs.lean) | Point sequences (`EuclideanSpace ℝ (Fin d)`), warping paths, irredundancy, DTW cost, valid/optimal assignment maps, mean sequences, inertia, DBA runs, normalization, separation, and sign-condition components |
| [`WeakBezout.lean`](Papers/arxiv_2401_05841/WeakBezout.lean) | Proper smooth homotopy invariance of `TauCeti.degree`, complex and real Weak Bézout bounds |
| [`WarrenArrangement.lean`](Papers/arxiv_2401_05841/WarrenArrangement.lean) | Warren's connected-component bound for general-position smooth hypersurface arrangements |
| [`SingleQuadratic.lean`](Papers/arxiv_2401_05841/SingleQuadratic.lean) | Sharp connected-component bound (`≤ 6`) for a single quadratic hypersurface complement |
| [`MilnorBound.lean`](Papers/arxiv_2401_05841/MilnorBound.lean) | Milnor–Thom component bound for real degree-2 polynomial systems via critical-point counting |
| [`OleinikThom.lean`](Papers/arxiv_2401_05841/OleinikThom.lean) | Two-scale general-position reduction and **Theorem `thm:oleinik`** (`oleinik_petrovsky_thom_milnor_quadratic`) |
| [`UpperBounds.lean`](Papers/arxiv_2401_05841/UpperBounds.lean) | **Lemma `lem:cell_visit`**, **Lemma `arrangement`**, **Observation `obs:countingwarpingpaths`**, **Theorem `thm:worstcasebound`**, **Lemma `normalization`**, **Theorem `niceupperbound`**, and non-degenerate witness |
| [`GaussianConcentration.lean`](Papers/arxiv_2401_05841/GaussianConcentration.lean) | Gaussian perturbation model (`noiseMeasure`, `perturbedInstance`, `perturbedLaw`), chi-squared / Stirling tail bounds (`gaussian_vector_norm_tail`), **Lemma `normalization_2`** (`normalization_tail_bound`), and two boundary counterexamples |
| [`SmoothedAnalysis.lean`](Papers/arxiv_2401_05841/SmoothedAnalysis.lean) | **Lemma `sepep`** (`meanSeq_close_prob_le`, `separation_prob_ge`), **Lemma `prob_steps`** (`dba_smoothed_tail_bound`), **Theorem `thm:mainsmooth`** (`expected_dba_iterations_bound`), discrete **Remark** (`discrete_separation_prob_ge`), and non-degenerate witness |
| [`VattaniAutomaton.lean`](Papers/arxiv_2401_05841/VattaniAutomaton.lean) | 9-state Vattani cellular automaton running for `2^(g + 3) - 10` valid transitions |
| [`VattaniLocalGap.lean`](Papers/arxiv_2401_05841/VattaniLocalGap.lean) | Exact rational-arithmetic verification of all local squared-distance gaps and steal-cost margins |
| [`VattaniGeometry.lean`](Papers/arxiv_2401_05841/VattaniGeometry.lean) | Global 2D Vattani geometry, exact `k`-means step soundness, and **Observation `obs:instanceprop`** (`α = 80`, `β = 5 * 10⁻⁹`) |
| [`VattaniDBAAssign.lean`](Papers/arxiv_2401_05841/VattaniDBAAssign.lean) | Equal-length balanced two-sequence DBA instance, 4-state steal rule `{S2, S3, S4, S5}`, irredundancy, and copy counts |
| [`VattaniDBACenters.lean`](Papers/arxiv_2401_05841/VattaniDBACenters.lean) | `±1`-point center perturbation bound (`≤ (α / M) r_i`), perturbed nearest-center gap (`eq:Mdiffnn`), and steal-cost comparisons |
| [`LowerBound.lean`](Papers/arxiv_2401_05841/LowerBound.lean) | **Theorem `thm:assignopt`** (`vattani_dba_assignment_optimal`), strict objective decrease, **Theorem `thm:lowerbound`** (`dba_exponential_lower_bound`), and ground witness at `k = 4` |

## Paper-to-Lean Result Map

All source references point to `main.tex` (`arXiv:2401.05841v1`).

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2401_05841.*`) | Notes |
| :--- | :--- | :--- |
| Preliminaries & DBA (§1.2–1.3, L137–175) | `PointSeq`, `WarpingPath`, `warpingCost`, `AssignmentMap`, `meanSeq`, `totalWarpingDist`, `inertia`, `DBARun` | Exact Euclidean `ℝ^d` model; inertia identity `totalWarpingDist_eq_inertia_add` |
| Definition (semi-algebraic sets, L185–189) | `polySignVector`, `signConditionSet`, `signConditionComponents` | Topological connected components of realizable sign conditions |
| Theorem `thm:oleinik` (L192–194) | `oleinik_petrovsky_thom_milnor_quadratic` | Proved unconditionally under standard Lean axioms (`C * (2N)^s`) |
| Lemma `lem:cell_visit` (L217–219) | `dba_cell_visit_at_most_once`, `dba_steps_le_signConditionComponents` | Strict injectivity on visited components of `warpingDiffFamily X` |
| Lemma `arrangement` (L232–234) | `warpingDiffFamily_components_bound` | `O((2n |W*_{m,k}|²)^(dk))` components over irredundant paths |
| Observation `obs:countingwarpingpaths` (L236–238) | `card_irredundantWarpingPaths_le_choose`, `card_irredundantWarpingPaths_le` | Exact count on `irredundantWarpingPaths`; see Formalization Notes |
| Theorem `thm:worstcasebound` (L246–248) | `dba_worstcase_iterations_bound`, `dbaMaxSteps_le_exp_bound` | Worst-case bound `O((2n)^(dk) C(m+k-2, m-1)^(2dk))` |
| Lemma `normalization` (L264–266) | `inertia_le_of_isNormalized` | `inertia X α ≤ B * n * (m + k)` |
| Theorem `niceupperbound` (L273–276) | `dba_steps_le_of_normalized_separated`, `dbaMaxSteps_le_of_normalized_separated` | `T ≤ B * (m + k) / ε` |
| Gaussian tail bound (L314) | `gaussian_vector_norm_tail` | `ℙ(‖Y‖ ≥ u σ √d) ≤ exp(1 - u²/2)` for all `d ≥ 1`, `u ≥ 0` |
| Lemma `normalization_2` (L309–315) | `normalization_tail_bound` | Proved for `(2 ≤ d ∧ 2 ≤ nm) ∨ (1 ≤ d ∧ 3 ≤ nm)`; see Formalization Notes |
| Lemma `sepep` (L317–336) | `meanSeq_close_prob_le`, `separation_prob_ge` | `(nm √ε / σ)^d` and `1 - m^(4n) (nm √ε / σ)^d` |
| Lemma `prob_steps` (L339–348) | `dba_smoothed_tail_bound` | Explicit constant `a₁ = 224` for all `d ≥ 2`, `1 ≤ k ≤ m`, `s ≥ 1` |
| Theorem `thm:mainsmooth` (L301–304, L351–363) | `expected_dba_iterations_bound` | `O(n² m^(8n/d + 6) d⁴ k⁶ (ln(nm))⁴ / σ²)` for all `d ≥ 2`, `1 ≤ n`, `1 ≤ m`, `1 ≤ k` |
| Remark (discrete centers, L366–368) | `discrete_separation_prob_ge` | `1 - C(nm, 2) * (nm √ε / σ)^d` |
| Observation `obs:instanceprop` (L452–462) | `vattani_instance_prop_one`, `vattani_instance_prop_two` | Explicit constants `α = 80`, `β = 5 * 10⁻⁹` |
| Theorem `thm:assignopt` (L471–473) | `vattani_dba_assignment_optimal`, `vattani_dba_strict_decrease` | Optimal DBA assignment and strict objective decrease for `M > 4α/β + 4α²/β²` |
| Theorem `thm:lowerbound` (L528–530) | `dba_exponential_lower_bound` | Planar `n = 2` instance with `m = Θ(k)` and `≥ 2^(k/2)` iterations for all `k ≥ 4` |

## Formalization Notes

During formalization of `arXiv:2401.05841v1`, a small number of edge-case conditions and proof details in `main.tex` required clarification or sharpening; all headline theorems hold unconditionally as stated (with the boundary caveats below):

1. **Irredundant warping paths in Observation `obs:countingwarpingpaths` (`main.tex:236-242`) and Lemma `lem:cell_visit`**: The proof notes that replacing an L-turn `(i, j) → (i + 1, j) → (i + 1, j + 1)` (or `(i, j) → (i, j + 1) → (i + 1, j + 1)`) by a diagonal step drops a nonnegative squared-distance term. When the omitted term happens to be `0` (i.e., the repeated input and center points coincide), both the L-turn path and the diagonal path achieve the optimal cost, so the raw set of all cost-minimizing paths can exceed `C(m + k - 2, m - 1)`. This is witnessed by `Papers.arxiv_2401_05841.nonunique_optimal_warpingPaths_counterexample` (`UpperBounds.lean`), which exhibits a `2 × 2` (`m = k = 2`, `d = 1`) instance `γ₁ = γ₂ = (0, 0)` where all `3` Delannoy warping paths (exceeding `C(2, 1) = 2`) attain optimal cost `0`. Breaking ties in favor of diagonal (irredundant) warping paths (`WarpingPath.IsIrredundant`) always preserves optimality (`exists_irredundant_isOptimalWarpingPath`), and requiring `run.IsIrredundant` on the computed optimal steps `j = 1, ..., T` (leaving the initial assignment `π₀` arbitrary) in Lemma `lem:cell_visit` (`dba_cell_visit_at_most_once`, `dba_steps_le_signConditionComponents`) recovers the exact count `|irredundantWarpingPaths m k| ≤ C(m + k - 2, m - 1)` (`card_irredundantWarpingPaths_le_choose`, `card_irredundantWarpingPaths_le`) and Theorem `thm:worstcasebound` (`dba_worstcase_iterations_bound`).

2. **Boundary cases of Lemma `normalization_2` (`main.tex:309-315`)**: As stated without a lower bound on `nm` or `d`, the inequality `ℙ(max_{i,j} ‖X_{i,j}‖ ≥ √d + t σ √(2 d ln(nm))) ≤ exp(1 - t²)` does not hold in two small-parameter edge cases:
   - When `n = m = 1`, `ln(nm) = 0`, so the radius reduces to `√d` independent of `t`; `Papers.arxiv_2401_05841.normalization_2_counterexample_nm_one` (`GaussianConcentration.lean`) verifies that at `d = 2, σ = 1, X' = 0, t = 2`, the LHS is `exp(-1) > exp(-3)`.
   - When `d = 1` and `n * m = 2`, `2 ln 2 < 2` causes the Gaussian tail decay `exp(-t² ln 2)` to beat `exp(1 - t²)` for sufficiently large `t`; `Papers.arxiv_2401_05841.normalization_2_counterexample_d1_nm2` (`GaussianConcentration.lean`) verifies this strictly at `σ = 1, X' = 0, t = 10`.
   For all other parameter regimes — namely `(2 ≤ d ∧ 2 ≤ n * m)` or `(1 ≤ d ∧ 3 ≤ n * m)` — `normalization_tail_bound` holds for every `t ≥ 0`. Lemma `prob_steps` (`dba_smoothed_tail_bound`) holds for all `d ≥ 2`, `n ≥ 1`, `m ≥ 1`, `1 ≤ k ≤ m`, and Theorem `thm:mainsmooth` (`expected_dba_iterations_bound`) holds unconditionally for all `d ≥ 2`, `n ≥ 1`, `m ≥ 1`, `k ≥ 1` (without assuming `k ≤ m` or excluding `n = m = 1`, since `dbaMaxSteps k X = 0` identically whenever `m = 1`).

3. **Counting nonempty contiguous intervals in Lemma `sepep` (`main.tex:332-334`)**: For a sequence of length `m`, a nonempty contiguous index interval `[a, b]` (`1 ≤ a ≤ b ≤ m`) has `C(m + 1, 2) = m(m + 1)/2` choices (including singleton intervals `a = b`), rather than `C(m, 2)`. Since `C(m + 1, 2) ≤ m²` for all `m ≥ 1`, the final bound `m^(4n)` in Lemma `sepep` holds verbatim (`separation_prob_ge`).

4. **Proof-step constants and exponents in Lemma `prob_steps` and Theorem `thm:mainsmooth` (`main.tex:345-361`)**:
   - In the proof of Lemma `prob_steps` (`main.tex:345-346`), setting `t = √(1 + ln((2n)^(dk) 2^(8mdk²)))` (instead of `2 ln(...)`) yields the product failure bound `s^(-d/2) + (2n)^(-dk) 2^(-8mdk²)` and `B = O(m d² k² (ln(nm))²)` (without a spurious `σ²` factor in `B`, since `√d` is independent of `σ ≤ 1`).
   - Using `m + k ≤ 2 m k` (valid for all `m, k ≥ 1` without requiring `k ≤ m`), this sharpened intermediate product-form bound (proved internally in `SmoothedAnalysis.lean` with `K_tight = 112 n² m^(8n/d + 4) d² k³ (ln(nm))² / σ²`) immediately implies both Lemma `prob_steps` (`main.tex:340-342`) as stated and Theorem `thm:mainsmooth` (`main.tex:301-304`) for all `k ≥ 1` with the exact stated exponents `n² m^(8n/d + 6) d⁴ k⁶ (ln(nm))⁴ / σ²` (avoiding the slips at `main.tex:354-357`, where `1/σ²` was omitted from `K`, `2^(-8mdk²)` was written as `m^(-8mdk²)`, and the sum `(2n)^(-dk) + m^(-8mdk²)` replaced the product).

5. **Minor construction and arithmetic details in Section 4 (`main.tex:444-526`)**:
   - In Vattani's 2D gadget geometry (`VattaniLocalGap.lean`), `main.tex` Table 1 prints `R_i = 1.25 r_i` and `r_i ≈ 40.41608 r_{i-1}`, whereas `VattaniLocalGap.lean` uses Vattani (2011)'s exact values `R_i = 1.025 r_i` (`vRfacQ = 41 / 40`) and `vRhoQ = 49.28544`, which yield exact positive rational gaps (`≥ 2 × 10⁻⁶ r_i²`) across all 81 adjacent state pairs.
   - In the boundary-reassignment rule (`main.tex:466`), choosing the single stolen point on `γ₂` by minimizing the *extra squared-distance cost* `‖c_j - p‖² - ‖c_{owner(p)} - p‖²` (rather than raw `‖c_j - p‖`) handles state `S3 → S4` cleanly (`local_excess_S4_gap` in `VattaniLocalGap.lean`) and matches the exact excess formula in `main.tex:507`.
   - At `main.tex:516`, the prose inequality `(a - b)² > a² - b²` for `a > b > 0` has its direction reversed; the correct direction `a² - b² ≥ (a - b)²` (used in `LowerBound.lean`) is what the proof actually uses to deduce `Δ_±(j) ≥ (β - 2α/M)² r_i²`.
