# Formalization of *Good bounds for sets lacking skew corners* (`arXiv:2404.07180v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Luka Milićević's paper *Good bounds for sets lacking skew corners* (`arXiv:2404.07180v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Good bounds for sets lacking skew corners*
- **Author(s)**: Luka Milićević
- **Copyright**: Copyright © 2024 Luka Milićević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07180 (`arXiv:2404.07180v2`, version `arXiv:2404.07180v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, intermediate lemmas, propositions, and theorems from `main.tex` (`arXiv:2404.07180v2`) are formalized inside `namespace Papers.arxiv_2404_07180` on canonical `Mathlib` and `PaperLib` carriers (`AddChar.bohrFinset`, `ZMod.stdAddChar`, `IsCornerFree`, `ThreeAPFree`):

- **Theorem 1 (`mainthm`, `MainTheorem.lean`)**: There exists an absolute constant `c > 0` such that every skew-corner-free subset `A ⊆ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n` satisfies `(#A : ℝ) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2`.
- **Corollary 2 (`nonbinsys` and `nonbinsys_all`, `MainTheorem.lean`)**: Combines `mainthm` with a self-contained proof of the 1D Kelley–Meka Roth bound (`roth_kelley_meka_bound` and `roth_kelley_meka_bound_all`, `KelleyMeka1D.lean`) and Varnavides supersaturation (`exists_many_threeAP_of_roth_bound`, `KelleyMeka1DSifting.lean`) to prove `(#B : ℝ) ≤ Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ)` for sets `B ⊆ [1, n]` lacking non-trivial six-point configurations `(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)` (for `n ∉ {2, 3}`, or unconditionally for all `n : ℕ` with prefactor `2`).
- **Proposition 11 (`densincprop`, `DensityIncrementExact.lean`; constructive six-step form `density_increment_sub` and `exists_density_increment_sub_const`, `DensityIncrement.lean`)**: Exact density increment on regular chordal Bohr sets with radius bound `B.radius * Real.exp (-d') / d ^ 3` directly on `X ∩ ({x₀} + B'.carrier)` under the sole necessary radius hypothesis `B.radius ≤ 2`, together with the constructive six-step form and explicit cyclic-group iteration `skewCornerFree_zmod_bound`.

Several quantitative side hypotheses omitted in the informal statements of `arXiv:2404.07180v2` (`n ∉ {2, 3}` in Corollary 2, `ρ ≤ 2π` in Lemma 3(ii), `λ ≤ 1` in Corollary 6, `ε ≤ 1` and `ρ ≤ 2` in Theorem 7, `2 ≤ r` and `ε ≤ 1` in Lemma 10, and `B.radius ≤ 2` in Proposition 11) are documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples.

## Module Structure

| Module | Summary of Contents | Source Correspondence |
| :--- | :--- | :--- |
| `Papers/arxiv_2404_07180.lean` | Root entry point exporting all modules below | — |
| [`Defs.lean`](Papers/arxiv_2404_07180/Defs.lean) | `IsSkewCorner`, `IsSkewCornerFree`, `HasSixPointConfig`, `IsSixPointConfigFree`, `BohrSet`, `finAvg`, `gridNorm`, `vsInner`, `vsNorm`, `vsNorm_eq_gridNorm` | Sections 1, 2.1, 2.3 |
| [`BohrRegularity.lean`](Papers/arxiv_2404_07180/BohrRegularity.lean) | Bohr subadditivity, size and doubling bounds, Bourgain regularity, change-of-variables lemmas, translate averaging, and counterexamples | Section 2.1 (Lemmas 3–5, Cor. 6) |
| [`GowersHolder.lean`](Papers/arxiv_2404_07180/GowersHolder.lean) | Finite `L^p`, grid-norm and vertical-segments Gowers–Hölder inequalities, Kelley–Meka binomial inequality, and counterexamples | Section 2.3 (Props. 8–9, Lemma 10) |
| [`AlmostPeriodicitySampling.lean`](Papers/arxiv_2404_07180/AlmostPeriodicitySampling.lean) | Finite-abelian DFT orthogonality, chordal subadditivity, Croot–Sisask centered `L^{2p}` moments, iterated-difference smoothing | Section 2.2 (Theorem 7 preliminaries) |
| [`AlmostPeriodicityChang.lean`](Papers/arxiv_2404_07180/AlmostPeriodicityChang.lean) | Smoothed convolution shift bounds and smooth relative Chang spectral spanning lemma | Section 2.2 (Theorem 7 spectral core) |
| [`AlmostPeriodicity.lean`](Papers/arxiv_2404_07180/AlmostPeriodicity.lean) | Bohr almost-periodicity (`almost_periodicity`, `almost_periodicity_sub`) and sharpness counterexamples | Section 2.2 (Theorem 7) |
| [`Imbalance.lean`](Papers/arxiv_2404_07180/Imbalance.lean) | Column dichotomy, Bohr regularization, starting bounds (`starting_bounds`), and imbalance (`step2_imbalance`) | Section 3, Steps 1–2 (Claim 12) |
| [`Sifting.lean`](Papers/arxiv_2404_07180/Sifting.lean) | Unbalancing (`step3_unbalancing`) and dependent-random-choice sifting (`step4_sifting`) | Section 3, Steps 3–4 |
| [`DensityIncrementSteps.lean`](Papers/arxiv_2404_07180/DensityIncrementSteps.lean) | Almost-periodicity application (`step5_almost_periodicity`), increment extraction (`step6_extract_increment`), `densIncConst` | Section 3, Steps 5–6 |
| [`DensityIncrementBridge.lean`](Papers/arxiv_2404_07180/DensityIncrementBridge.lean) | Product density bound `alpha_mul_delta_le_of_isSkewCornerFree`, tight dichotomy, relaxed imbalance bridge | Section 3, Steps 1–2 |
| [`DensityIncrementScaling.lean`](Papers/arxiv_2404_07180/DensityIncrementScaling.lean) | Parameter choices and scaling inequalities for `r, r', κ, μ, ν, μ₀, d'` | Section 3 (Prop. 11 bounds) |
| [`DensityIncrement.lean`](Papers/arxiv_2404_07180/DensityIncrement.lean) | Constructive six-step increment (`density_increment_sub`, `exists_density_increment_sub_const`), density cap, and `not_density_increment_unbounded_radius` | Section 3 (Prop. 11) |
| [`KelleyMeka1DSifting.lean`](Papers/arxiv_2404_07180/KelleyMeka1DSifting.lean) | 1D Kelley–Meka Steps 1–4 (`km1d_sifting_or_increment`), Varnavides supersaturation, Corollary 2 reduction, `n ∈ {2, 3}` disproofs | Section 1 (Cor. 2) & 1D KM |
| [`KelleyMeka1D.lean`](Papers/arxiv_2404_07180/KelleyMeka1D.lean) | 1D Kelley–Meka density increment and Roth bounds (`roth_kelley_meka_zmod`, `roth_kelley_meka_bound`, `roth_kelley_meka_bound_all`) | Section 1 (Cor. 2 prerequisite) |
| [`MainTheorem.lean`](Papers/arxiv_2404_07180/MainTheorem.lean) | Cyclic-group iteration (`skewCornerFree_zmod_bound`), `mainthm`, `nonbinsys`, `nonbinsys_all`, and non-vacuity witnesses | Section 1 (Thm. 1, Cor. 2) & Section 3 |
| [`DensityIncrementExact.lean`](Papers/arxiv_2404_07180/DensityIncrementExact.lean) | Exact Proposition 11 (`densincprop`) on `X ∩ ({x₀} + B'.carrier)` with `B.radius * exp(-d') / d^3` radius bound | Section 3 (Prop. 11) |

## Formalization Notes

### Statement Boundary & Formalization Notes (`arXiv:2404.07180v2`)

All formalization notes below refer strictly to the compiled source `main.tex` (`arXiv:2404.07180v2`). Every item is paired with a compiling Lean 4 counterexample on the canonical carriers showing why the additional boundary condition is needed, together with the repaired theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Corollary 2 (`main.tex:266–271`) — small-interval exceptions at `n ∈ {2, 3}`.**
   - *Source claim*: For all `n` and every `B ⊆ [n]` containing no non-trivial six-point configuration `(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)`, `|B| ≤ exp(-c' log^{c'} n) n` for an absolute constant `c' > 0`.
   - *Boundary discrepancy*: When `n = 2` or `n = 3`, the full interval `B = Finset.Icc (1 : ℤ) n` is already six-point-configuration-free (`y = 0 ∨ a = 0` for every configuration contained in `[n]`), yet `#B = n > Real.exp (-c' * (Real.log n) ^ c') * n` for every `c' > 0`.
   - *Formalized counterexamples*: `not_cor2_bound_n_eq_two` and `not_cor2_bound_n_eq_three` (`Papers/arxiv_2404_07180/KelleyMeka1DSifting.lean`).
   - *Repairs*: `nonbinsys` (adding `n ≠ 2`, `n ≠ 3`) and `nonbinsys_all` (holding for all `n : ℕ` with prefactor `2`, matching the paper's asymptotic statement) in `Papers/arxiv_2404_07180/MainTheorem.lean`.

2. **Lemma 3(ii) (`main.tex:304`) — bounded radius `ρ ≤ 2π` in the Bohr size estimate.**
   - *Source claim*: For any Bohr set `B = Bohr(Γ, ρ)` of rank `d` (where the preceding definition allows arbitrary `ρ ≥ 0`), `|B| ≥ (ρ / (2π))^d N`.
   - *Boundary discrepancy*: Because chordal distances `‖stdAddChar (r * x) - 1‖` never exceed `2`, any radius `ρ > 2π` makes `(ρ / (2π))^d N > N ≥ #B.carrier`.
   - *Formalized counterexample*: `BohrSet.not_card_carrier_ge_unbounded_radius` on `ZMod 2` with `Γ = {1}` and `ρ = 7` (`Papers/arxiv_2404_07180/BohrRegularity.lean`).
   - *Repairs*: `BohrSet.card_carrier_ge_min` (proving `(min 1 (ρ / (2 * Real.pi))) ^ B.rank * N ≤ #B.carrier` for all `ρ ≥ 0`) and `BohrSet.card_carrier_ge` (assuming `B.radius ≤ 2 * Real.pi`) in `Papers/arxiv_2404_07180/BohrRegularity.lean`.

3. **Corollary 6 (`main.tex:357–359`) — dilation bound `λ ≤ 1`.**
   - *Source claim*: Assuming `λ, ε > 0`, `λ ≤ ε / (200 d)`, and `S ⊆ B_λ` nonempty, there exists a translate `t + S ⊆ B` with `𝔼_{x ∈ t + S} f(x) ≥ c - ε`.
   - *Boundary discrepancy*: When `ε ≥ 200 d`, the hypothesis `λ ≤ ε / (200 d)` allows `λ > 1`, so `#S` can strictly exceed `#B.carrier`, making any translate containment `{t} + S ⊆ B.carrier` impossible.
   - *Formalized counterexample*: `BohrSet.not_exists_translate_subset_of_gt_one` on `ZMod 5` with `B = Bohr({1}, 1)`, `λ = 2`, `ε = 400`, and `S = (B.dilate 2).carrier` (`Papers/arxiv_2404_07180/BohrRegularity.lean`).
   - *Repair*: `BohrSet.exists_translate_finAvg_ge` (adding `lam ≤ 1`) in `Papers/arxiv_2404_07180/BohrRegularity.lean`.

4. **Theorem 7 (`main.tex:371–376`) — upper bounds `ε ≤ 1` and `B^{(2)}.radius ≤ 2`, plus nonemptiness of `Y, Z`.**
   - *Source claim*: For arbitrary `ε > 0`, regular Bohr sets `B^{(1)}, B^{(2)}` of rank `d` and `B^{(2)}` of radius `ρ`, and subsets `Y ⊆ B^{(1)}`, `Z ⊆ B^{(2)}` of densities `β, γ`, constructs regular `B' ⊆ B^{(2)}` of radius `≥ ρ ε β / (24 d^3 d')` with `d' ≤ O(ε^{-4} log^3(2β^{-1}) log(2γ^{-1}))` and convolution error `≤ ε β γ`.
   - *Boundary discrepancy*: Omitting `ε ≤ 1` or `B^{(2)}.radius ≤ 2` forces `B'.radius ≥ 2` and hence `B'.carrier = Finset.univ`, refuting `B' ⊆ B^{(2)}` (when `ε` is large) or the `≤ ε β γ` error bound (when `ρ` is large). Moreover, nonemptiness of `Y` and `Z` is required so `β⁻¹` and `γ⁻¹` are non-totalized.
   - *Formalized counterexamples*: `not_almost_periodicity_unbounded_eps` and `not_almost_periodicity_unbounded_radius` on `ZMod 5` (`Papers/arxiv_2404_07180/AlmostPeriodicity.lean`).
   - *Repair*: `almost_periodicity` and `almost_periodicity_sub` (adding `ε ≤ 1`, `B₂.radius ≤ 2`, `Y.Nonempty`, `Z.Nonempty`) in `Papers/arxiv_2404_07180/AlmostPeriodicity.lean`.

5. **Lemma 10 (`main.tex:430–431`, citing Kelley–Meka) — hypotheses `r ≥ 2` and `ε ≤ 1`.**
   - *Source claim*: States `∑_{d even, r ≤ d ≤ r'} C(r', d) ε^d ≥ (1 + ε/2)^{r'}` for all positive integers `1 ≤ r ≤ r'` and `ε > 0` with `r' ≥ 2 ε⁻¹ r`.
   - *Boundary discrepancy*: At `r = 1`, the omitted `d = 0` term leaves the sum strictly below `(1 + ε/2)^{r'}` (including at `ε = 1/32, r' = 64` as in Step 3); when `ε > 1` (e.g. `r = r' = 3, ε = 2`), `[r, r']` contains no even integers (`0 < 8`).
   - *Formalized counterexamples*: `not_kelleyMeka_binomial_ineq_r_eq_one_half`, `not_kelleyMeka_binomial_ineq_r_eq_one_thirty_two`, and `not_kelleyMeka_binomial_ineq_eps_gt_one` (`Papers/arxiv_2404_07180/GowersHolder.lean`).
   - *Repair*: `kelleyMeka_binomial_ineq` (adding `2 ≤ r` and `ε ≤ 1`, both satisfied in Step 3 where `r ≥ 2 ^ 30` and `ε = 1 / 32`) in `Papers/arxiv_2404_07180/GowersHolder.lean`.

6. **Proposition 11 (`main.tex:437–446`) — bounded radius `B.radius ≤ 2`.**
   - *Source claim*: Assumes a regular Bohr set `B` of rank `d` and arbitrary radius `ρ`, and asserts `B'.radius ≥ ρ exp(-d') / d^3` after the density increment step.
   - *Boundary discrepancy*: Omitting `B.radius ≤ 2` allows a rank-`1` regular Bohr set `Bohr({1}, ρ)` with `B.carrier = ZMod N` for arbitrarily large `ρ`, forcing `B'.radius ≥ 2` and `B'.carrier = ZMod N`, which prevents any relative density increment on column-uniformized Behrend-sphere skew-corner-free sets.
   - *Formalized counterexample*: `not_density_increment_unbounded_radius` on `ZMod (32 ^ 120)` (`Papers/arxiv_2404_07180/DensityIncrement.lean`).
   - *Repairs*: `densincprop` (`Papers/arxiv_2404_07180/DensityIncrementExact.lean`) proves the exact Proposition 11 conclusion (with radius bound `B.radius * Real.exp (-d') / d ^ 3` directly on `X ∩ ({x₀} + B'.carrier)`) under the sole added boundary hypothesis `B.radius ≤ 2`, while `density_increment_sub` and `exists_density_increment_sub_const` (`Papers/arxiv_2404_07180/DensityIncrement.lean`) give the constructive six-step form (with subset `X' ⊆ X ∩ ({x₀} + B'.carrier)` and radius bound `B.radius * Real.exp (-d') / (2 * d) ^ d'`) used in the iteration of Theorem 1.
