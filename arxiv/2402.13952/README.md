# Aaronson–Ambainis Conjecture Is True For Random Restrictions (`arXiv:2402.13952`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sreejata Kishor Bhattacharya,
*Aaronson-Ambainis Conjecture Is True For Random Restrictions* (`arXiv:2402.13952v1`).

All declarations live in `namespace Papers.arxiv_2402_13952` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Aaronson-Ambainis Conjecture Is True For Random Restrictions*
- **Author(s)**: Sreejata Kishor Bhattacharya
- **Copyright**: Copyright © 2024 Sreejata Kishor Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13952v1 (`arXiv:2402.13952v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proves that the Aaronson–Ambainis conjecture holds after a random restriction of a
bounded low-degree polynomial on the Boolean hypercube: for universal constants `C₁, C₂ > 0`,
every degree-`≤ d` (`d ≥ 2`) polynomial `f : {-1, 1}^n → [0, 1]` with `Var[f] ≥ 1 / d` satisfies
`Pr_ρ[∃ i, Inf_i[f_ρ] ≥ Var[f]² / d^{C₂}] ≥ Var[f] · log d / (50 C₁ d)` under a random restriction
with survival probability `log d / (C₁ d)` (`aaronson_ambainis_for_random_restrictions`).

Along the way, the formalization proves every tool and main theorem in `main.tex` from first
principles on top of `Mathlib` and `CslibFrontier.Foundations.BooleanAnalysis`, including:

- real-valued block sensitivity `bs(f) ≤ 4 d² ≤ 6 d²` (Beals et al. 1998) and the level-1 Fourier
  `ℓ¹` bound `∑ i, |f̂({i})| ≤ 2 d²`;
- `p`-biased `(2, 4)` Bonami hypercontractivity for `p ∈ [1/4, 3/4]`, uniform `L²` truncation,
  and one-sided noise anticoncentration;
- Chebyshev–Lagrange interpolation bounds on `[-1/2, 1/2]`, Rademacher anticoncentration,
  balanced coordinate partitioning, and subcube noise anticoncentration;
- the `L²` distance bound from bounded low-degree functions (Theorem 6.1), improved Fourier tail
  and junta bounds (Theorems 6.2 and 4.2), the junta switching lemma for random restrictions
  (Theorem 6.3), the headline theorem (Theorem 6.4), and the Section 7 `(1, ε)`-sensitivity
  corollary.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_13952/Defs.lean` | Variance, restrictions, random restrictions, subcube noise, juntas, real-valued block sensitivity, `(r, ε)`-sensitivity, and Section 1 conjecture predicates |
| `Papers/arxiv_2402_13952/BlockSensitivity.lean` | Theorem 4.5 (`bs(f) ≤ 4 d² ≤ 6 d²`) and level-1 Fourier `ℓ¹` bound `∑ \|f̂({i})\| ≤ 2 d²` |
| `Papers/arxiv_2402_13952/Hypercontractivity.lean` | Lemma 5.6 (`L²` truncation), `p`-biased Bonami `(2, 4)` bound, and Lemma 5.7 (one-sided noise anticoncentration) |
| `Papers/arxiv_2402_13952/RandomRestrictions.lean` | Lemma 5.3 (repaired Chernoff tail bound + counterexample), Lemma 5.4 (variance preservation), and Lemma 5.5 (level-1 mass) |
| `Papers/arxiv_2402_13952/Tools.lean` | Lemma 5.1 (reverse Markov), Lemma 5.2 (Rademacher anticoncentration + counterexample), Lemma 5.8 (Chebyshev interpolation + counterexamples), Lemma 5.9 (noise lemma + counterexamples), and Lemma 5.10 (balanced partitioning) |
| `Papers/arxiv_2402_13952/TailBound.lean` | Remark 6.1, Theorem 6.1, Theorem 6.2 (repaired + counterexample), and Theorem 4.2 |
| `Papers/arxiv_2402_13952/MainResults.lean` | Theorem 6.3 (repaired + counterexample), Theorem 6.4 (headline theorem), Section 7 `(1, ε)`-sensitivity corollary, and concrete non-vacuity witness |

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2402_13952.*`) |
| :--- | :--- |
| Conjecture 1.2 (`conj:approxpoly`, `main.tex:88-91`) | `ApproxPolyDecisionTreeConjecture` |
| Conjecture 1.3 (`conj: AA-conj`, `main.tex:96-99`) | `AaronsonAmbainisConjecture` |
| Theorem 4.2 (`thm:improved_tail`, `main.tex:211-216`) | `improved_tail_junta` |
| Theorem 4.5 (`thm:block_sensitivity`, `main.tex:237-240`) | `blockSensitivity_le_four_mul_sq`, `blockSensitivity_le_six_mul_sq` |
| Lemma 5.1 (`lemma:reverse-markov`, `main.tex:259-265`) | `reverse_markov_weighted`, `reverse_markov_uniform`, `reverse_markov_randomRestriction` |
| Lemma 5.2 (`lemma:anticoncentration`, `main.tex:270-274`) | `rademacher_anticoncentration_ge_half`, `rademacher_anticoncentration_pos`, `not_anticoncentration_literal` |
| Lemma 5.3 (`lemma:bounded_tail`, `main.tex:280-284`) | `bounded_tail_repaired`, `not_bounded_tail_literal` |
| Lemma 5.4 (`lemma:variance_of_random_restriction`, `main.tex:307-311`) | `variance_of_random_restriction` |
| Lemma 5.5 (`lemma:level_one`, `main.tex:326-331`) | `level_one_of_random_restriction` |
| Lemma 5.6 (`lemma:BGB_biased`, `main.tex:355-364`) | `expect_sq_mul_indicator_le_ge_half`, `lemma_BGB_biased` |
| Lemma 5.7 (`lemma:hypercontractivity`, `main.tex:365-375`) | `bernoulliAverage_pow_four_le`, `noiseProb_ge_mean_ge_inv_pow`, `lemma_hypercontractivity` |
| Lemma 5.8 (`lemma:interpolation`, `main.tex:380-383`) | `chebyshev_interpolation_deriv_bound`, `not_interpolation_literal`, `not_interpolation_literal_zero_const` |
| Lemma 5.9 (`lemma:noise_lemma`, `main.tex:390-402`) | `noise_lemma_full_domain`, `noise_lemma_averaged`, `not_noise_lemma_literal_one_sided`, `not_noise_lemma_literal_fixed_subset` |
| Lemma 5.10 (`lemma:balanced_partition`, `main.tex:422-426`) | `balanced_partition`, `balanced_partition_fin` |
| Remark 6.1 (`remark:junta_approximation`, `main.tex:458-460`) | `juntaProjection`, `exists_junta_approx_iff`, `isApproxJunta_iff_exists_subset` |
| Theorem 6.1 (`theorem:main_result`, `main.tex:463-469`) | `distance_from_bounded_low_degree_explicit`, `distance_from_bounded_low_degree` |
| Theorem 6.2 (`theorem:improved_tail_bound_final`, `main.tex:565-569`) | `improved_tail_bound_final_explicit`, `improved_tail_bound_final`, `not_improved_tail_bound_final_literal` |
| Theorem 6.3 (`theorem:approx_junta`, `main.tex:591-595`) | `random_restriction_approx_junta`, `not_approx_junta_literal` |
| Theorem 6.4 (`theorem:aa_for_restrictions`, `main.tex:607-611`) | `aaronson_ambainis_for_random_restrictions`, `nonvacuity_headline_witness` |
| Section 7 sensitivity corollary (`main.tex:636`) | `sensitive_inputs_of_low_degree` |

## Formalization Notes

Every headline result of `arXiv:2402.13952` — including Theorem 4.2, Theorem 4.5, Theorem 6.1,
Theorem 6.4, and the Section 7 sensitivity corollary — holds verbatim as stated and is proved
unconditionally. Six intermediate or subsidiary statements in `main.tex` (`arXiv:2402.13952v1`)
contain minor literal discrepancies (items 1–6 below, plus a domain observation for Theorem 6.4 in
item 7); in each case, the formalization provides both a compiling counterexample to the literal
wording and the sharp repaired statement used downstream:

1. **Lemma 5.2 (`lemma:anticoncentration`, `main.tex:270-274`)**: The printed lower bound
   `Pr[∑ a_i x_i ≥ t √(∑ a_i²)] ≥ exp(-K t²)` omits the threshold restriction `t ≥ 1/2` (or a
   leading constant `≤ 1/2`). For any `K > 0` and sufficiently small `t > 0`, taking odd
   `n = 2 ⌈(K t)²⌉ + 1` with constant coefficients `a_i = 1` satisfies `|a_i| = 1 ≤ √n / (K t)`
   yet `Pr[∑ x_i ≥ t √n] ≤ 1/2 < exp(-K t²)` because the sum of an odd number of Rademacher signs
   is symmetric and never zero (`not_anticoncentration_literal`). The formalization proves both
   the `t ≥ 1/2` version with `K = 42` (`rademacher_anticoncentration_ge_half`) and the `t > 0`
   version with prefactor `1/32` (`rademacher_anticoncentration_pos`).

2. **Lemma 5.3 (`lemma:bounded_tail`, `main.tex:280-284`)**: Under a random restriction with
   survival probability `p = log d / (C d)`, the printed expectation bound
   `exp(-C log d / 8) Var[f]` is linear in `C` in the exponent, whereas a single degree-`d`
   monomial `χ_univ` retains Fourier weight `≥ p^k ≥ (log d / (C d))^(⌊log d⌋ + 1)` with
   exponent growing only logarithmically in `C`. Consequently, the literal bound fails for every
   `d ≥ 2` and sufficiently large `C` (`not_bounded_tail_literal`). The multiplicative Chernoff
   bound yields `exp(-(log C - 1) log d) Var[f]` for `C ≥ 1` (`bounded_tail_repaired`), which
   still gives arbitrarily strong inverse-polynomial decay `d^{-A} Var[f]` by taking
   `C = exp(A + 1)` and drives Theorems 6.3 and 6.4 unchanged.

3. **Lemma 5.8 (`lemma:interpolation`, `main.tex:380-383`)**: The printed statement literally reads
   "there exists a `j ∈ [k+1]` such that `p(ρ_j) ≥ a₁ / (2(k+1))`", omitting absolute values
   around `p(ρ_j)` and `a₁`. For every `k ≥ 1`, `p(x) = x - 1` has `a₁ = 1` yet `p(ρ) ≤ -1/2 < 0`
   on `[-1/2, 1/2]` (`not_interpolation_literal`), and even with `p(0) = 0` and `k ≥ 2`,
   `p(x) = x - 10 k x²` has `a₁ = 1` yet satisfies `p(x) ≤ 1 / (40 k) < 1 / (2(k+1))`
   everywhere on `ℝ`, violating the literal one-sided bound for arbitrary nodes
   `ρ : Fin (k + 1) → ℝ` (`not_interpolation_literal_zero_const`). The repaired
   Chebyshev–Lagrange interpolation theorem proves `∃ j, |a₁| / (2(k+1)) ≤ |p(ρ_j)|`
   (`chebyshev_interpolation_deriv_bound`).

4. **Lemma 5.9 (`lemma:noise_lemma`, `main.tex:390-402`)**: Under `ℓ(x₀) = ∑_{i ∈ S} f̂({i}) x₀_i ≥ γ`,
   the printed conclusion `Pr[f(z) - f(x₀) ≥ γ / (2(k+1))] ≥ 1 / ((k+1) B^k)` omits absolute
   values around `f(z) - f(x₀)` (which only appear when Lemma 5.9 is cited in Theorem 6.1 at
   `main.tex:530`). Without absolute values, the literal one-sided bound fails even when `S = univ`
   (e.g. `f(x) = x₀ + 2 x₀ x₁` at `x₀ = (false, false)`, where `f(x₀) = 3` is the global maximum
   of `f`, proved in `not_noise_lemma_literal_one_sided`), and even with absolute values it fails
   for a fixed `x₀` when `S ⊂ univ` (e.g. `f(x) = x₀ - x₀ x₁` with `S = {0}` and
   `x₀ = (false, false)`, where `f` vanishes identically on the fiber `x₁ = false`, proved in
   `not_noise_lemma_literal_fixed_subset`). The formalization proves both the full-domain
   two-sided bound on the restricted linear form (`noise_lemma_full_domain`) and the averaged
   bound over outside coordinates (`noise_lemma_averaged`).

5. **Theorem 6.2 (`theorem:improved_tail_bound_final`, `main.tex:565-569`)**: The theorem
   statement writes `θ = Var[f]² / (d^C C^k)` instead of `θ = μ² / (d^C C^k)` (as confirmed by
   the proof of Theorem 6.3 at `main.tex:600`, which substitutes `μ` rather than `Var[f]`).
   With `θ = Var[f]² / (d^C C^k)`, the linear function `f(x) = 1/2 + x₀/4 + ∑_{j=1}^m x_j/(4m)`
   for large `m` has `Var[f] ≥ 1/16`, places `{1, …, m}` outside `J` with Fourier weight
   `μ = 1/(16m) > 0`, and has zero tail above level `k ≥ d`
   (`not_improved_tail_bound_final_literal`). Replacing `Var[f]²` by `μ²` gives the sharp bound
   proved in `improved_tail_bound_final_explicit` (`C = 32000000`) and
   `improved_tail_bound_final`, which implies Theorem 4.2 (`improved_tail_junta`), Theorem 6.3,
   and Theorem 6.4.

6. **Theorem 6.3 (`theorem:approx_junta`, `main.tex:591-595`)**: The "Moreover" clause prints
   `∀ j ∈ J, Inf_j[f] ≥ Var[f]⁻² d^{-C₅}` (a typo for `Inf_j[f_ρ] ≥ Var[f]² d^{-C₅}`). For
   `n = 1` and `f(x) = 1/2 + ε · signVal(x₀)` with small `ε > 0`, `Inf_0[f] = ε²` is arbitrarily
   smaller than `Var[f]⁻² d^{-C₅} = ε⁻⁴ d^{-C₅}` while coordinate `0` survives with probability
   `p > d⁻¹` (`not_approx_junta_literal`). The repaired theorem
   (`random_restriction_approx_junta`) proves `Inf_j[f_ρ] ≥ Var[f]² d^{-C₅}` for all `j ∈ J`.

7. **Domain range for Theorem 6.4 (`main.tex:607-611`)**: Every `[0, 1]`-valued function
   satisfies `Var[f] ≤ 1/4` (`variance_le_quarter_of_mem_Icc`), so the hypothesis `Var[f] ≥ 1/d`
   is satisfiable starting at `d = 4`. The formalization proves Theorem 6.4 for all `d ≥ 2` and
   records a concrete non-degenerate joint-hypothesis witness on `Fin 4 → Bool` (4-variable
   parity, `Var[f] = 1/4`) in `nonvacuity_headline_witness`.
