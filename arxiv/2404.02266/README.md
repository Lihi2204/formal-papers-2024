# Tracking the Mean of a Piecewise Stationary Sequence (`arXiv:2404.02266v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ghurumuruhan Ganesan, *"Tracking the Mean of a Piecewise Stationary Sequence"*, `arXiv:2404.02266` (version `arXiv:2404.02266v1`).

## Formalization Notes

The notes below record the statement discrepancies identified when formalizing Ghurumuruhan Ganesan, *"Tracking the Mean of a Piecewise Stationary Sequence"*, `arXiv:2404.02266v1` (`mean_track_sub.tex`), together with their compiling Lean 4 counterexamples in [Counterexample.lean](Papers/arxiv_2404_02266/Counterexample.lean) and repaired formalizations.

---

### 1. Asymptotic Threshold `t ≥ t₀` in Theorem 1

- **Source location**: `mean_track_sub.tex` (`arXiv:2404.02266v1`), Section 2, Theorem 1, Eq. (2.16) (lines 442–448).
- **Note**: Theorem 1 is stated without an explicit lower threshold `t ≥ t₀` on the time horizon `t`, whereas its proof in Section 3 (lines 469, 475, 477, 487, 490, 506, 580) invokes asymptotic inequalities "for all `t` large". For small values of `t`, the event `E_good` need not hold with probability at least `1 - exp(-t^θ)`.
- **Counterexample (`Papers.arxiv_2404_02266.thm_seq_unrepaired_false`)**: Fix `γ₀ = 3/4`, `μ₀ = 1/100`, `β = 1/4`, `γ = 1/2`, and `δ = 1/8`. For any `b, θ > 0`, take `t = 4`, `M = 2`, `s₁ = 1 < s₂ = 4` (so `s₂ - s₁ = 3 ≥ 4^(3/4)`), i.i.d. rewards `X_j ~ Bernoulli(1/100)` (`m₁ = 1/100`), and independent sampling indicators `Z_j ~ Bernoulli(j^(-1/4))`. On the cylinder event `{Z₃ = 1, X₁ = 0, X₂ = 0, X₃ = 0}`, which has probability
  $$\mathbb{P}(Z_3 = 1, X_1 = X_2 = X_3 = 0) = 3^{-1/4}\left(\frac{99}{100}\right)^3 \geq \frac{3}{4}\left(\frac{99}{100}\right)^3 = \frac{2910897}{4000000} > \frac{1}{2},$$
  the sampling index `3` satisfies `T(l) = 3` for `l = #({j ≤ 3 : Z_j = 1}) ∈ {1, 2, 3}`, so `s₁ + t^γ = 3 ≤ T(l) < 4 = s₂`. Since `X_{T(1)} = \dots = X_{T(l)} = 0`, the recursive weighted average satisfies `Y_l = 0` and
  $$|Y_l - m(1)| = \frac{1}{100} > \frac{1/100}{4^b}$$
  for every `b > 0`. Hence `ℙ(E_good) ≤ 1 - 2910897/4000000 < 1/2 < 1 - e^(-1) < 1 - exp(-4^θ)` for every `θ > 0`.
- **Amended formalization**: `Papers.arxiv_2404_02266.thm_seq` in [MainTheorem.lean](Papers/arxiv_2404_02266/MainTheorem.lean) states the tracking guarantee `ℙ(E_good) ≥ 1 - exp(-t^θ)` for all `t ≥ t₀`, where `t₀ ≥ 2` is an explicit threshold determined by `(γ₀, μ₀, β, γ, δ)`.

---

### 2. Exponent in Known-Transition Tracking Bound (Eq. (2.14))

- **Source location**: `mean_track_sub.tex` (`arXiv:2404.02266v1`), Section 2, Eqs. (2.11) and (2.14) (lines 405–421).
- **Note**: In Eq. (2.11), the conditional deviation bound for the known-transition average `R_l` is established as
  $$\mathbb{P}_{\omega}\left(|R_l - m(k)| \geq \epsilon m(k)\right) \leq 2\exp\left(-C_4 C_1 \epsilon^2 t^{\gamma - \beta}\right).$$
  Substituting `ε = t^(-b)` gives `ε² t^(γ - β) = t^(γ - β - 2b)`. However, Eq. (2.14) (line 419) writes `t^(γ(1 - β) - 2b)` in the third error term, and line 421 concludes convergence to `1` for `b < γ(1 - β)/2`. Since `0 < β < γ < γ₀ ≤ 1`, we have `γ - β < γ(1 - β)` strictly, so for any `b` in the non-empty interval `((γ - β)/2, γ(1 - β)/2)`, the exponent `γ(1 - β) - 2b` is positive while `γ - β - 2b` is negative.
- **Counterexample (`Papers.arxiv_2404_02266.known_transitions_f_good_unrepaired_false`)**: Take `γ₀ = 3/4`, `μ₀ = 1/2`, `β = 1/4`, `γ = 1/2`, and `b = 5/32 ∈ (1/8, 3/16)`, so `γ - β - 2b = -1/16 < 0` while `γ(1 - β) - 2b = 1/16 > 0`. Given any constants `C₁, C₂, C₃, C₄ > 0` and any threshold `t₀`, take `t = 2^(32n)` with `n ≥ max(5, t₀, ...)` sufficiently large, `M = 3`, `s₁ = 1`, `s₂ = 2^(28n)`, `s₃ = t`, i.i.d. rewards `X_j ~ Bernoulli(1/2)`, and independent sampling indicators `Z_j ~ Bernoulli(j^(-1/4))`. On the window `I₂ = [s₂, s₂ + 2^(16n)]`, the sample count `N = #(ℰ(t) ∩ I₂)` has expectation between `2^(8n)` and `2 · 2^(9n)`, and the subsequent interval `J₂ = [s₂ + 2^(16n) + 1, s₂ + 2 · 2^(16n)]` contains at least one sample with high probability, so `ℙ(1 ≤ N ≤ 4 · 2^(9n), ℰ(t) ∩ J₂ ≠ ∅) ≥ 1/2`. Conditional on any such realization of `ℰ(t)`, `R_l` for `T(l) ∈ J₂` is the average of `N` independent `Bernoulli(1/2)` variables, whose standard deviation `1/(2√N) ≥ 1/(4 · 2^(9n/2))` strictly exceeds the tolerance `m₂ / t^b = 1/(2 · 2^(5n))` for `n ≥ 5`. By the fourth-moment Paley–Zygmund inequality (`paley_zygmund_rademacher`), `ℙ(F_goodᶜ) ≥ (1/2) · (3/16) = 3/32`, i.e., `ℙ(F_good) ≤ 29/32`, whereas the lower bound in Eq. (2.14) with exponent `γ(1 - β) - 2b = 1/16 > 0` exceeds `1 - 3/33 = 10/11 > 29/32`.
- **Amended formalization**: `Papers.arxiv_2404_02266.known_transitions_tracking_bound` and `Papers.arxiv_2404_02266.known_transitions_tracking` in [KnownTransitions.lean](Papers/arxiv_2404_02266/KnownTransitions.lean) use the exponent `γ - β - 2b` resulting from `ε = t^(-b)` in Eq. (2.11), yielding `ℙ(F_good) ≥ 1 - exp(-t^θ)` for `0 < b < (γ - β)/2` and all sufficiently large `t`.

## Source & Attribution

- **Title**: *Tracking the Mean of a Piecewise Stationary Sequence*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2024 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02266 (`arXiv:2404.02266v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

All compiled mathematical statements in `mean_track_sub.tex` (`arXiv:2404.02266v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two statement discrepancies repaired and witnessed by compiling counterexamples as documented in `## Formalization Notes`:

1. **Asymptotic horizon threshold (`t ≥ t₀`)**: Theorem 1 (Eq. (2.16)) is formalized with an explicit threshold `t₀ ≥ 2` matching Section 3's asymptotic arguments (`"for all t large"`), accompanied by a counterexample showing that the literal `t ≥ 1` reading fails at `t = 4`.
2. **Known-transition concentration exponent (`γ - β - 2b`)**: Section 2's known-transition tracking probability bound (Eq. (2.14)) is formalized with the exact exponent `γ - β - 2b` (valid for `b < (γ - β)/2`) rather than `γ(1 - β) - 2b`, accompanied by a counterexample on `t = 2^(32n)` with `b = 5/32`.

## Module & Section Mapping

- [Defs.lean](Papers/arxiv_2404_02266/Defs.lean) *(Section 2 & Section 3)*:
  - `samplingSet`, `nthElem`, `samplingTime`: random sampling set `ℰ(t) = {1 ≤ j ≤ t : Z_j = 1}` and strictly increasing sampling times `T(1) < ... < T(w)`.
  - `epochSamplingSet`, `knownEpochAvg`: epoch sampling window `ℰ_{k,γ}(t)` and known-transition estimator `R_l` (Eq. (2.6)).
  - `weightAlpha`, `weightedAvg`, `weightTheta`: recursive weights `α_l = 1 - l^(-δ)`, recursive estimator `Y_l` (Eq. (2.15)), and linear expansion coefficients `θ_{j,l}` (Eq. (3.8)).
  - `trackingGoodEvent`: sample-count and relative tracking accuracy event `E_good` / `F_good` (Eqs. (2.12)–(2.13)).
- [Estimates.lean](Papers/arxiv_2404_02266/Estimates.lean) *(Section 2 & Section 3 analytic estimates)*:
  - Power-sum integral comparisons (`sum_rpow_neg_ge`, `sum_rpow_neg_le`, Eq. (3.1)), forgetting product estimates (`prod_one_sub_rpow_neg_le_exp`, `sum_weightTheta_prefix_le_exp`, Eq. (3.10)), squared-weight sums (`sum_weightTheta_sq_le`, Eq. (3.13)), and stretched-exponential domination bounds.
- [Concentration.lean](Papers/arxiv_2404_02266/Concentration.lean) *(Section 2 Lemma 1 & Section 3 conditioning)*:
  - `lemma1a_finset`, `lemma1a`: two-sided multiplicative Chernoff bound (Eq. (2.3)).
  - `lemma1b_finset`, `lemma1b`: relative Hoeffding deviation bound (Eq. (2.4)).
  - `cond_samplingSet_spec`: conditional probability space `ℙ_ω` given `ℰ(t) = S`, preserving mutual independence and marginal expectations of `{X_j}`.
- [KnownTransitions.lean](Papers/arxiv_2404_02266/KnownTransitions.lean) *(Section 2 known-transition analysis)*:
  - `integral_epochSamplingSet_card_ge` (Eq. (2.7)), `prob_epochSamplingSet_card_lt` (Eq. (2.8)), `prob_samplingSet_card_gt` (Eq. (2.9)), `prob_niceSamplingEvent_compl_le` (Eq. (2.10)), `cond_knownEpochAvg_dev_le` (Eq. (2.11)), and the repaired tracking theorems `known_transitions_tracking_bound` and `known_transitions_tracking` (Eq. (2.14)).
- [MainTheorem.lean](Papers/arxiv_2404_02266/MainTheorem.lean) *(Section 3 & Theorem 1)*:
  - `step1_good_sampling_prob` (Eqs. (3.3)–(3.7)), `step2_cond_expectation_bound` (Eq. (3.12)), `step3_cond_concentration_bound` (Eq. (3.14)), and Theorem 1 `thm_seq` (Eq. (2.16)).
- [ProductSpace.lean](Papers/arxiv_2404_02266/ProductSpace.lean):
  - Finite product Bernoulli probability spaces `(prodProb, sampleX, sampleZ)` and fourth-moment Paley–Zygmund lower tail bound `paley_zygmund_rademacher`.
- [Counterexample.lean](Papers/arxiv_2404_02266/Counterexample.lean):
  - Disproofs `thm_seq_unrepaired_false` and `known_transitions_f_good_unrepaired_false`, plus multi-epoch intended-domain non-vacuity witness `thm_seq_intended_domain_witness`.
