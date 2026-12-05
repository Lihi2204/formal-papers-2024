module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Risk-Sensitive Decision Making Under Uncertainty", arXiv:2404.13371,
   https://arxiv.org/abs/2404.13371v1, DOI: https://doi.org/10.23919/ACC63710.2025.11108105.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh and Yi-Shan Wong, "On Risk-Sensitive Decision Making Under Uncertainty",
arXiv:2404.13371 (v1), https://arxiv.org/abs/2404.13371v1, DOI:
https://doi.org/10.23919/ACC63710.2025.11108105. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2404_13371/README.md.
-/

public import Papers.arxiv_2404_13371.Formulation
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Necessary and Concave-Sufficient Optimality Conditions (`arXiv:2404.13371` Section III)

This module formalizes Section III of Chung-Han Hsieh and
Yi-Shan Wong, *"On Risk-Sensitive Decision Making Under Uncertainty"* (`arXiv:2404.13371v1`),
establishing the Karush–Kuhn–Tucker first-order necessary optimality conditions (Lemma 3.2) and
their sufficiency whenever the risk-sensitive objective is concave
on the unit simplex (Remark 3.3):

1. **First-order stationarity operator and Lagrangian multipliers**:
   - `riskSensitiveKKTLhs` and `riskSensitiveKKTLhs_zero`: left-hand side of the first-order
     condition for alternative $i \in \mathrm{Fin}\,m$,
     $$\Psi_i(K^*) =
       \mathbb{E}\!\left[\frac{\mathcal{R}_{n,i}}{\langle K^*, \mathcal{R}_n\rangle}\right]
       - \frac{\rho}{n}\,\mathbb{E}\!\left[\log\langle K^*, \mathcal{R}_n\rangle \cdot
         \frac{\mathcal{R}_{n,i}}{\langle K^*, \mathcal{R}_n\rangle}\right]
       + \frac{\rho}{n}\,\mathbb{E}[\log\langle K^*, \mathcal{R}_n\rangle]\,
         \mathbb{E}\!\left[\frac{\mathcal{R}_{n,i}}{\langle K^*, \mathcal{R}_n\rangle}\right],$$
     reducing at $\rho = 0$ to the classical Bell–Cover–Kelly ratio expectation
     $\mathbb{E}[\mathcal{R}_{n,i} / \langle K^*, \mathcal{R}_n \rangle]$.
   - `sum_mul_riskSensitiveKKTLhs_eq_one`, `lagrangeMultiplierEq`, `lagrangeMultiplierIneq`, and
     `sum_lagrangeMultiplierIneq_mul_eq_zero`: simplex weighting identity
     $\sum_{i=1}^m K_i^* \Psi_i(K^*) = 1$, equality multiplier $\lambda = 1$, inequality
     multipliers $\mu_i = 1 - \Psi_i(K^*)$, and complementary slackness
     $\sum_{i=1}^m \mu_i K_i^* = 0$.

2. **Directional derivative along simplex segments**:
   - `hasDerivAt_riskSensitiveObjective_line`: differentiation under the integral sign via
     dominated convergence along $t \mapsto (1 - t) K^* + t K$, yielding
     $$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} U_n^\rho((1 - t)K^* + t K; X)
       = \frac{1}{n}\left(\sum_{i=1}^m K_i\,\Psi_i(K^*) - 1\right).$$

3. **Necessary and concave-sufficient optimality theorems**:
   - `necessary_optimality_conditions_of_isLocalMaxOn` and `necessary_optimality_conditions`:
     if $K^* \in \mathcal{K}$ is locally or globally optimal for $U_n^\rho(\cdot; X)$ over the
     unit simplex ($n \ge 1$, $V_0 > 0$, bounded payoffs with $X_{\min,i} > -1$), then
     $\Psi_i(K^*) = 1$ whenever $K_i^* > 0$ and $\Psi_i(K^*) \le 1$ whenever $K_i^* = 0$.
   - `sufficient_optimality_of_concaveOn`: whenever $K \mapsto U_n^\rho(K; X)$ is concave on the
     unit simplex, the KKT conditions are also sufficient for global optimality
     `IsRiskSensitiveOptimal P V₀ ρ n Kstar X`.

## Main declarations

* `Papers.arxiv_2404_13371.riskSensitiveKKTLhs`
* `Papers.arxiv_2404_13371.sum_mul_riskSensitiveKKTLhs_eq_one`
* `Papers.arxiv_2404_13371.hasDerivAt_riskSensitiveObjective_line`
* `Papers.arxiv_2404_13371.necessary_optimality_conditions`
* `Papers.arxiv_2404_13371.sufficient_optimality_of_concaveOn`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.13371v1`):
* Lemma 3.2 (`\label{Lemma: risk term}`, lines 275–356):
  `riskSensitiveKKTLhs`, `riskSensitiveKKTLhs_zero`, `sum_mul_riskSensitiveKKTLhs_eq_one`,
  `lagrangeMultiplierEq`, `lagrangeMultiplierIneq`, `sum_lagrangeMultiplierIneq_mul_eq_zero`,
  `hasDerivAt_riskSensitiveObjective_line`, `necessary_optimality_conditions_of_isLocalMaxOn`,
  `necessary_optimality_conditions`.
* Remark 3.3 (lines 359–361): `sufficient_optimality_of_concaveOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2404_13371

/-! ### First-order stationarity operator and Lagrangian identities -/

section KKTDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- First-order Karush–Kuhn–Tucker stationarity expression for alternative $i \in \mathrm{Fin}\,m$
at simplex gain vector $K^*$:
$$\Psi_i(K^*) = \mathbb{E}\!\left[\frac{\mathcal{R}_{n,i}}{\langle K^*, \mathcal{R}_n\rangle}\right]
  - \frac{\rho}{n}\,\mathbb{E}\!\left[\log\langle K^*, \mathcal{R}_n\rangle \cdot
    \frac{\mathcal{R}_{n,i}}{\langle K^*, \mathcal{R}_n\rangle}\right]
  + \frac{\rho}{n}\,\mathbb{E}[\log\langle K^*, \mathcal{R}_n\rangle]\,
    \mathbb{E}\!\left[\frac{\mathcal{R}_{n,i}}{\langle K^*, \mathcal{R}_n\rangle}\right].$$ -/
noncomputable def riskSensitiveKKTLhs (P : Measure Ω) (ρ : ℝ) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (i : Fin m) : ℝ :=
  (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) -
    (ρ / (n : ℝ)) *
      (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
        (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) +
    (ρ / (n : ℝ)) *
      (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) *
      (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P)

/-- Definitional unfolding of `riskSensitiveKKTLhs`. -/
lemma riskSensitiveKKTLhs_def (P : Measure Ω) (ρ : ℝ) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (i : Fin m) :
    riskSensitiveKKTLhs P ρ n Kstar X i =
      (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) -
        (ρ / (n : ℝ)) *
          (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
            (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) +
        (ρ / (n : ℝ)) *
          (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) *
          (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) := rfl

/-- At zero risk aversion ($\rho = 0$), `riskSensitiveKKTLhs` reduces to the expected relative
return $\mathbb{E}[\mathcal{R}_{n,i} / \langle K^*, \mathcal{R}_n \rangle]$. -/
@[simp]
lemma riskSensitiveKKTLhs_zero (P : Measure Ω) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (i : Fin m) :
    riskSensitiveKKTLhs P 0 n Kstar X i =
      ∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P := by
  simp [riskSensitiveKKTLhs_def]

/-- Equality constraint Lagrange multiplier $\lambda = 1$ associated with
$K^\top \mathbf{1} - 1 = 0$. -/
def lagrangeMultiplierEq : ℝ := 1

/-- Inequality constraint Lagrange multiplier $\mu_i = 1 - \Psi_i(K^*)$ associated with
$-K_i \le 0$. -/
noncomputable def lagrangeMultiplierIneq (P : Measure Ω) (ρ : ℝ) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (i : Fin m) : ℝ :=
  1 - riskSensitiveKKTLhs P ρ n Kstar X i

/-- Definitional unfolding of `lagrangeMultiplierIneq`. -/
lemma lagrangeMultiplierIneq_def (P : Measure Ω) (ρ : ℝ) (n : ℕ)
    (Kstar : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (i : Fin m) :
    lagrangeMultiplierIneq P ρ n Kstar X i = 1 - riskSensitiveKKTLhs P ρ n Kstar X i := rfl

end KKTDefinitions

/-! ### Integrability, simplex weighting identity, and directional derivatives -/

section DirectionalDerivative

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hf
    simp_rw [Finset.sum_cons]
    exact hf.1.add (ih hf.2)

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hf
    simp_rw [Finset.sum_cons]
    rw [integral_add hf.1 (integrable_finset_sum' s hf.2), ih hf.2]

private lemma integrable_ratio_compoundedReturn [IsFiniteMeasure P] {Kstar : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) (i : Fin m) :
    Integrable (fun ω ↦ compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) P := by
  obtain ⟨c, M, hc_pos, hc_le_M, hbounds⟩ :=
    exists_pos_ae_bounds_compoundedReturn hKstar hXmin hX
  have hM_nonneg : 0 ≤ M := hc_pos.le.trans hc_le_M
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) P :=
    ((aemeasurable_compoundedReturn fun k hk ↦ hXm k hk i).div
      (aemeasurable_dotProduct_compoundedReturn Kstar hXm)).aestronglyMeasurable
  refine Integrable.of_bound hmeas (M / c) ?_
  filter_upwards [hbounds] with ω ⟨hi, hc_le, _⟩
  have hden_pos : 0 < Kstar ⬝ᵥ compoundedReturn X n ω := hc_pos.trans_le hc_le
  have hnum_nonneg : 0 ≤ compoundedReturn X n ω i := hc_pos.le.trans (hi i).1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
  exact div_le_div₀ hM_nonneg (hi i).2 hc_pos hc_le

private lemma integrable_log_mul_ratio_compoundedReturn [IsFiniteMeasure P] {Kstar : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) (i : Fin m) :
    Integrable (fun ω ↦ Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
      (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω))) P := by
  obtain ⟨c, M, hc_pos, hc_le_M, hbounds⟩ :=
    exists_pos_ae_bounds_compoundedReturn hKstar hXmin hX
  have hM_nonneg : 0 ≤ M := hc_pos.le.trans hc_le_M
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
        (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω))) P :=
    ((Real.measurable_log.comp_aemeasurable
        (aemeasurable_dotProduct_compoundedReturn Kstar hXm)).mul
      ((aemeasurable_compoundedReturn fun k hk ↦ hXm k hk i).div
        (aemeasurable_dotProduct_compoundedReturn Kstar hXm))).aestronglyMeasurable
  refine Integrable.of_bound hmeas (max |Real.log c| |Real.log M| * (M / c)) ?_
  filter_upwards [hbounds] with ω ⟨hi, hc_le, hle_M⟩
  have hden_pos : 0 < Kstar ⬝ᵥ compoundedReturn X n ω := hc_pos.trans_le hc_le
  have hnum_nonneg : 0 ≤ compoundedReturn X n ω i := hc_pos.le.trans (hi i).1
  have hlog_abs : |Real.log (Kstar ⬝ᵥ compoundedReturn X n ω)| ≤ max |Real.log c| |Real.log M| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [Real.log_le_log hc_pos hc_le, neg_abs_le (Real.log c),
        le_max_left |Real.log c| |Real.log M|]
    · linarith [Real.log_le_log hden_pos hle_M, le_abs_self (Real.log M),
        le_max_right |Real.log c| |Real.log M|]
  have hrat_abs : |compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)| ≤ M / c := by
    rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    exact div_le_div₀ hM_nonneg (hi i).2 hc_pos hc_le
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hlog_abs hrat_abs (abs_nonneg _) (by positivity)

/-- Simplex-weighted sum identity: for every simplex gain vector $K^* \in \mathcal{K}$,
$\sum_{i=1}^m K_i^* \Psi_i(K^*) = 1$. -/
theorem sum_mul_riskSensitiveKKTLhs_eq_one [IsProbabilityMeasure P] {Kstar : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) (ρ : ℝ) :
    ∑ i : Fin m, Kstar i * riskSensitiveKKTLhs P ρ n Kstar X i = 1 := by
  obtain ⟨c, _, hc_pos, _, hbounds⟩ := exists_pos_ae_bounds_compoundedReturn hKstar hXmin hX
  have hae_sum : ∀ᵐ ω ∂P,
      ∑ i : Fin m, Kstar i *
        (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) = 1 := by
    filter_upwards [hbounds] with ω ⟨_, hc_le, _⟩
    have hpos : 0 < Kstar ⬝ᵥ compoundedReturn X n ω := hc_pos.trans_le hc_le
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    exact div_self hpos.ne'
  have hsum1 : ∑ i : Fin m, Kstar i *
      (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) = 1 := by
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum' _ fun i _ ↦
      (integrable_ratio_compoundedReturn hKstar hXm hXmin hX i).const_mul (Kstar i),
      integral_congr_ae hae_sum, integral_const, probReal_univ, one_smul]
  have hsum2 : ∑ i : Fin m, Kstar i *
      (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
        (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) =
      ∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P := by
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum' _ fun i _ ↦
      (integrable_log_mul_ratio_compoundedReturn hKstar hXm hXmin hX i).const_mul (Kstar i)]
    refine integral_congr_ae ?_
    filter_upwards [hae_sum] with ω hω
    calc ∑ i : Fin m, Kstar i * (Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
          (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)))
        = Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
            ∑ i : Fin m, Kstar i *
              (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) := by rw [hω, mul_one]
  calc ∑ i : Fin m, Kstar i * riskSensitiveKKTLhs P ρ n Kstar X i
      = (∑ i : Fin m, Kstar i *
          (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P)) -
        (ρ / (n : ℝ)) * (∑ i : Fin m, Kstar i *
          (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
            (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P)) +
        (ρ / (n : ℝ)) * (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) *
          (∑ i : Fin m, Kstar i *
            (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P)) := by
        simp_rw [riskSensitiveKKTLhs_def, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 - (ρ / (n : ℝ)) * (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) +
        (ρ / (n : ℝ)) * (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) * 1 := by
        rw [hsum1, hsum2]
    _ = 1 := by ring

/-- Complementary slackness sum $\sum_{i=1}^m \mu_i K_i^* = 0$ for the inequality multipliers
$\mu_i = 1 - \Psi_i(K^*)$. -/
theorem sum_lagrangeMultiplierIneq_mul_eq_zero [IsProbabilityMeasure P] {Kstar : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) (ρ : ℝ) :
    ∑ i : Fin m, lagrangeMultiplierIneq P ρ n Kstar X i * Kstar i = 0 := by
  have hsum := sum_mul_riskSensitiveKKTLhs_eq_one hKstar hXm hXmin hX ρ
  calc ∑ i : Fin m, lagrangeMultiplierIneq P ρ n Kstar X i * Kstar i
      = ∑ i : Fin m, (Kstar i - Kstar i * riskSensitiveKKTLhs P ρ n Kstar X i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lagrangeMultiplierIneq_def]; ring
    _ = (∑ i : Fin m, Kstar i) -
          ∑ i : Fin m, Kstar i * riskSensitiveKKTLhs P ρ n Kstar X i :=
        Finset.sum_sub_distrib (f := Kstar)
          (g := fun i ↦ Kstar i * riskSensitiveKKTLhs P ρ n Kstar X i)
    _ = 1 - 1 := by rw [hKstar.sum_eq_one, hsum]
    _ = 0 := sub_self 1

private lemma dotProduct_affine_line (Kstar K R : Fin m → ℝ) (t : ℝ) :
    ((1 - t) • Kstar + t • K) ⬝ᵥ R = (1 - t) * (Kstar ⬝ᵥ R) + t * (K ⬝ᵥ R) := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma affine_pos_bounds {c M a b t : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ a) (ha_le : a ≤ M)
    (hb_nonneg : 0 ≤ b) (hb_le : b ≤ M) (ht : |t| < min (1 / 2) (c / (2 * (M + 1)))) :
    c / 2 ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ 2 * M := by
  have ht2 : |t| < c / (2 * (M + 1)) := lt_of_lt_of_le ht (min_le_right _ _)
  have hM_nonneg : 0 ≤ M := hc_pos.le.trans (hc_le.trans ha_le)
  have habs_diff : |b - a| ≤ M := by
    rw [abs_le]; constructor <;> linarith
  have hprod : |t * (b - a)| ≤ c / 2 := by
    rw [abs_mul]
    calc |t| * |b - a| ≤ (c / (2 * (M + 1))) * M :=
          mul_le_mul ht2.le habs_diff (abs_nonneg _) (by positivity)
      _ ≤ (c / (2 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c / 2 := by
          have hne : (M + 1 : ℝ) ≠ 0 := by linarith
          field_simp [hne]
  have hlin : (1 - t) * a + t * b = a + t * (b - a) := by ring
  rw [hlin]
  refine ⟨?_, ?_⟩
  · linarith [(abs_le.mp hprod).1]
  · linarith [(abs_le.mp hprod).2, hc_pos, ha_le]

private lemma hasDerivAt_log_affine {a b t : ℝ} (hpos : 0 < (1 - t) * a + t * b) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 - s) * a + s * b))
      ((b - a) / ((1 - t) * a + t * b)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * a) (-a) t := by
      simpa using ((hasDerivAt_id' t).const_sub 1).mul_const a
    have h2 : HasDerivAt (fun s : ℝ ↦ s * b) b t := by
      simpa using (hasDerivAt_id' t).mul_const b
    convert h1.add h2 using 1
    ring
  convert hlin.log hpos.ne' using 1

private lemma hasDerivAt_sq_log_affine {a b t : ℝ} (hpos : 0 < (1 - t) * a + t * b) :
    HasDerivAt (fun s : ℝ ↦ (Real.log ((1 - s) * a + s * b)) ^ 2)
      (2 * Real.log ((1 - t) * a + t * b) * ((b - a) / ((1 - t) * a + t * b))) t := by
  convert (hasDerivAt_log_affine hpos).pow 2 using 1
  norm_num

private lemma exists_affine_line_ae_bounds {Kstar K : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) (hK : IsProbDist K) {X : ℕ → Ω → Fin m → ℝ}
    {Xmin Xmax : Fin m → ℝ} {n : ℕ} (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    ∃ (c M δ : ℝ), 0 < c ∧ 0 ≤ M ∧ 0 < δ ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        c / 2 ≤ (1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
          t * (K ⬝ᵥ compoundedReturn X n ω) ∧
        (1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
          t * (K ⬝ᵥ compoundedReturn X n ω) ≤ 2 * M ∧
        |K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω| ≤ M := by
  obtain ⟨c, M₁, hc_pos, hc_le_M₁, hboundsKstar⟩ :=
    exists_pos_ae_bounds_compoundedReturn hKstar hXmin hX
  obtain ⟨c₂, M₂, hc₂_pos, _, hboundsK⟩ := exists_pos_ae_bounds_compoundedReturn hK hXmin hX
  let M : ℝ := max M₁ M₂
  have hM_nonneg : 0 ≤ M := hc_pos.le.trans (hc_le_M₁.trans (le_max_left _ _))
  let δ : ℝ := min (1 / 2) (c / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨c, M, δ, hc_pos, hM_nonneg, hδ, ?_⟩
  filter_upwards [hboundsKstar, hboundsK] with ω ⟨_, ha_lo, ha_hi⟩ ⟨_, hb_lo, hb_hi⟩ t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ha_M : Kstar ⬝ᵥ compoundedReturn X n ω ≤ M := ha_hi.trans (le_max_left _ _)
  have hb_M : K ⬝ᵥ compoundedReturn X n ω ≤ M := hb_hi.trans (le_max_right _ _)
  obtain ⟨hlo, hhi⟩ := affine_pos_bounds hc_pos ha_lo ha_M (hc₂_pos.le.trans hb_lo) hb_M ht
  refine ⟨hlo, hhi, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private lemma hasDerivAt_integral_log_affine [IsFiniteMeasure P] {Kstar K : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) (hK : IsProbDist K) {X : ℕ → Ω → Fin m → ℝ}
    {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ ω, Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω) ∂P)
      (∫ ω, (K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
        (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) 0 := by
  obtain ⟨c, M, δ, hc_pos, hM_nonneg, hδ, hae⟩ :=
    exists_affine_line_ae_bounds hKstar hK hXmin hX
  let F : ℝ → Ω → ℝ := fun t ω ↦
    Real.log ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) + t * (K ⬝ᵥ compoundedReturn X n ω))
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    (K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
      ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) + t * (K ⬝ᵥ compoundedReturn X n ω))
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) P := by
    refine Eventually.of_forall fun t ↦ ?_
    have ha := aemeasurable_dotProduct_compoundedReturn Kstar hXm
    have hb := aemeasurable_dotProduct_compoundedReturn K hXm
    exact (Real.measurable_log.comp_aemeasurable
      ((aemeasurable_const.mul ha).add (aemeasurable_const.mul hb))).aestronglyMeasurable
  have hF_int : Integrable (F 0) P := by
    have hF0 : F 0 = fun ω ↦ Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) := by
      ext ω; simp [F]
    rw [hF0]
    exact integrable_log_dotProduct_compoundedReturn hKstar hXm hXmin hX
  have hF'_meas : AEStronglyMeasurable (F' 0) P := by
    have ha := aemeasurable_dotProduct_compoundedReturn Kstar hXm
    have hb := aemeasurable_dotProduct_compoundedReturn K hXm
    exact ((hb.sub ha).div ((aemeasurable_const.mul ha).add
      (aemeasurable_const.mul hb))).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t ω‖ ≤ M / (c / 2) := by
    filter_upwards [hae] with ω hω t ht
    obtain ⟨hlo, _, hdiff⟩ := hω t ht
    have hpos : 0 < (1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
        t * (K ⬝ᵥ compoundedReturn X n ω) := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div₀ hM_nonneg hdiff (by positivity) hlo
  have h_diff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · ω) (F' t ω) t := by
    filter_upwards [hae] with ω hω t ht
    obtain ⟨hlo, _, _⟩ := hω t ht
    exact hasDerivAt_log_affine (by linarith)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  have hFeq : (fun t : ℝ ↦ ∫ ω, Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω) ∂P) =
      fun t : ℝ ↦ ∫ ω, F t ω ∂P := by
    ext t; simp [F]
  have hF'0 : (∫ ω, F' 0 ω ∂P) =
      ∫ ω, (K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
        (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P := by
    simp [F']
  rw [hFeq, ← hF'0]
  exact hderiv

private lemma hasDerivAt_integral_sq_log_affine [IsFiniteMeasure P] {Kstar K : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) (hK : IsProbDist K) {X : ℕ → Ω → Fin m → ℝ}
    {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    HasDerivAt
      (fun t : ℝ ↦
        ∫ ω, (Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω)) ^ 2 ∂P)
      (∫ ω, 2 * Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
        ((K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
          (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) 0 := by
  obtain ⟨c, M, δ, hc_pos, hM_nonneg, hδ, hae⟩ :=
    exists_affine_line_ae_bounds hKstar hK hXmin hX
  let B : ℝ := 2 * max |Real.log (c / 2)| |Real.log (2 * M)| * (M / (c / 2))
  let F : ℝ → Ω → ℝ := fun t ω ↦
    (Real.log ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
      t * (K ⬝ᵥ compoundedReturn X n ω))) ^ 2
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    2 * Real.log ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
      t * (K ⬝ᵥ compoundedReturn X n ω)) *
      ((K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
        ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) + t * (K ⬝ᵥ compoundedReturn X n ω)))
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) P := by
    refine Eventually.of_forall fun t ↦ ?_
    have ha := aemeasurable_dotProduct_compoundedReturn Kstar hXm
    have hb := aemeasurable_dotProduct_compoundedReturn K hXm
    exact ((Real.measurable_log.comp_aemeasurable
      ((aemeasurable_const.mul ha).add
        (aemeasurable_const.mul hb))).pow_const 2).aestronglyMeasurable
  have hF_int : Integrable (F 0) P := by
    have hF0 : F 0 = fun ω ↦ (Real.log (Kstar ⬝ᵥ compoundedReturn X n ω)) ^ 2 := by
      ext ω; simp [F]
    rw [hF0]
    exact integrable_sq_log_dotProduct_compoundedReturn hKstar hXm hXmin hX
  have hF'_meas : AEStronglyMeasurable (F' 0) P := by
    have ha := aemeasurable_dotProduct_compoundedReturn Kstar hXm
    have hb := aemeasurable_dotProduct_compoundedReturn K hXm
    have hlin : AEMeasurable (fun ω ↦ (1 - (0 : ℝ)) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
        (0 : ℝ) * (K ⬝ᵥ compoundedReturn X n ω)) P :=
      (ha.const_mul (1 - (0 : ℝ))).add (hb.const_mul (0 : ℝ))
    exact (((Real.measurable_log.comp_aemeasurable hlin).const_mul (2 : ℝ)).mul
      ((hb.sub ha).div hlin)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t ω‖ ≤ B := by
    filter_upwards [hae] with ω hω t ht
    obtain ⟨hlo, hhi, hdiff⟩ := hω t ht
    have hpos : 0 < (1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
        t * (K ⬝ᵥ compoundedReturn X n ω) := by linarith
    have hlog_abs : |Real.log ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
        t * (K ⬝ᵥ compoundedReturn X n ω))| ≤ max |Real.log (c / 2)| |Real.log (2 * M)| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [Real.log_le_log (by positivity) hlo, neg_abs_le (Real.log (c / 2)),
          le_max_left |Real.log (c / 2)| |Real.log (2 * M)|]
      · linarith [Real.log_le_log hpos hhi, le_abs_self (Real.log (2 * M)),
          le_max_right |Real.log (c / 2)| |Real.log (2 * M)|]
    have hrat_abs : |(K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
        ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
          t * (K ⬝ᵥ compoundedReturn X n ω))| ≤ M / (c / 2) := by
      rw [abs_div, abs_of_pos hpos]
      exact div_le_div₀ hM_nonneg hdiff (by positivity) hlo
    dsimp only [F', B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 * |Real.log ((1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
        t * (K ⬝ᵥ compoundedReturn X n ω))| ≤
        2 * max |Real.log (c / 2)| |Real.log (2 * M)| :=
      mul_le_mul_of_nonneg_left hlog_abs (by norm_num)
    exact mul_le_mul h1 hrat_abs (abs_nonneg _) (by positivity)
  have h_diff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · ω) (F' t ω) t := by
    filter_upwards [hae] with ω hω t ht
    obtain ⟨hlo, _, _⟩ := hω t ht
    exact hasDerivAt_sq_log_affine (by linarith)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  have hFeq : (fun t : ℝ ↦
      ∫ ω, (Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω)) ^ 2 ∂P) =
      fun t : ℝ ↦ ∫ ω, F t ω ∂P := by
    ext t; simp [F]
  have hF'0 : (∫ ω, F' 0 ω ∂P) =
      ∫ ω, 2 * Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
        ((K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
          (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P := by
    simp [F']
  rw [hFeq, ← hF'0]
  exact hderiv

/-- Directional derivative of $t \mapsto U_n^\rho((1 - t)K^* + t K; X)$ at $t = 0$ for any two
simplex gain vectors $K^*, K \in \mathcal{K}$:
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} U_n^\rho((1 - t)K^* + t K; X)
  = \frac{1}{n}\left(\sum_{i=1}^m K_i\,\Psi_i(K^*) - 1\right).$$ -/
theorem hasDerivAt_riskSensitiveObjective_line [IsProbabilityMeasure P] {V₀ : ℝ} (hV₀ : 0 < V₀)
    (ρ : ℝ) {n : ℕ} {Kstar K : Fin m → ℝ} (hKstar : IsProbDist Kstar) (hK : IsProbDist K)
    {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) :
    HasDerivAt (fun t : ℝ ↦ riskSensitiveObjective P V₀ ρ n ((1 - t) • Kstar + t • K) X)
      ((1 / (n : ℝ)) * ((∑ i : Fin m, K i * riskSensitiveKKTLhs P ρ n Kstar X i) - 1)) 0 := by
  obtain ⟨c, M, δ, hc_pos, _, hδ, hae⟩ :=
    exists_affine_line_ae_bounds hKstar hK hXmin hX
  have h1 := hasDerivAt_integral_log_affine hKstar hK hXm hXmin hX
  have h2 := hasDerivAt_integral_sq_log_affine hKstar hK hXm hXmin hX
  have hcomb : HasDerivAt
      (fun t : ℝ ↦
        (1 / (n : ℝ)) *
          (∫ ω, Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω) ∂P) -
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, (Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω)) ^ 2 ∂P) +
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω) ∂P) ^ 2)
      ((1 / (n : ℝ)) *
          (∫ ω, (K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
            (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) -
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, 2 * Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
            ((K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
              (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) +
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (2 * (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) ^ 1 *
            (∫ ω, (K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
              (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P))) 0 := by
    have hsq := h1.pow 2
    simp only [zero_smul, one_smul, sub_zero, add_zero] at hsq
    exact ((h1.const_mul (1 / (n : ℝ))).sub (h2.const_mul (ρ / (2 * (n : ℝ) ^ 2)))).add
      (hsq.const_mul (ρ / (2 * (n : ℝ) ^ 2)))
  have hev : (fun t : ℝ ↦ riskSensitiveObjective P V₀ ρ n ((1 - t) • Kstar + t • K) X) =ᶠ[𝓝 0]
      (fun t : ℝ ↦
        (1 / (n : ℝ)) *
          (∫ ω, Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω) ∂P) -
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, (Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω)) ^ 2 ∂P) +
        (ρ / (2 * (n : ℝ) ^ 2)) *
          (∫ ω, Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω) ∂P) ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    refine riskSensitiveObjective_eq_integral_sub_sq hV₀ ρ n _ X ?_
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ Real.log (((1 - t) • Kstar + t • K) ⬝ᵥ compoundedReturn X n ω)) P :=
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_dotProduct_compoundedReturn _ hXm)).aestronglyMeasurable
    refine MemLp.of_bound hmeas (max |Real.log (c / 2)| |Real.log (2 * M)|) ?_
    filter_upwards [hae] with ω hω
    obtain ⟨hlo, hhi, _⟩ := hω t ht
    rw [dotProduct_affine_line]
    have hpos : 0 < (1 - t) * (Kstar ⬝ᵥ compoundedReturn X n ω) +
        t * (K ⬝ᵥ compoundedReturn X n ω) := by linarith
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [Real.log_le_log (by positivity) hlo, neg_abs_le (Real.log (c / 2)),
        le_max_left |Real.log (c / 2)| |Real.log (2 * M)|]
    · linarith [Real.log_le_log hpos hhi, le_abs_self (Real.log (2 * M)),
        le_max_right |Real.log (c / 2)| |Real.log (2 * M)|]
  have hderiv_obj := hcomb.congr_of_eventuallyEq hev
  have hI1 : (∫ ω, (K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
      (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) =
      (∑ i : Fin m, K i *
        (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P)) - 1 := by
    have hae_eq : ∀ᵐ ω ∂P,
        (K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
          (Kstar ⬝ᵥ compoundedReturn X n ω) =
        (∑ i : Fin m, K i *
          (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω))) - 1 := by
      filter_upwards [hae] with ω hω
      have hpos : 0 < Kstar ⬝ᵥ compoundedReturn X n ω := by
        obtain ⟨hlo, _, _⟩ := hω 0 (Metric.mem_ball_self hδ)
        linarith
      rw [sub_div, div_self hpos.ne']
      congr 1
      change (∑ i : Fin m, K i * compoundedReturn X n ω i) /
        (Kstar ⬝ᵥ compoundedReturn X n ω) = _
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc' _ _ _).symm
    rw [integral_congr_ae hae_eq,
      integral_sub
        (integrable_finset_sum' Finset.univ fun i _ ↦
          (integrable_ratio_compoundedReturn hKstar hXm hXmin hX i).const_mul (K i))
        (integrable_const 1),
      integral_finset_sum' Finset.univ fun i _ ↦
        (integrable_ratio_compoundedReturn hKstar hXm hXmin hX i).const_mul (K i),
      integral_const, probReal_univ, one_smul]
    simp_rw [integral_const_mul]
  have hI2 : (∫ ω, 2 * Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
      ((K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
        (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) =
      2 * ((∑ i : Fin m, K i *
          (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
            (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P)) -
        (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P)) := by
    have hae_eq : ∀ᵐ ω ∂P,
        2 * Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
          ((K ⬝ᵥ compoundedReturn X n ω - Kstar ⬝ᵥ compoundedReturn X n ω) /
            (Kstar ⬝ᵥ compoundedReturn X n ω)) =
        2 * ((∑ i : Fin m, K i * (Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
            (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)))) -
          Real.log (Kstar ⬝ᵥ compoundedReturn X n ω)) := by
      filter_upwards [hae] with ω hω
      have hpos : 0 < Kstar ⬝ᵥ compoundedReturn X n ω := by
        obtain ⟨hlo, _, _⟩ := hω 0 (Metric.mem_ball_self hδ)
        linarith
      rw [sub_div, div_self hpos.ne', mul_sub, mul_one, mul_sub (2 : ℝ)]
      refine congrArg₂ (· - ·) ?_ rfl
      change 2 * Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
        ((∑ i : Fin m, K i * compoundedReturn X n ω i) /
          (Kstar ⬝ᵥ compoundedReturn X n ω)) = _
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [integral_congr_ae hae_eq, integral_const_mul,
      integral_sub
        (integrable_finset_sum' Finset.univ fun i _ ↦
          (integrable_log_mul_ratio_compoundedReturn hKstar hXm hXmin hX i).const_mul (K i))
        (integrable_log_dotProduct_compoundedReturn hKstar hXm hXmin hX),
      integral_finset_sum' Finset.univ fun i _ ↦
        (integrable_log_mul_ratio_compoundedReturn hKstar hXm hXmin hX i).const_mul (K i)]
    simp_rw [integral_const_mul]
  convert hderiv_obj using 1
  rw [hI1, hI2]
  simp only [pow_one, riskSensitiveKKTLhs_def, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hfac1 : ∑ i : Fin m, K i * ((ρ / (n : ℝ)) *
      (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
        (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P)) =
      (ρ / (n : ℝ)) * ∑ i : Fin m, K i *
        (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
          (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfac2 : ∑ i : Fin m, K i * ((ρ / (n : ℝ)) *
      (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) *
      (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P)) =
      (ρ / (n : ℝ)) * (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) *
        ∑ i : Fin m, K i *
          (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfac1, hfac2]
  ring

end DirectionalDerivative

/-! ### Necessary and concave-sufficient optimality conditions -/

section OptimalityTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

private lemma deriv_nonpos_of_eventually_le_nhdsWithin_Ioi {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) :
    d ≤ 0 := by
  have htend := hg.tendsto_slope_zero_right
  simp only [zero_add, smul_eq_mul] at htend
  refine le_of_tendsto htend ?_
  filter_upwards [hle, self_mem_nhdsWithin] with t hgt ht
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) (sub_nonpos.mpr hgt)

private lemma deriv_eq_zero_of_eventually_le_nhds {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d 0) (hle : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0) :
    d = 0 := by
  have hle_right : d ≤ 0 :=
    deriv_nonpos_of_eventually_le_nhdsWithin_Ioi hg (nhdsWithin_le_nhds hle)
  have htend_left := hg.tendsto_slope_zero_left
  simp only [zero_add, smul_eq_mul] at htend_left
  have hge_left : 0 ≤ d := by
    refine ge_of_tendsto htend_left ?_
    filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with t hgt ht
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt ht)) (sub_nonpos.mpr hgt)
  exact le_antisymm hle_right hge_left

private lemma isProbDist_affine_single_of_pos {Kstar : Fin m → ℝ} (hKstar : IsProbDist Kstar)
    {i : Fin m} (hi_pos : 0 < Kstar i) (hi_lt : Kstar i < 1) {t : ℝ}
    (ht_lo : -(Kstar i / (1 - Kstar i)) < t) (ht_hi : t < 1) :
    IsProbDist ((1 - t) • Kstar + t • Pi.single i (1 : ℝ)) := by
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, mul_one]
      have h1K : 0 < 1 - Kstar j := by linarith
      have hneg : -t * (1 - Kstar j) < Kstar j := (lt_div_iff₀ h1K).mp (neg_lt.mp ht_lo)
      linarith
    · simp only [Pi.single_eq_of_ne hji, mul_zero, add_zero]
      exact mul_nonneg (by linarith) (hKstar.nonneg j)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hKstar.sum_eq_one, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    ring

private lemma riskSensitiveKKTLhs_single_eq_one [IsProbabilityMeasure P] {Kstar : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ} {n : ℕ}
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i)
    {i : Fin m} (hi_one : Kstar i = 1) (ρ : ℝ) :
    riskSensitiveKKTLhs P ρ n Kstar X i = 1 := by
  have hKeq : Kstar = Pi.single i (1 : ℝ) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hi_one]
    · simp only [Pi.single_eq_of_ne hji]
      have hsum := hKstar.sum_eq_one
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi_one] at hsum
      have herase_zero : ∑ l ∈ Finset.univ.erase i, Kstar l = 0 := by linarith
      have hle := Finset.single_le_sum (fun l _ ↦ hKstar.nonneg l)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      linarith [hKstar.nonneg j]
  obtain ⟨c, _, hc_pos, _, hbounds⟩ := exists_pos_ae_bounds_compoundedReturn hKstar hXmin hX
  have hae_one : ∀ᵐ ω ∂P,
      compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) = 1 := by
    filter_upwards [hbounds] with ω ⟨_, hc_le, _⟩
    have hpos : 0 < Kstar ⬝ᵥ compoundedReturn X n ω := hc_pos.trans_le hc_le
    have hdot : Kstar ⬝ᵥ compoundedReturn X n ω = compoundedReturn X n ω i := by
      rw [hKeq]
      change ∑ l : Fin m, (Pi.single i (1 : ℝ) : Fin m → ℝ) l * compoundedReturn X n ω l = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdot] at hpos ⊢
    exact div_self hpos.ne'
  have hint1 : (∫ ω, compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P) = 1 := by
    rw [integral_congr_ae hae_one, integral_const, probReal_univ, one_smul]
  have hint2 : (∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) *
      (compoundedReturn X n ω i / (Kstar ⬝ᵥ compoundedReturn X n ω)) ∂P) =
      ∫ ω, Real.log (Kstar ⬝ᵥ compoundedReturn X n ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae_one] with ω hω
    rw [hω, mul_one]
  rw [riskSensitiveKKTLhs_def, hint1, hint2]
  ring

/-- Local Karush–Kuhn–Tucker necessary optimality conditions (Lemma 3.2):
if $K^* \in \mathcal{K}$ is a local maximizer of $U_n^\rho(\cdot; X)$ on the unit simplex
$\mathcal{K}$ for $n \ge 1$ and $V_0 > 0$ under bounded measurable stage returns with
$X_{\min,i} > -1$, then for every alternative $i \in \mathrm{Fin}\,m$, $\Psi_i(K^*) = 1$ whenever
$K_i^* > 0$, and $\Psi_i(K^*) \le 1$ whenever $K_i^* = 0$. -/
theorem necessary_optimality_conditions_of_isLocalMaxOn [IsProbabilityMeasure P]
    {V₀ : ℝ} (hV₀ : 0 < V₀) (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) {Kstar : Fin m → ℝ}
    (hKstar : IsProbDist Kstar) {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i)
    (hloc : IsLocalMaxOn (fun K ↦ riskSensitiveObjective P V₀ ρ n K X)
      {K : Fin m → ℝ | IsProbDist K} Kstar) :
    ∀ i : Fin m,
      (0 < Kstar i → riskSensitiveKKTLhs P ρ n Kstar X i = 1) ∧
      (Kstar i = 0 → riskSensitiveKKTLhs P ρ n Kstar X i ≤ 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hcont : ∀ K : Fin m → ℝ,
      Continuous (fun t : ℝ ↦ (1 - t) • Kstar + t • K) := fun K ↦
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hsum_single : ∀ i : Fin m,
      (∑ j : Fin m, (Pi.single i (1 : ℝ) : Fin m → ℝ) j *
        riskSensitiveKKTLhs P ρ n Kstar X j) =
        riskSensitiveKKTLhs P ρ n Kstar X i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hall_le : ∀ i : Fin m, riskSensitiveKKTLhs P ρ n Kstar X i ≤ 1 := by
    intro i
    let ei : Fin m → ℝ := Pi.single i (1 : ℝ)
    have hderiv := hasDerivAt_riskSensitiveObjective_line hV₀ ρ hKstar (isProbDist_single i)
      hXm hXmin hX
    rw [hsum_single i] at hderiv
    have hloc_t : ∀ᶠ t in 𝓝 (0 : ℝ),
        ((1 - t) • Kstar + t • ei) ∈ {K : Fin m → ℝ | IsProbDist K} →
        riskSensitiveObjective P V₀ ρ n ((1 - t) • Kstar + t • ei) X ≤
          riskSensitiveObjective P V₀ ρ n Kstar X := by
      have htend : Tendsto (fun t : ℝ ↦ (1 - t) • Kstar + t • ei) (𝓝 0) (𝓝 Kstar) := by
        convert (hcont ei).continuousAt (x := 0).tendsto using 2
        simp
      filter_upwards [htend (eventually_nhdsWithin_iff.mp hloc)] with t ht hmem
      exact ht hmem
    have hle_right : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        riskSensitiveObjective P V₀ ρ n ((1 - t) • Kstar + t • ei) X ≤
          riskSensitiveObjective P V₀ ρ n ((1 - (0 : ℝ)) • Kstar + (0 : ℝ) • ei) X := by
      have h0 : (1 - (0 : ℝ)) • Kstar + (0 : ℝ) • ei = Kstar := by simp
      rw [h0]
      filter_upwards [nhdsWithin_le_nhds hloc_t, Ioo_mem_nhdsGT zero_lt_one] with t ht hIoo
      refine ht (convex_setOf_isProbDist_fin hKstar (isProbDist_single i) ?_ ?_ ?_)
      · linarith [hIoo.2]
      · exact hIoo.1.le
      · ring
    have hd_nonpos := deriv_nonpos_of_eventually_le_nhdsWithin_Ioi hderiv hle_right
    have hsub_nonpos : riskSensitiveKKTLhs P ρ n Kstar X i - 1 ≤ 0 :=
      nonpos_of_mul_nonpos_right hd_nonpos hinv_pos
    linarith
  intro i
  refine ⟨fun hi_pos ↦ ?_, fun _ ↦ hall_le i⟩
  by_cases hi_one : Kstar i = 1
  · exact riskSensitiveKKTLhs_single_eq_one hKstar hXmin hX hi_one ρ
  · have hi_lt1 : Kstar i < 1 := lt_of_le_of_ne (hKstar.le_one i) hi_one
    let ei : Fin m → ℝ := Pi.single i (1 : ℝ)
    have hderiv := hasDerivAt_riskSensitiveObjective_line hV₀ ρ hKstar (isProbDist_single i)
      hXm hXmin hX
    rw [hsum_single i] at hderiv
    have h1K : 0 < 1 - Kstar i := by linarith
    have hneg_lt : -(Kstar i / (1 - Kstar i)) < 0 := neg_lt_zero.mpr (div_pos hi_pos h1K)
    have hloc_t : ∀ᶠ t in 𝓝 (0 : ℝ),
        riskSensitiveObjective P V₀ ρ n ((1 - t) • Kstar + t • ei) X ≤
          riskSensitiveObjective P V₀ ρ n ((1 - (0 : ℝ)) • Kstar + (0 : ℝ) • ei) X := by
      have htend : Tendsto (fun t : ℝ ↦ (1 - t) • Kstar + t • ei) (𝓝 0) (𝓝 Kstar) := by
        convert (hcont ei).continuousAt (x := 0).tendsto using 2
        simp
      have h0 : (1 - (0 : ℝ)) • Kstar + (0 : ℝ) • ei = Kstar := by simp
      rw [h0]
      filter_upwards [htend (eventually_nhdsWithin_iff.mp hloc),
        Ioo_mem_nhds hneg_lt zero_lt_one] with t ht hIoo
      exact ht (isProbDist_affine_single_of_pos hKstar hi_pos hi_lt1 hIoo.1 hIoo.2)
    have hd_zero := deriv_eq_zero_of_eventually_le_nhds hderiv hloc_t
    have hsub_zero : riskSensitiveKKTLhs P ρ n Kstar X i - 1 = 0 :=
      (mul_eq_zero.mp hd_zero).resolve_left hinv_pos.ne'
    linarith

/-- Global Karush–Kuhn–Tucker necessary optimality conditions (Lemma 3.2): if $K^* \in
\mathcal{K}$ is globally optimal for Problem
`\eqref{problem: stochastic optimal control problem}` (`IsRiskSensitiveOptimal P V₀ ρ n Kstar X`)
with $n \ge 1$ and $V_0 > 0$, then for every alternative $i \in \mathrm{Fin}\,m$,
$\Psi_i(K^*) = 1$ whenever $K_i^* > 0$, and $\Psi_i(K^*) \le 1$ whenever $K_i^* = 0$. -/
theorem necessary_optimality_conditions [IsProbabilityMeasure P] {V₀ : ℝ} (hV₀ : 0 < V₀)
    (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) {Kstar : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ}
    {Xmin Xmax : Fin m → ℝ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i)
    (hopt : IsRiskSensitiveOptimal P V₀ ρ n Kstar X) :
    ∀ i : Fin m,
      (0 < Kstar i → riskSensitiveKKTLhs P ρ n Kstar X i = 1) ∧
      (Kstar i = 0 → riskSensitiveKKTLhs P ρ n Kstar X i ≤ 1) := by
  refine necessary_optimality_conditions_of_isLocalMaxOn hV₀ ρ hn hopt.1 hXm hXmin hX ?_
  exact IsMaxOn.isLocalMaxOn fun K hK ↦ hopt.2 K hK

/-- Concave-sufficient Karush–Kuhn–Tucker optimality theorem (Remark 3.3): whenever
$K \mapsto U_n^\rho(K; X)$ is concave on the unit simplex $\mathcal{K}$, any $K^* \in \mathcal{K}$
satisfying the KKT conditions ($\Psi_i(K^*) = 1$ for $K_i^* > 0$ and $\Psi_i(K^*) \le 1$ for
$K_i^* = 0$) is globally optimal (`IsRiskSensitiveOptimal P V₀ ρ n Kstar X`). -/
theorem sufficient_optimality_of_concaveOn [IsProbabilityMeasure P] {V₀ : ℝ} (hV₀ : 0 < V₀)
    (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) {Kstar : Fin m → ℝ} (hKstar : IsProbDist Kstar)
    {X : ℕ → Ω → Fin m → ℝ} {Xmin Xmax : Fin m → ℝ}
    (hXm : ∀ k < n, ∀ i, AEMeasurable (fun ω ↦ X k ω i) P)
    (hXmin : ∀ i, -1 < Xmin i)
    (hX : ∀ k < n, ∀ i, ∀ᵐ ω ∂P, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i)
    (hconc : ConcaveOn ℝ {K : Fin m → ℝ | IsProbDist K}
      (fun K ↦ riskSensitiveObjective P V₀ ρ n K X))
    (hkkt : ∀ i : Fin m,
      (0 < Kstar i → riskSensitiveKKTLhs P ρ n Kstar X i = 1) ∧
      (Kstar i = 0 → riskSensitiveKKTLhs P ρ n Kstar X i ≤ 1)) :
    IsRiskSensitiveOptimal P V₀ ρ n Kstar X := by
  have hall_le : ∀ i : Fin m, riskSensitiveKKTLhs P ρ n Kstar X i ≤ 1 := by
    intro i
    rcases eq_or_lt_of_le (hKstar.nonneg i) with h0 | hpos
    · exact (hkkt i).2 h0.symm
    · exact ((hkkt i).1 hpos).le
  refine ⟨hKstar, fun K hK ↦ ?_⟩
  have hderiv := hasDerivAt_riskSensitiveObjective_line hV₀ ρ hKstar hK hXm hXmin hX
  have htend := hderiv.tendsto_slope_zero_right
  simp only [zero_add, smul_eq_mul, zero_smul, one_smul, sub_zero, add_zero] at htend
  have hdiff_le : riskSensitiveObjective P V₀ ρ n K X -
      riskSensitiveObjective P V₀ ρ n Kstar X ≤
      (1 / (n : ℝ)) * ((∑ i : Fin m, K i * riskSensitiveKKTLhs P ρ n Kstar X i) - 1) := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    have hconc_t := hconc.2 hKstar hK (by linarith [ht.1, ht.2]) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconc_t
    have hsub : t * (riskSensitiveObjective P V₀ ρ n K X -
        riskSensitiveObjective P V₀ ρ n Kstar X) ≤
        riskSensitiveObjective P V₀ ρ n ((1 - t) • Kstar + t • K) X -
          riskSensitiveObjective P V₀ ρ n Kstar X := by
      linarith
    exact (le_inv_mul_iff₀ ht.1).mpr hsub
  have hsum_le : ∑ i : Fin m, K i * riskSensitiveKKTLhs P ρ n Kstar X i ≤ 1 := by
    calc ∑ i : Fin m, K i * riskSensitiveKKTLhs P ρ n Kstar X i
        ≤ ∑ i : Fin m, K i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hall_le i) (hK.nonneg i)
      _ = 1 := by simp [hK.sum_eq_one]
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hrhs_nonpos : (1 / (n : ℝ)) *
      ((∑ i : Fin m, K i * riskSensitiveKKTLhs P ρ n Kstar X i) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hinv_nonneg (sub_nonpos.mpr hsum_le)
  linarith

end OptimalityTheorems

end Papers.arxiv_2404_13371
