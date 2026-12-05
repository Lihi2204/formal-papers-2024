module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate derangement polynomials", arXiv:2410.09394, https://arxiv.org/abs/2410.09394.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09394.ProbabilisticSetup
public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial

/-!
# Probabilistic Degenerate Polynomials and Numbers Associated with $Y$

Definitions, exponential generating function analyticity and formal Taylor series at $0$, and
$Y = 1$ / boundary specializations for all probabilistic degenerate polynomial and number
sequences studied in Kim and Kim (`arXiv:2410.09394`):
- `probDegStirlingSecond` (${n \brace k}_{Y, \lambda}$),
- `probDegBellPoly` ($\phi_{n, \lambda}^Y(x)$),
- `probDegFubiniPoly` ($F_{n, \lambda}^Y(x)$),
- `probDegDerangementPoly` ($d_{n, \lambda}^Y(x)$) and `probDegDerangementNum` ($d_{n, \lambda}^Y$),
- `probDegEulerNum` ($\mathcal{E}_{n, \lambda}^Y$),
- `probDegRDerangementNum` ($d_{n, \lambda}^{(r, Y)}$),
- `probDegDerangementSecondPoly` ($D_{n, \lambda}^Y(x)$).

## Main declarations

- `Papers.arxiv_2410_09394.probDegStirlingSecond`,
  `Papers.arxiv_2410_09394.probDegStirlingSecond_invariance`,
  `Papers.arxiv_2410_09394.probDegStirlingSecond_eq_zero_of_lt`,
  `Papers.arxiv_2410_09394.taylorSeries_integral_degenerateExp_sub_one_pow_div_factorial`.
- `Papers.arxiv_2410_09394.probDegBellPoly`,
  `Papers.arxiv_2410_09394.taylorSeries_probDegBellEGF`.
- `Papers.arxiv_2410_09394.probDegFubiniPoly`,
  `Papers.arxiv_2410_09394.probDegFubiniPoly_eq_sum`,
  `Papers.arxiv_2410_09394.taylorSeries_probDegFubiniEGF`.
- `Papers.arxiv_2410_09394.probDegDerangementPoly`,
  `Papers.arxiv_2410_09394.probDegDerangementNum`,
  `Papers.arxiv_2410_09394.taylorSeries_probDegDerangementEGF`.
- `Papers.arxiv_2410_09394.probDegEulerNum`,
  `Papers.arxiv_2410_09394.taylorSeries_probDegEulerEGF`.
- `Papers.arxiv_2410_09394.probDegRDerangementNum`,
  `Papers.arxiv_2410_09394.taylorSeries_probDegRDerangementEGF`,
  `Papers.arxiv_2410_09394.probDegRDerangementNum_zero_order`.
- `Papers.arxiv_2410_09394.probDegDerangementSecondPoly`,
  `Papers.arxiv_2410_09394.taylorSeries_probDegDerangementSecondEGF`.

## Source correspondence

- `main.tex`:
  - Eq. `\eqref{12}`: `probDegStirlingSecond`
  - Eq. `\eqref{13}`: `probDegBellPoly`
  - Eq. `\eqref{14}`: `probDegFubiniPoly`
  - Eq. `\eqref{15}`: `probDegDerangementPoly`, `probDegDerangementNum`
  - Eq. `\eqref{26}`: `probDegEulerNum`
  - Eq. `\eqref{30}`: `probDegRDerangementNum`
  - Eq. `\eqref{35}`: `probDegDerangementSecondPoly`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_09394

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped PowerSeries

section ProbabilisticSequences

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probabilistic degenerate Stirling numbers of the second kind associated with $Y$
(Eq. `\eqref{12}`): ${n \brace k}_{Y, \lambda} =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k-j} E[(S_j)_{n, \lambda}]$. -/
noncomputable def probDegStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
      ∫ x, degenerateDescFactorial lam (partialSum Y j x) n ∂(Measure.infinitePi fun _ : ℕ ↦ μ)

/-- Definitional expansion of `probDegStirlingSecond`. -/
theorem probDegStirlingSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond Y μ lam n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ x, degenerateDescFactorial lam (partialSum Y j x) n
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := (rfl)

/-- Distribution invariance of `probDegStirlingSecond` for any i.i.d. sequence `(Z, ν)` with the
same marginal distribution as `Y`. -/
theorem probDegStirlingSecond_invariance {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : ℕ → Ω' → ℝ} (hZ_indep : iIndepFun Z ν)
    (hZ_id : ∀ i : ℕ, IdentDistrib (Z i) Y ν μ) (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond Y μ lam n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z i ω) n ∂ν := by
  rw [probDegStirlingSecond_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_degenerateDescFactorial_sum_eq hY hZ_indep hZ_id lam j n]

/-- Specialization $Y = 1$: ${n \brace k}_{1, \lambda} = {n \brace k}_\lambda$. -/
theorem probDegStirlingSecond_const_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond (fun _ : Ω ↦ (1 : ℝ)) μ lam n k = degenerateStirlingSecond lam n k := by
  rw [probDegStirlingSecond_def, degenerateStirlingSecond_eq_inv_factorial_mul_sum, one_div]
  simp only [eq_ratCast]; push_cast
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_degenerateDescFactorial_partialSum_const_one]

/-- Analyticity of $t \mapsto \frac{1}{k!}(E[e_\lambda^Y(t)] - 1)^k$ at $0$. -/
theorem analyticAt_integral_degenerateExp_sub_one_pow_div_factorial {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (k : ℕ) :
    AnalyticAt ℝ
      (fun t : ℝ ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) ^ k / (k.factorial : ℝ)) 0 :=
  (((analyticAt_integral_degenerateExp hY lam).sub analyticAt_const).pow k).div
    analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Formal Taylor expansion
$\frac{1}{k!} (E[e_\lambda^Y(t)] - 1)^k =
\sum_{n=0}^{\infty} {n \brace k}_{Y, \lambda} \frac{t^n}{n!}$. -/
theorem taylorSeries_integral_degenerateExp_sub_one_pow_div_factorial {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (lam : ℝ) (k : ℕ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) ^ k / (k.factorial : ℝ)) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n k := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  let f : ℕ → ℝ → ℝ := fun j t ↦
    ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
      ∫ x, Real.degenerateExp lam (partialSum Y j x) t ∂(Measure.infinitePi fun _ : ℕ ↦ μ)
  have hf_an : ∀ j : ℕ, AnalyticAt ℝ (f j) 0 := fun j ↦
    analyticAt_const.mul
      (analyticAt_integral_degenerateExp (zero_mem_interior_integrableExpSet_partialSum hY j) lam)
  have hev : (fun t : ℝ ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) ^ k) =ᶠ[𝓝 0]
      ∑ j ∈ Finset.range (k + 1), f j := by
    filter_upwards [eventually_abs_mul_lt_one lam] with t ht
    rw [Finset.sum_apply, sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]; rw [integral_degenerateExp_eq_mgf Y lam t ht,
      integral_degenerateExp_eq_mgf (partialSum Y j) lam t ht, mgf_partialSum hYm j]; ring
  rw [show (fun t : ℝ ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) ^ k / (k.factorial : ℝ)) =
        (k.factorial : ℝ)⁻¹ • (fun t : ℝ ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) ^ k) from
      funext fun t ↦ by simp [div_eq_inv_mul],
    TauCeti.taylorSeries_smul, TauCeti.taylorSeries_congr hev,
    TauCeti.taylorSeries_sum _ _ fun j _ ↦ hf_an j]
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_sum, PowerSeries.coeff_mk, probDegStirlingSecond_def]
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show f j = ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) • fun t ↦
        ∫ x, Real.degenerateExp lam (partialSum Y j x) t ∂(Measure.infinitePi fun _ : ℕ ↦ μ) from
      rfl,
    TauCeti.taylorSeries_smul, PowerSeries.coeff_smul, smul_eq_mul,
    taylorSeries_integral_degenerateExp (zero_mem_interior_integrableExpSet_partialSum hY j) lam,
    PowerSeries.coeff_mk]
  ring

private lemma constantCoeff_taylorSeries_exp_sub_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (lam : ℝ) :
    PowerSeries.constantCoeff
        (TauCeti.taylorSeries (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) 0) =
      0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
  simp

private lemma coeff_taylorSeries_exp_sub_one_pow {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (n k : ℕ) :
    PowerSeries.coeff n
        (TauCeti.taylorSeries
          (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) 0 ^ k) =
      (k.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n k) := by
  let g : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1
  have hg : AnalyticAt ℝ g 0 := (analyticAt_integral_degenerateExp hY lam).sub analyticAt_const
  have hc := congrArg (PowerSeries.coeff n)
    (taylorSeries_integral_degenerateExp_sub_one_pow_div_factorial hY lam k)
  rw [show (fun t : ℝ ↦ g t ^ k / (k.factorial : ℝ)) = (k.factorial : ℝ)⁻¹ • (g ^ k) from
      funext fun t ↦ by simp [div_eq_inv_mul],
    TauCeti.taylorSeries_smul, TauCeti.taylorSeries_pow hg k, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_mk] at hc
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc PowerSeries.coeff n (TauCeti.taylorSeries g 0 ^ k)
      = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ *
          PowerSeries.coeff n (TauCeti.taylorSeries g 0 ^ k)) := by field_simp [hk]
    _ = (k.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n k) := by
        rw [hc]

private lemma support_coeff_taylorSeries_exp_sub_one_pow_subset {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (lam : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    (fun k : ℕ ↦ c k • PowerSeries.coeff n
        (TauCeti.taylorSeries
          (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1) 0 ^ k)).support ⊆
      (Finset.range (n + 1) : Set ℕ) := by
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  apply hk
  rw [PowerSeries.coeff_of_lt_order n
    (lt_of_lt_of_le (by exact_mod_cast Nat.le_of_not_lt hnot)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k
        (constantCoeff_taylorSeries_exp_sub_one Y lam))),
    smul_zero]

/-- Vanishing above the diagonal: ${n \brace k}_{Y, \lambda} = 0$ for $n < k$. -/
theorem probDegStirlingSecond_eq_zero_of_lt {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) {n k : ℕ} (h : n < k) :
    probDegStirlingSecond Y μ lam n k = 0 := by
  have hc := coeff_taylorSeries_exp_sub_one_pow hY lam n k
  rw [PowerSeries.coeff_of_lt_order n
    (lt_of_lt_of_le (by exact_mod_cast h)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k
        (constantCoeff_taylorSeries_exp_sub_one Y lam)))] at hc
  have h1 := mul_eq_zero.mp hc.symm |>.resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  exact mul_eq_zero.mp h1 |>.resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))

/-- Probabilistic degenerate Bell polynomials associated with $Y$ (Eq. `\eqref{13}`):
$\phi_{n, \lambda}^Y(x) = \sum_{k=0}^n {n \brace k}_{Y, \lambda} x^k$. -/
noncomputable def probDegBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probDegStirlingSecond Y μ lam n k * x ^ k

/-- Definitional formula for `probDegBellPoly`. -/
theorem probDegBellPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) :
    probDegBellPoly Y μ lam x n =
      ∑ k ∈ Finset.range (n + 1), probDegStirlingSecond Y μ lam n k * x ^ k := (rfl)

@[simp]
theorem probDegBellPoly_zero (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (lam x : ℝ) :
    probDegBellPoly Y μ lam x 0 = 1 := by
  simp [probDegBellPoly_def, probDegStirlingSecond_def]

/-- Specialization $Y = 1$: $\phi_{n, \lambda}^1(x) = \phi_{n, \lambda}(x)$. -/
theorem probDegBellPoly_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (lam x : ℝ) (n : ℕ) :
    probDegBellPoly (fun _ : Ω ↦ (1 : ℝ)) μ lam x n = degenerateBellPoly lam x n := by
  simp [probDegBellPoly_def, degenerateBellPoly_def, probDegStirlingSecond_const_one]

/-- Analyticity of the probabilistic degenerate Bell EGF at $0$. -/
theorem analyticAt_probDegBellEGF {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (x * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))) 0 :=
  ((analyticAt_const.mul ((analyticAt_integral_degenerateExp hY lam).sub analyticAt_const)).rexp')

/-- Formal Taylor expansion of the probabilistic degenerate Bell EGF:
$\exp(x (E[e_\lambda^Y(t)] - 1)) = \sum_{n=0}^\infty \phi_{n, \lambda}^Y(x) \frac{t^n}{n!}$. -/
theorem taylorSeries_probDegBellEGF {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ Real.exp (x * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegBellPoly Y μ lam x n := by
  let g : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1
  have hg : AnalyticAt ℝ g 0 := (analyticAt_integral_degenerateExp hY lam).sub analyticAt_const
  have hf : AnalyticAt ℝ (fun u : ℝ ↦ Real.exp (x * u)) 0 :=
    (analyticAt_const.mul analyticAt_id).rexp'
  have hsub : PowerSeries.HasSubst (TauCeti.taylorSeries g 0) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_taylorSeries_exp_sub_one Y lam)
  rw [show (fun t : ℝ ↦ Real.exp (x * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))) =
        (fun u : ℝ ↦ Real.exp (x * u)) ∘ g from rfl,
    taylorSeries_comp_zero hf hg (by simp [g]), taylorSeries_exp_const_mul x]
  ext n
  rw [PowerSeries.coeff_subst' hsub, PowerSeries.coeff_mk, probDegBellPoly_def, Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (by
      simpa only [PowerSeries.coeff_mk] using
        support_coeff_taylorSeries_exp_sub_one_pow_subset Y lam
          (fun k ↦ (k.factorial : ℝ)⁻¹ * x ^ k) n)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk, smul_eq_mul, coeff_taylorSeries_exp_sub_one_pow hY lam n k]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]

/-- Probabilistic degenerate Fubini polynomials associated with $Y$ (Eq. `\eqref{14}`), defined
via the exponential generating function $\frac{1}{1 - x(E[e_\lambda^Y(t)] - 1)}$. -/
noncomputable def probDegFubiniPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (TauCeti.taylorSeries
      (fun t : ℝ ↦ (1 - x * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))⁻¹) 0)

/-- Definitional formula for `probDegFubiniPoly`. -/
theorem probDegFubiniPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) :
    probDegFubiniPoly Y μ lam x n = (n.factorial : ℝ) * PowerSeries.coeff n
      (TauCeti.taylorSeries
        (fun t : ℝ ↦ (1 - x * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))⁻¹) 0) := (rfl)

/-- Analyticity of the probabilistic degenerate Fubini EGF at $0$. -/
theorem analyticAt_probDegFubiniEGF {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - x * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))⁻¹) 0 := by
  let g : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1
  have hg : AnalyticAt ℝ g 0 := (analyticAt_integral_degenerateExp hY lam).sub analyticAt_const
  exact (analyticAt_inv_one_sub_const_mul x).comp_of_eq hg (by simp)

/-- Formal Taylor expansion of the probabilistic degenerate Fubini EGF:
$\frac{1}{1 - x(E[e_\lambda^Y(t)] - 1)} = \sum_{n=0}^\infty F_{n, \lambda}^Y(x) \frac{t^n}{n!}$. -/
theorem taylorSeries_probDegFubiniEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ (1 - x * (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1))⁻¹) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegFubiniPoly Y μ lam x n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, probDegFubiniPoly_def, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Explicit expansion $F_{n, \lambda}^Y(x) = \sum_{k=0}^n {n \brace k}_{Y, \lambda} k!\, x^k$. -/
theorem probDegFubiniPoly_eq_sum {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) (n : ℕ) :
    probDegFubiniPoly Y μ lam x n =
      ∑ k ∈ Finset.range (n + 1),
        probDegStirlingSecond Y μ lam n k * (k.factorial : ℝ) * x ^ k := by
  let g : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ - 1
  have hg : AnalyticAt ℝ g 0 := (analyticAt_integral_degenerateExp hY lam).sub analyticAt_const
  have hsub : PowerSeries.HasSubst (TauCeti.taylorSeries g 0) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_taylorSeries_exp_sub_one Y lam)
  have hts : TauCeti.taylorSeries (fun t : ℝ ↦ (1 - x * g t)⁻¹) 0 =
      (PowerSeries.mk fun k : ℕ ↦ x ^ k).subst (TauCeti.taylorSeries g 0) := by
    rw [show (fun t : ℝ ↦ (1 - x * g t)⁻¹) = (fun u : ℝ ↦ (1 - x * u)⁻¹) ∘ g from rfl,
      taylorSeries_comp_zero (analyticAt_inv_one_sub_const_mul x) hg (by simp [g]),
      taylorSeries_inv_one_sub_const_mul x]
  rw [probDegFubiniPoly_def, hts, PowerSeries.coeff_subst' hsub,
    finsum_eq_sum_of_support_subset _ (by
      simpa only [PowerSeries.coeff_mk] using
        support_coeff_taylorSeries_exp_sub_one_pow_subset Y lam (fun k ↦ x ^ k) n),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk, smul_eq_mul, coeff_taylorSeries_exp_sub_one_pow hY lam n k]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

@[simp]
theorem probDegFubiniPoly_zero (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam x : ℝ) :
    probDegFubiniPoly Y μ lam x 0 = 1 := by
  rw [probDegFubiniPoly_def, Nat.factorial_zero, Nat.cast_one, one_mul, TauCeti.coeff_taylorSeries,
    iterate_zero, id_eq]
  simp

/-- Specialization $Y = 1$: $F_{n, \lambda}^1(x) = F_{n, \lambda}(x)$. -/
theorem probDegFubiniPoly_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (lam x : ℝ)
    (n : ℕ) :
    probDegFubiniPoly (fun _ : Ω ↦ (1 : ℝ)) μ lam x n = degenerateFubiniPoly lam x n := by
  have hY : (0 : ℝ) ∈ interior (integrableExpSet (fun _ : Ω ↦ (1 : ℝ)) μ) := by
    simp [integrableExpSet]
  rw [probDegFubiniPoly_eq_sum hY, degenerateFubiniPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probDegStirlingSecond_const_one]; ring

/-- Probabilistic degenerate derangement polynomials associated with $Y$ (Eq. `\eqref{15}`),
defined via
$\frac{1}{1 - t} E[e_\lambda^{x - Y}(t)] = \sum_{n=0}^\infty d_{n, \lambda}^Y(x) \frac{t^n}{n!}$. -/
noncomputable def probDegDerangementPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (TauCeti.taylorSeries
      (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ) 0)

/-- Probabilistic degenerate derangement numbers $d_{n, \lambda}^Y = d_{n, \lambda}^Y(0)$. -/
noncomputable def probDegDerangementNum (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) : ℝ :=
  probDegDerangementPoly Y μ lam 0 n

/-- Definitional formula for `probDegDerangementPoly`. -/
theorem probDegDerangementPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) :
    probDegDerangementPoly Y μ lam x n = (n.factorial : ℝ) * PowerSeries.coeff n
      (TauCeti.taylorSeries
        (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ) 0) := (rfl)

/-- Definitional formula for `probDegDerangementNum`. -/
theorem probDegDerangementNum_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probDegDerangementNum Y μ lam n = probDegDerangementPoly Y μ lam 0 n := (rfl)

/-- Analyticity of the probabilistic degenerate derangement EGF at $0$. -/
theorem analyticAt_probDegDerangementEGF {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ) 0 :=
  ((analyticAt_const.sub analyticAt_id).inv (by norm_num)).mul
    (analyticAt_integral_degenerateExp_const_sub hY lam x)

/-- Formal Taylor expansion Eq. `\eqref{15}`:
$\frac{1}{1 - t} E[e_\lambda^{x - Y}(t)] = \sum_{n=0}^\infty d_{n, \lambda}^Y(x) \frac{t^n}{n!}$. -/
theorem taylorSeries_probDegDerangementEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (x - Y ω) t ∂μ) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegDerangementPoly Y μ lam x n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, probDegDerangementPoly_def, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Formal Taylor expansion for `probDegDerangementNum`. -/
theorem taylorSeries_probDegDerangementNumEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegDerangementNum Y μ lam n := by
  simpa only [probDegDerangementNum_def, zero_sub] using
    taylorSeries_probDegDerangementEGF Y μ lam 0

@[simp]
theorem probDegDerangementPoly_zero (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam x : ℝ) :
    probDegDerangementPoly Y μ lam x 0 = 1 := by
  rw [probDegDerangementPoly_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    TauCeti.coeff_taylorSeries, iterate_zero, id_eq]
  simp

@[simp]
theorem probDegDerangementNum_zero (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) :
    probDegDerangementNum Y μ lam 0 = 1 := by
  simp [probDegDerangementNum_def]

/-- Specialization $Y = 1$: $d_{n, \lambda}^1(x) = d_{n, \lambda}(x)$. -/
theorem probDegDerangementPoly_const_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam x : ℝ) (n : ℕ) :
    probDegDerangementPoly (fun _ : Ω ↦ (1 : ℝ)) μ lam x n = degDerangementPoly lam x n := by
  have heq : (fun t : ℝ ↦ (1 - t)⁻¹ * ∫ _ : Ω, Real.degenerateExp lam (x - 1) t ∂μ) =
      fun t : ℝ ↦ (1 - t)⁻¹ * Real.degenerateExp lam (x - 1) t := by
    ext t; simp
  rw [probDegDerangementPoly_def, heq, taylorSeries_degDerangementEGF lam x, PowerSeries.coeff_mk]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Specialization $Y = 1$, $x = 0$: $d_{n, \lambda}^1 = d_{n, \lambda}$. -/
theorem probDegDerangementNum_const_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (n : ℕ) :
    probDegDerangementNum (fun _ : Ω ↦ (1 : ℝ)) μ lam n = degDerangementNum lam n := by
  simpa [probDegDerangementNum_def, degDerangementNum_def] using
    probDegDerangementPoly_const_one μ lam 0 n

/-- Probabilistic degenerate Euler numbers associated with $Y$ (Eq. `\eqref{26}`):
$\frac{2}{E[e_\lambda^Y(t)] + 1} = \sum_{n=0}^\infty \mathcal{E}_{n, \lambda}^Y \frac{t^n}{n!}$. -/
noncomputable def probDegEulerNum (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (TauCeti.taylorSeries (fun t : ℝ ↦ 2 / (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ + 1)) 0)

/-- Definitional formula for `probDegEulerNum`. -/
theorem probDegEulerNum_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probDegEulerNum Y μ lam n = (n.factorial : ℝ) * PowerSeries.coeff n
      (TauCeti.taylorSeries
        (fun t : ℝ ↦ 2 / (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ + 1)) 0) := (rfl)

/-- Analyticity of the probabilistic degenerate Euler EGF at $0$. -/
theorem analyticAt_probDegEulerEGF {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ 2 / (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ + 1)) 0 := by
  refine analyticAt_const.div ((analyticAt_integral_degenerateExp hY lam).add analyticAt_const) ?_
  simp

/-- Formal Taylor expansion Eq. `\eqref{26}`:
$\frac{2}{E[e_\lambda^Y(t)] + 1} = \sum_{n=0}^\infty \mathcal{E}_{n, \lambda}^Y \frac{t^n}{n!}$. -/
theorem taylorSeries_probDegEulerEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ 2 / (∫ ω, Real.degenerateExp lam (Y ω) t ∂μ + 1)) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegEulerNum Y μ lam n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, probDegEulerNum_def, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

@[simp]
theorem probDegEulerNum_zero (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (lam : ℝ) :
    probDegEulerNum Y μ lam 0 = 1 := by
  rw [probDegEulerNum_def, Nat.factorial_zero, Nat.cast_one, one_mul, TauCeti.coeff_taylorSeries,
    iterate_zero, id_eq]
  simp; norm_num

/-- Probabilistic degenerate $r$-derangement numbers associated with $Y$ (Eq. `\eqref{30}`):
$\frac{t^r}{(1 - t)^{r+1}} E[e_\lambda^{-Y}(t)] =
\sum_{n=0}^\infty d_{n, \lambda}^{(r, Y)} \frac{t^n}{n!}$. -/
noncomputable def probDegRDerangementNum (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (r n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (TauCeti.taylorSeries
      (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0)

/-- Definitional formula for `probDegRDerangementNum`. -/
theorem probDegRDerangementNum_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (r n : ℕ) :
    probDegRDerangementNum Y μ lam r n = (n.factorial : ℝ) * PowerSeries.coeff n
      (TauCeti.taylorSeries
        (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0) :=
  (rfl)

/-- Analyticity of the probabilistic degenerate $r$-derangement EGF at $0$. -/
theorem analyticAt_probDegRDerangementEGF {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (r : ℕ) :
    AnalyticAt ℝ
      (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 :=
  ((analyticAt_id.pow r).div ((analyticAt_const.sub analyticAt_id).pow (r + 1)) (by norm_num)).mul
    (analyticAt_integral_degenerateExp_neg hY lam)

/-- Formal Taylor expansion Eq. `\eqref{30}`:
$\frac{t^r}{(1 - t)^{r+1}} E[e_\lambda^{-Y}(t)] =
\sum_{n=0}^\infty d_{n, \lambda}^{(r, Y)} \frac{t^n}{n!}$. -/
theorem taylorSeries_probDegRDerangementEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (r : ℕ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * probDegRDerangementNum Y μ lam r n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, probDegRDerangementNum_def, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Order $r = 0$ specialization: $d_{n, \lambda}^{(0, Y)} = d_{n, \lambda}^Y$. -/
@[simp]
theorem probDegRDerangementNum_zero_order (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probDegRDerangementNum Y μ lam 0 n = probDegDerangementNum Y μ lam n := by
  simp only [probDegRDerangementNum_def, probDegDerangementNum_def, probDegDerangementPoly_def,
    pow_zero, zero_add, pow_one, one_div, zero_sub]

/-- Probabilistic degenerate derangement polynomials of the second kind associated with $Y$
(Eq. `\eqref{35}`):
$\frac{1}{1 - x t} E[e_\lambda^{-Y}(t)] = \sum_{n=0}^\infty D_{n, \lambda}^Y(x) \frac{t^n}{n!}$. -/
noncomputable def probDegDerangementSecondPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ)
    (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n
    (TauCeti.taylorSeries
      (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0)

/-- Definitional formula for `probDegDerangementSecondPoly`. -/
theorem probDegDerangementSecondPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) :
    probDegDerangementSecondPoly Y μ lam x n = (n.factorial : ℝ) * PowerSeries.coeff n
      (TauCeti.taylorSeries
        (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0) := (rfl)

/-- Analyticity of the second-kind probabilistic degenerate derangement EGF at $0$. -/
theorem analyticAt_probDegDerangementSecondEGF {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 :=
  (analyticAt_inv_one_sub_const_mul x).mul (analyticAt_integral_degenerateExp_neg hY lam)

/-- Formal Taylor expansion Eq. `\eqref{35}`:
$\frac{1}{1 - x t} E[e_\lambda^{-Y}(t)] = \sum_{n=0}^\infty D_{n, \lambda}^Y(x) \frac{t^n}{n!}$. -/
theorem taylorSeries_probDegDerangementSecondEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ ω, Real.degenerateExp lam (-Y ω) t ∂μ) 0 =
      PowerSeries.mk fun n : ℕ ↦
        (n.factorial : ℝ)⁻¹ * probDegDerangementSecondPoly Y μ lam x n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, probDegDerangementSecondPoly_def, ← mul_assoc, inv_mul_cancel₀ hn,
    one_mul]

@[simp]
theorem probDegDerangementSecondPoly_zero (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam x : ℝ) :
    probDegDerangementSecondPoly Y μ lam x 0 = 1 := by
  rw [probDegDerangementSecondPoly_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    TauCeti.coeff_taylorSeries, iterate_zero, id_eq]
  simp

@[simp]
theorem probDegDerangementSecondPoly_one_right (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probDegDerangementSecondPoly Y μ lam 1 n = probDegDerangementNum Y μ lam n := by
  simp [probDegDerangementSecondPoly_def, probDegDerangementNum_def, probDegDerangementPoly_def]

/-- Specialization $Y = 1$: $D_{n, \lambda}^1(x) = D_{n, \lambda}(x)$. -/
theorem probDegDerangementSecondPoly_const_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam x : ℝ) (n : ℕ) :
    probDegDerangementSecondPoly (fun _ : Ω ↦ (1 : ℝ)) μ lam x n =
      degDerangementSecondPoly lam x n := by
  have heq : (fun t : ℝ ↦ (1 - x * t)⁻¹ * ∫ _ : Ω, Real.degenerateExp lam (-1) t ∂μ) =
      fun t : ℝ ↦ (1 - x * t)⁻¹ * Real.degenerateExp lam (-1) t := by
    ext t; simp
  rw [probDegDerangementSecondPoly_def, heq, taylorSeries_degDerangementSecondEGF lam x,
    PowerSeries.coeff_mk]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end ProbabilisticSequences

end Papers.arxiv_2410_09394
