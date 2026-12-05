module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.LocalPolynomial
public import Papers.arxiv_2409_16585.Model
public import Papers.arxiv_2409_16585.SpeckleLowerL2

import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Speckle Noise `L^2` Minimax Risk, Scaling Bridge, and Concentration Inequalities

Two-sided `L^2([0, 1])` minimax risk `speckleMinimaxRiskL2` for estimating a function
`f ∈ boundedHolderClass h_low β L` from equispaced speckle observations
`Y_i = f(i / n) ξ_i + τ_i` (`ξ_i ~ N(0, 1)`, `τ_i ~ N(0, σ^2)`), proved under standard Lean
axioms via the debiased squared local-polynomial estimator
`gHat(x) = ∑ i, (Y_i^2 - σ^2) W_{ni}^*(x)` and its clamped square root
`fHat(x) = √(max 0 (gHat(x)))`, combined with the lower bound from
`Papers.arxiv_2409_16585.SpeckleLowerL2`, the multiplicative-noise scaling bridge, `[0, 1]`
`holderClass` derivative and product bounds, supremum non-i.i.d. Berry–Esseen, and heterogeneous
sub-exponential Bernstein concentration from `arXiv:2409.16585`
(`ex_article_ReviewPhase2.tex`).

## Main declarations

* Estimators & measurability: `speckleSqLpeEstimator`, `speckleSqLpeEstimator_def`,
  `speckleSqLpeEstimator_apply`, `speckleLpeEstimator`, `speckleLpeEstimator_def`,
  `speckleLpeEstimator_apply`, `measurable_speckleSqLpeEstimator`,
  `measurable_speckleLpeEstimator`.
* Square-root transfer: `sq_sqrt_max_zero_sub_le`.
* Coordinate laws & risk bounds: `iIndepFun_coord_speckleSampleMeasure`,
  `hasLaw_coord_speckleSampleMeasure`, `exists_l2RiskOnUnit_speckleSqLpeEstimator_sq_le`,
  `exists_l2RiskOnUnit_speckleLpeEstimator_le`.
* Minimax `L^2` upper bounds, sign/scaling bridges & exact `Θ` rate:
  `speckleMinimaxRiskL2_upper_uniform`, `toReal_speckleMinimaxRiskL2_upper_uniform`,
  `speckleMinimaxRiskL2_upper_isBigO`, `speckleMinimaxRiskL2_upper_nonvacuity_witness`,
  `speckleSampleMeasure_eq_abs`, `speckleMinimaxRiskL2_eq_abs`, `speckleMinimaxRiskLInf_eq_abs`,
  `map_div_generalSpeckleGenerator_eq_speckleSampleMeasure`,
  `speckleMinimaxRiskL2_uniform_bounds`, `speckleMinimaxRiskL2_bounds`,
  `speckleMinimaxRiskL2_isTheta`, `speckleMinimaxRiskL2_nonvacuity_witness`.
* Paper-carrier Hölder, Berry–Esseen & Bernstein lemmas:
  `exists_holderClass_iteratedDerivWithin_bound`, `exists_holderClass_mul`,
  `sSup_berryEsseen_non_iid_kappa_fin`, `bernstein_orliczPsi1_heterogeneous_tail`.

## Source correspondence & errata

From `ex_article_ReviewPhase2.tex`:
* `\label{remark: scaling}` (`L130–137`):
  `map_div_generalSpeckleGenerator_eq_speckleSampleMeasure`.
* `\label{l_2}` / `\label{current bounds}` (`L249–254`) and `\label{ssec:upper:lpe}`
  (`L967–1106`), `\label{eq:upper_biasPvar}` (`L1073–1079`),
  `\label{optimized choice for $h_n$}` (`L1082–1084`),
  `\label{passing from square to no square}` (`L1096–1105`):
  `speckleMinimaxRiskL2_upper_uniform`, `speckleMinimaxRiskL2_uniform_bounds`,
  `speckleMinimaxRiskL2_bounds`, `speckleMinimaxRiskL2_isTheta`.
* `\label{berstein's inequality for sub-exponential distribution}` (`L401–408`),
  `\label{BE}` (`L412–417`), `\label{lem: all derivatives}` (`L447–449`), and
  `\label{lem: product is holder}` (`L518–520`):
  `bernstein_orliczPsi1_heterogeneous_tail`, `sSup_berryEsseen_non_iid_kappa_fin`,
  `exists_holderClass_iteratedDerivWithin_bound`, `exists_holderClass_mul`.
* Source discrepancies & domain notes:
  1. `L152`, `L252` (Erratum 1): `Σ_h(β, L)` requires `0 < h_low < 1` for non-degeneracy
     (`h_low = 1` collapses `Σ_h` to `{1}`), which is needed for the two-sided `\label{l_2}`
     theorem; the upper bound theorems (`speckleMinimaxRiskL2_upper_uniform`,
     `toReal_speckleMinimaxRiskL2_upper_uniform`, `speckleMinimaxRiskL2_upper_isBigO`) hold for
     all `0 < h_low` without assuming `h_low < 1`.
  2. `L401–408` (Erratum 7): heterogeneous sub-exponential Bernstein inequality carries the
     two-sided prefactor `2` (Vershynin, Theorem 2.8.1).
  3. `L990–995`, `L1026–1036` (Errata 3–4): use the `(n * h)⁻¹`-normalized Gram matrix
     `equispacedRectWeight` under `h ≤ 1 / 2` and `lpeMinEffectiveSample k ≤ n * h` (handled for
     small `n` or large `σ` via `speckleMinimaxRiskL2_le_one`).
  4. `L1101` (Erratum 6): replace the false factor `h_low ^ 2` by `(h_low ^ 2)⁻¹` in
     `sq_sqrt_max_zero_sub_le`, applied to the nonnegative clamped estimator `max 0 gHat`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2409_16585

/-! ### 1. Speckle Local-Polynomial Estimators and Joint Measurability -/

section Estimators

-- Source correspondence: L999.
/-- Unclamped squared-function local-polynomial estimator
`\hat{g}_n(x) = ∑_{i=1}^n (Y_i^2 - σ^2) W_{ni}^*(x)`. -/
def speckleSqLpeEstimator (k n : ℕ) (h σ : ℝ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  localPolynomialEstimator k n h (fun i ↦ y i ^ 2 - σ ^ 2) x
/-- Definitional unfolding of `speckleSqLpeEstimator`. -/
theorem speckleSqLpeEstimator_def (k n : ℕ) (h σ : ℝ) (y : Fin n → ℝ) :
    speckleSqLpeEstimator k n h σ y =
      fun x ↦ localPolynomialEstimator k n h (fun i ↦ y i ^ 2 - σ ^ 2) x := rfl
/-- Pointwise evaluation of `speckleSqLpeEstimator`. -/
@[simp, grind =] theorem speckleSqLpeEstimator_apply (k n : ℕ) (h σ : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    speckleSqLpeEstimator k n h σ y x =
      localPolynomialEstimator k n h (fun i ↦ y i ^ 2 - σ ^ 2) x := rfl

-- Source correspondence: L1096–1105.
/-- Clamped local-polynomial speckle estimator
`\hat{f}_n(x) = √(max 0 (\hat{g}_n(x)))`. -/
def speckleLpeEstimator (k n : ℕ) (h σ : ℝ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (max 0 (speckleSqLpeEstimator k n h σ y x))
/-- Definitional unfolding of `speckleLpeEstimator`. -/
theorem speckleLpeEstimator_def (k n : ℕ) (h σ : ℝ) (y : Fin n → ℝ) :
    speckleLpeEstimator k n h σ y =
      fun x ↦ Real.sqrt (max 0 (speckleSqLpeEstimator k n h σ y x)) := rfl
/-- Pointwise evaluation of `speckleLpeEstimator`. -/
@[simp, grind =] theorem speckleLpeEstimator_apply (k n : ℕ) (h σ : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    speckleLpeEstimator k n h σ y x = Real.sqrt (max 0 (speckleSqLpeEstimator k n h σ y x)) := rfl

/-- Joint Borel measurability of `(y, x) ↦ speckleSqLpeEstimator k n h σ y x`. -/
theorem measurable_speckleSqLpeEstimator (k n : ℕ) (h σ : ℝ) :
    Measurable (Function.uncurry (speckleSqLpeEstimator k n h σ)) := by
  change Measurable ((Function.uncurry fun z x ↦ localPolynomialEstimator k n h z x) ∘
    fun p : (Fin n → ℝ) × ℝ ↦ (fun i ↦ p.1 i ^ 2 - σ ^ 2, p.2))
  exact (measurable_localPolynomialEstimator k n h).comp
    ((measurable_pi_iff.mpr fun i ↦
      (((measurable_pi_apply i).comp measurable_fst).pow_const 2).sub_const (σ ^ 2)).prodMk
      measurable_snd)

/-- Joint Borel measurability of `(y, x) ↦ speckleLpeEstimator k n h σ y x`. -/
theorem measurable_speckleLpeEstimator (k n : ℕ) (h σ : ℝ) :
    Measurable (Function.uncurry (speckleLpeEstimator k n h σ)) :=
  Real.continuous_sqrt.measurable.comp
    (measurable_const.max (measurable_speckleSqLpeEstimator k n h σ))

end Estimators

/-! ### 2. Repaired Square-Root Transfer Inequality (`L1101`) -/

section SqrtTransfer

-- Source correspondence: L1101 (Erratum 6 repair).
/-- Square-root transfer inequality for clamped nonnegative estimators:
for `0 < h_low ≤ a` and arbitrary `u : ℝ`, `(√(max 0 u) - a)^2 ≤ (u - a^2)^2 / h_low^2`. -/
theorem sq_sqrt_max_zero_sub_le {h_low a : ℝ} (hh : 0 < h_low) (ha : h_low ≤ a) (u : ℝ) :
    (Real.sqrt (max 0 u) - a) ^ 2 ≤ (u - a ^ 2) ^ 2 / h_low ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hh)]
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_right hu]
    set s : ℝ := Real.sqrt u; have hs0 : 0 ≤ s := Real.sqrt_nonneg u
    have hsq : s ^ 2 = u := Real.sq_sqrt hu; have hsa : h_low ^ 2 ≤ (s + a) ^ 2 := by nlinarith
    calc (s - a) ^ 2 * h_low ^ 2 ≤ (s - a) ^ 2 * (s + a) ^ 2 :=
          mul_le_mul_of_nonneg_left hsa (sq_nonneg _)
      _ = (s ^ 2 - a ^ 2) ^ 2 := by ring
      _ = (u - a ^ 2) ^ 2 := by rw [hsq]
  · rw [max_eq_left hu.le, Real.sqrt_zero, zero_sub, neg_sq]
    have ha2 : h_low ^ 2 ≤ a ^ 2 := by nlinarith
    have hsq : (a ^ 2) ^ 2 ≤ (a ^ 2 - u) ^ 2 := by nlinarith [sq_nonneg a]
    calc a ^ 2 * h_low ^ 2 ≤ a ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg a)
      _ = (a ^ 2) ^ 2 := by ring
      _ ≤ (a ^ 2 - u) ^ 2 := hsq
      _ = (u - a ^ 2) ^ 2 := by ring

end SqrtTransfer

/-! ### 3. Coordinate Independence, Bias-Variance Decomposition, and `L^2` Risk Bounds -/

section BiasAndVariance

/-- Under `speckleSampleMeasure n σ f`, the coordinate observations `y ↦ y i` are jointly
independent. -/
theorem iIndepFun_coord_speckleSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) (speckleSampleMeasure n σ f) := by
  rw [speckleSampleMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Under `speckleSampleMeasure n σ f`, the `i`-th coordinate observation `y ↦ y i` has law
`gaussianReal 0 (speckleVariance n σ f i)`. -/
theorem hasLaw_coord_speckleSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    HasLaw (fun y : Fin n → ℝ ↦ y i) (gaussianReal 0 (speckleVariance n σ f i))
      (speckleSampleMeasure n σ f) := by
  rw [speckleSampleMeasure_def]
  exact ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

private lemma memLp_sq_two_gaussianReal (v : ℝ≥0) :
    MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 v) := by
  have h4 : Integrable (fun t : ℝ ↦ (t ^ 2) ^ 2) (gaussianReal 0 v) := by
    refine ((memLp_id_gaussianReal' 4 (by simp)).integrable_norm_pow (p := 4)
      (by norm_num)).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [id_eq]; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2 h4

private lemma integral_sq_sub_coe_gaussianReal (v : ℝ≥0) :
    ∫ t, (t ^ 2 - (v : ℝ)) ∂gaussianReal 0 v = 0 := by
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 v) :=
    (memLp_sq_two_gaussianReal v).integrable one_le_two
  rw [integral_sub hsq (integrable_const (v : ℝ)), TauCeti.Probability.integral_sq_gaussianReal,
    integral_const, probReal_univ, one_smul]; ring

private lemma integral_sq_sub_coe_sq_gaussianReal (v : ℝ≥0) :
    ∫ t, (t ^ 2 - (v : ℝ)) ^ 2 ∂gaussianReal 0 v = 2 * (v : ℝ) ^ 2 := by
  have hv2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 v) :=
    (memLp_sq_two_gaussianReal v).integrable one_le_two
  have hv4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 v) :=
    (memLp_sq_two_gaussianReal v).integrable_sq.congr (ae_of_all _ fun t ↦ by ring)
  have hv24 : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * (v : ℝ) * t ^ 2) (gaussianReal 0 v) :=
    hv4.sub (hv2.const_mul (2 * (v : ℝ)))
  have hrew : (fun t : ℝ ↦ (t ^ 2 - (v : ℝ)) ^ 2) =
      fun t ↦ (t ^ 4 - 2 * (v : ℝ) * t ^ 2) + (v : ℝ) ^ 2 := by ext t; ring
  have hadd : ∫ t, ((t ^ 4 - 2 * (v : ℝ) * t ^ 2) + (v : ℝ) ^ 2) ∂gaussianReal 0 v =
      ∫ t, (t ^ 4 - 2 * (v : ℝ) * t ^ 2) ∂gaussianReal 0 v +
        ∫ _ : ℝ, (v : ℝ) ^ 2 ∂gaussianReal 0 v := by
    simpa only [Pi.add_apply] using integral_add hv24 (integrable_const ((v : ℝ) ^ 2))
  have hsub : ∫ t, (t ^ 4 - 2 * (v : ℝ) * t ^ 2) ∂gaussianReal 0 v =
      ∫ t, t ^ 4 ∂gaussianReal 0 v - ∫ t, (2 * (v : ℝ) * t ^ 2) ∂gaussianReal 0 v := by
    simpa only [Pi.sub_apply] using integral_sub hv4 (hv2.const_mul (2 * (v : ℝ)))
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  simp only [sub_zero] at h4
  rw [hrew, hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_sq_gaussianReal, h4]; ring

private lemma integral_add_sum_sq_speckleSampleMeasure (n : ℕ) (σ : ℝ) (f : ℝ → ℝ)
    (w : Fin n → ℝ) (b : ℝ) :
    Integrable (fun y : Fin n → ℝ ↦
        (b + ∑ i : Fin n, w i * (y i ^ 2 - (speckleVariance n σ f i : ℝ))) ^ 2)
      (speckleSampleMeasure n σ f) ∧
      ∫ y : Fin n → ℝ,
          (b + ∑ i : Fin n, w i * (y i ^ 2 - (speckleVariance n σ f i : ℝ))) ^ 2
        ∂speckleSampleMeasure n σ f =
        b ^ 2 + ∑ i : Fin n, w i ^ 2 * (2 * (speckleVariance n σ f i : ℝ) ^ 2) := by
  let μ : Fin n → Measure ℝ := fun i ↦ gaussianReal 0 (speckleVariance n σ f i)
  let Z : Fin n → ℝ → ℝ := fun i t ↦ t ^ 2 - (speckleVariance n σ f i : ℝ)
  let X : Fin n → ℝ → ℝ := fun i t ↦ w i * Z i t
  let S : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, X i (y i)
  have hP : speckleSampleMeasure n σ f = Measure.pi μ := speckleSampleMeasure_def n σ f
  have hZ_lp : ∀ i : Fin n, MemLp (Z i) 2 (μ i) := fun i ↦
    (memLp_sq_two_gaussianReal _).sub (memLp_const _)
  have hX_lp : ∀ i : Fin n, MemLp (X i) 2 (μ i) := fun i ↦ (hZ_lp i).const_mul (w i)
  have hXi_lp : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ ↦ X i (y i)) 2 (Measure.pi μ) := fun i ↦
    (hX_lp i).comp_measurePreserving (measurePreserving_eval μ i)
  have hS_lp : MemLp S 2 (Measure.pi μ) := by
    simpa [S] using memLp_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hXi_lp i
  have htot_int : Integrable (fun y ↦ (b + S y) ^ 2) (Measure.pi μ) :=
    ((memLp_const b).add hS_lp).integrable_sq
  have hS_int : Integrable S (Measure.pi μ) := hS_lp.integrable one_le_two
  have hS_sq_int : Integrable (fun y ↦ S y ^ 2) (Measure.pi μ) := hS_lp.integrable_sq
  have hS_mean : ∫ y, S y ∂Measure.pi μ = 0 := by
    simp only [S]; rw [integral_finsetSum _ fun i _ ↦ (hXi_lp i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcomp := (hasLaw_coord_speckleSampleMeasure n σ f i).integral_comp
      (hX_lp i).aestronglyMeasurable
    rw [hP] at hcomp; change ∫ y, X i (y i) ∂Measure.pi μ = _
    rw [show (fun y : Fin n → ℝ ↦ X i (y i)) = X i ∘ fun y : Fin n → ℝ ↦ y i from rfl, hcomp]
    dsimp only [X, Z, μ]; rw [integral_const_mul, integral_sq_sub_coe_gaussianReal, mul_zero]
  have hvar_sum : ∫ y, S y ^ 2 ∂Measure.pi μ =
      ∑ i : Fin n, w i ^ 2 * (2 * (speckleVariance n σ f i : ℝ) ^ 2) := by
    have hS_sum : S = ∑ i : Fin n, fun y : Fin n → ℝ ↦ X i (y i) := by ext y; simp [S]
    rw [(variance_of_integral_eq_zero hS_lp.aemeasurable hS_mean).symm, hS_sum,
      variance_sum_pi hX_lp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hZi : Var[Z i; μ i] = 2 * (speckleVariance n σ f i : ℝ) ^ 2 := by
      rw [variance_of_integral_eq_zero (hZ_lp i).aemeasurable
        (integral_sq_sub_coe_gaussianReal _)]
      exact integral_sq_sub_coe_sq_gaussianReal _
    rw [show X i = fun t ↦ w i * Z i t from rfl, variance_const_mul, hZi]
  have hrew : (fun y ↦ (b + S y) ^ 2) = fun y ↦ (b ^ 2 + 2 * b * S y) + S y ^ 2 := by ext y; ring
  have hadd1 : ∫ y, ((b ^ 2 + 2 * b * S y) + S y ^ 2) ∂Measure.pi μ =
      ∫ y, (b ^ 2 + 2 * b * S y) ∂Measure.pi μ + ∫ y, S y ^ 2 ∂Measure.pi μ := by
    simpa only [Pi.add_apply] using
      integral_add ((integrable_const (b ^ 2)).add (hS_int.const_mul (2 * b))) hS_sq_int
  have hadd2 : ∫ y, (b ^ 2 + 2 * b * S y) ∂Measure.pi μ =
      ∫ _ : Fin n → ℝ, b ^ 2 ∂Measure.pi μ + ∫ y, (2 * b * S y) ∂Measure.pi μ := by
    simpa only [Pi.add_apply] using
      integral_add (integrable_const (b ^ 2)) (hS_int.const_mul (2 * b))
  have hint_eq : ∫ y, (b + S y) ^ 2 ∂Measure.pi μ = b ^ 2 + ∫ y, S y ^ 2 ∂Measure.pi μ := by
    rw [hrew, hadd1, hadd2, integral_const, probReal_univ, one_smul,
      integral_const_mul, hS_mean, mul_zero, add_zero]
  rw [hP]; exact ⟨htot_int, hint_eq.trans (by rw [hvar_sum])⟩

private lemma two_mul_speckleVariance_sq_le {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh0 : 0 < h_low) {f : ℝ → ℝ} (hf : f ∈ boundedHolderClass h_low β L) (i : Fin n) :
    2 * (speckleVariance n σ f i : ℝ) ^ 2 ≤ 8 * max 1 (σ ^ 4) := by
  have hbd := hf.2 (gridPoint n i) (gridPoint_mem_Icc hn i)
  have hf_nn : 0 ≤ f (gridPoint n i) := hh0.le.trans hbd.1
  have hfsq_le : f (gridPoint n i) ^ 2 ≤ 1 := by nlinarith [hbd.2]
  have hvar_le : (speckleVariance n σ f i : ℝ) ≤ 1 + σ ^ 2 := by
    rw [coe_speckleVariance]; linarith
  have hvar_nn : 0 ≤ (speckleVariance n σ f i : ℝ) := (speckleVariance n σ f i).coe_nonneg
  have hsq_le : (speckleVariance n σ f i : ℝ) ^ 2 ≤ (1 + σ ^ 2) ^ 2 := by nlinarith
  have hquad : (1 + σ ^ 2) ^ 2 ≤ 2 * (1 + σ ^ 4) := by nlinarith [sq_nonneg (1 - σ ^ 2)]
  have hmax : 1 + σ ^ 4 ≤ 2 * max 1 (σ ^ 4) :=
    add_le_add (le_max_left 1 (σ ^ 4)) (le_max_right 1 (σ ^ 4)) |>.trans_eq (two_mul _).symm
  linarith

-- Source correspondence: L1008–1079.
/-- Uniform `L^2([0, 1])` risk bound for the unclamped squared-function estimator
`speckleSqLpeEstimator` targeting `fun x ↦ f x ^ 2`. -/
theorem exists_l2RiskOnUnit_speckleSqLpeEstimator_sq_le {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {h σ : ℝ}, 0 < h → h ≤ 1 / 2 →
      lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h →
      ∀ {f : ℝ → ℝ}, f ∈ boundedHolderClass h_low β L →
        l2RiskOnUnit (speckleSampleMeasure n σ f)
            (speckleSqLpeEstimator (Real.holderOrder β) n h σ) (fun x ↦ f x ^ 2) ≤
          ENNReal.ofReal (C * (h ^ (2 * β) + max 1 (σ ^ 4) / ((n : ℝ) * h))) := by
  obtain ⟨C_sq, hC_sq_pos, hC_sq⟩ := exists_holderClass_sq hβ hL
  set k : ℕ := Real.holderOrder β
  set C_bias : ℝ := lpeWeightBound k * C_sq / (k.factorial : ℝ)
  set C : ℝ := max (C_bias ^ 2) (8 * lpeWeightBound k ^ 2)
  have hwb_pos : 0 < lpeWeightBound k := lpeWeightBound_pos k
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 8 * lpeWeightBound k ^ 2)
    (le_max_right _ _)
  refine ⟨C, hC_pos, fun {n} hn {h σ} hh0' hh1 hnh {f} hf ↦ ?_⟩
  have hf_abs : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ 1 := fun x hx ↦
    abs_le.mpr ⟨by linarith [(hf.2 x hx).1], (hf.2 x hx).2⟩
  have hf2_holder : Real.IsBetaHolderOn β C_sq 0 1 (fun x ↦ f x ^ 2) :=
    (mem_holderClass_iff.mp (hC_sq f hf.1 hf_abs))
  have hgrid : ∀ i : Fin n, gridPoint n i = lpeGridPoint n i := fun i ↦ by
    rw [gridPoint_apply, lpeGridPoint_apply]
  let M : ℝ := C * (h ^ (2 * β) + max 1 (σ ^ 4) / ((n : ℝ) * h))
  have hpointwise : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal
          ((speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2) ∂speckleSampleMeasure n σ f ≤
        ENNReal.ofReal M := fun x hx ↦ by
    let w : Fin n → ℝ := fun i ↦ equispacedRectWeight k n h x i
    let b : ℝ := ∑ i : Fin n, f (gridPoint n i) ^ 2 * w i - f x ^ 2
    have hrew : ∀ y : Fin n → ℝ, speckleSqLpeEstimator k n h σ y x - f x ^ 2 =
        b + ∑ i : Fin n, w i * (y i ^ 2 - (speckleVariance n σ f i : ℝ)) := fun y ↦ by
      rw [speckleSqLpeEstimator_apply, localPolynomialEstimator_apply]; dsimp only [b, w]
      rw [sub_add_eq_add_sub]; congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coe_speckleVariance]; ring
    have hint_decomp := integral_add_sum_sq_speckleSampleMeasure n σ f w b
    have hint_f : Integrable (fun y : Fin n → ℝ ↦
        (speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2) (speckleSampleMeasure n σ f) :=
      hint_decomp.1.congr (ae_of_all _ fun y ↦ by dsimp only; rw [← hrew y])
    have hbias_abs : |b| ≤ C_bias * h ^ β := by
      have hblpe := abs_localPolynomialEstimator_sub_le_of_isBetaHolderOn hβ hf2_holder
        hn hh0' hh1 hnh hx
      rw [localPolynomialEstimator_apply] at hblpe
      dsimp only [b, w]; simp_rw [hgrid]; exact hblpe
    have hbias_sq : b ^ 2 ≤ C_bias ^ 2 * h ^ (2 * β) := by
      have hrp : (h ^ β) ^ 2 = h ^ (2 * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh0'.le, Nat.cast_ofNat, mul_comm β 2]
      calc b ^ 2 = |b| ^ 2 := (sq_abs b).symm
        _ ≤ (C_bias * h ^ β) ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hbias_abs 2
        _ = C_bias ^ 2 * h ^ (2 * β) := by rw [mul_pow, hrp]
    have hvar_bd : ∑ i : Fin n, w i ^ 2 * (2 * (speckleVariance n σ f i : ℝ) ^ 2) ≤
        8 * lpeWeightBound k ^ 2 * (max 1 (σ ^ 4) / ((n : ℝ) * h)) := by
      have h1 : ∑ i : Fin n, w i ^ 2 * (2 * (speckleVariance n σ f i : ℝ) ^ 2) ≤
          ∑ i : Fin n, w i ^ 2 * (8 * max 1 (σ ^ 4)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (two_mul_speckleVariance_sq_le hn σ hh0 hf i) (sq_nonneg _)
      have h2 : ∑ i : Fin n, w i ^ 2 * (8 * max 1 (σ ^ 4)) =
          (8 * max 1 (σ ^ 4)) * ∑ i : Fin n, w i ^ 2 := by rw [← Finset.sum_mul, mul_comm]
      have h3 := sum_equispacedRectWeight_sq_le hn hh0' hh1 hnh hx
      have hmul : (8 * max 1 (σ ^ 4)) * ∑ i : Fin n, w i ^ 2 ≤
          (8 * max 1 (σ ^ 4)) * (lpeWeightBound k ^ 2 / ((n : ℝ) * h)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      exact (h1.trans_eq h2).trans (hmul.trans_eq (by ring))
    have hint_le : ∫ y : Fin n → ℝ,
        (speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2 ∂speckleSampleMeasure n σ f ≤ M := by
      have heq : ∫ y : Fin n → ℝ,
          (speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2 ∂speckleSampleMeasure n σ f =
          b ^ 2 + ∑ i : Fin n, w i ^ 2 * (2 * (speckleVariance n σ f i : ℝ) ^ 2) := by
        have hcongr : ∫ y : Fin n → ℝ,
            (speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2 ∂speckleSampleMeasure n σ f =
            ∫ y : Fin n → ℝ, (b + ∑ i : Fin n, w i *
              (y i ^ 2 - (speckleVariance n σ f i : ℝ))) ^ 2 ∂speckleSampleMeasure n σ f :=
          integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hrew y])
        exact hcongr.trans hint_decomp.2
      have hC1 : C_bias ^ 2 * h ^ (2 * β) ≤ C * h ^ (2 * β) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh0'.le _)
      have hC2 : 8 * lpeWeightBound k ^ 2 * (max 1 (σ ^ 4) / ((n : ℝ) * h)) ≤
          C * (max 1 (σ ^ 4) / ((n : ℝ) * h)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      calc ∫ y, (speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2 ∂speckleSampleMeasure n σ f
          = b ^ 2 + ∑ i : Fin n, w i ^ 2 * (2 * (speckleVariance n σ f i : ℝ) ^ 2) := heq
        _ ≤ C_bias ^ 2 * h ^ (2 * β) +
              8 * lpeWeightBound k ^ 2 * (max 1 (σ ^ 4) / ((n : ℝ) * h)) :=
            add_le_add hbias_sq hvar_bd
        _ ≤ C * h ^ (2 * β) + C * (max 1 (σ ^ 4) / ((n : ℝ) * h)) := add_le_add hC1 hC2
        _ = M := by dsimp [M]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hint_le
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfa : AEStronglyMeasurable f ν₀ :=
    hf.1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
  let f' : ℝ → ℝ := hfa.mk f; have hf'm : Measurable f' := hfa.measurable_mk
  have hf_ae : f =ᵐ[ν₀] f' := hfa.ae_eq_mk
  have hjoint : Measurable (Function.uncurry fun y x ↦
      ENNReal.ofReal ((speckleSqLpeEstimator k n h σ y x - f' x ^ 2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((measurable_speckleSqLpeEstimator k n h σ).sub
      ((hf'm.pow_const 2).comp measurable_snd)).pow_const 2)
  rw [l2RiskOnUnit_def]
  calc
    ∫⁻ y, (∫⁻ x in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal ((speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2))
        ∂speckleSampleMeasure n σ f
      = ∫⁻ y, (∫⁻ x in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal ((speckleSqLpeEstimator k n h σ y x - f' x ^ 2) ^ 2))
          ∂speckleSampleMeasure n σ f :=
        lintegral_congr fun y ↦ lintegral_congr_ae (hf_ae.mono fun x hx ↦ by dsimp; rw [hx])
    _ = ∫⁻ x in Set.Icc (0 : ℝ) 1, (∫⁻ y, ENNReal.ofReal
          ((speckleSqLpeEstimator k n h σ y x - f' x ^ 2) ^ 2)
          ∂speckleSampleMeasure n σ f) := lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ x in Set.Icc (0 : ℝ) 1, (∫⁻ y, ENNReal.ofReal
          ((speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2)
          ∂speckleSampleMeasure n σ f) :=
        lintegral_congr_ae (hf_ae.mono fun x hx ↦ by dsimp; rw [hx])
    _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal M :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hpointwise x hx)
    _ = ENNReal.ofReal M := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

-- Source correspondence: \label{eq:upper_biasPvar}, \label{passing from square to no square}.
/-- Uniform `L^2([0, 1])` risk bound for the clamped square-root local-polynomial estimator
`speckleLpeEstimator`. -/
theorem exists_l2RiskOnUnit_speckleLpeEstimator_le {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {h σ : ℝ}, 0 < h → h ≤ 1 / 2 →
      lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h →
      ∀ {f : ℝ → ℝ}, f ∈ boundedHolderClass h_low β L →
        l2RiskOnUnit (speckleSampleMeasure n σ f)
            (speckleLpeEstimator (Real.holderOrder β) n h σ) f ≤
          ENNReal.ofReal (C * (h ^ (2 * β) + max 1 (σ ^ 4) / ((n : ℝ) * h))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_l2RiskOnUnit_speckleSqLpeEstimator_sq_le hh0 hβ hL
  set k : ℕ := Real.holderOrder β
  refine ⟨C₀ / h_low ^ 2, div_pos hC₀_pos (sq_pos_of_pos hh0),
    fun {n} hn {h σ} hh0' hh1 hnh {f} hf ↦ ?_⟩
  have hpt : ∀ (y : Fin n → ℝ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ENNReal.ofReal ((speckleLpeEstimator k n h σ y x - f x) ^ 2) ≤
        ENNReal.ofReal (h_low ^ 2)⁻¹ *
          ENNReal.ofReal ((speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2) := fun y x hx ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), speckleLpeEstimator_apply, mul_comm,
      ← div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal
      (sq_sqrt_max_zero_sub_le hh0 (hf.2 x hx).1 (speckleSqLpeEstimator k n h σ y x))
  have hinner : ∀ y : Fin n → ℝ,
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((speckleLpeEstimator k n h σ y x - f x) ^ 2) ≤
        ENNReal.ofReal (h_low ^ 2)⁻¹ * ∫⁻ x in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal ((speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2) := fun y ↦
    (setLIntegral_mono' measurableSet_Icc fun x hx ↦ hpt y x hx).trans_eq
      (lintegral_const_mul' (ENNReal.ofReal (h_low ^ 2)⁻¹) _ ENNReal.ofReal_lt_top.ne)
  calc
    l2RiskOnUnit (speckleSampleMeasure n σ f) (speckleLpeEstimator k n h σ) f
      = ∫⁻ y, (∫⁻ x in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal ((speckleLpeEstimator k n h σ y x - f x) ^ 2))
          ∂speckleSampleMeasure n σ f := l2RiskOnUnit_def _ _ _
    _ ≤ ∫⁻ y, (ENNReal.ofReal (h_low ^ 2)⁻¹ * ∫⁻ x in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal ((speckleSqLpeEstimator k n h σ y x - f x ^ 2) ^ 2))
          ∂speckleSampleMeasure n σ f := lintegral_mono hinner
    _ = ENNReal.ofReal (h_low ^ 2)⁻¹ *
          l2RiskOnUnit (speckleSampleMeasure n σ f) (speckleSqLpeEstimator k n h σ)
            (fun x ↦ f x ^ 2) := by
        rw [lintegral_const_mul' (ENNReal.ofReal (h_low ^ 2)⁻¹) _ ENNReal.ofReal_lt_top.ne,
          l2RiskOnUnit_def]
    _ ≤ ENNReal.ofReal (h_low ^ 2)⁻¹ *
          ENNReal.ofReal (C₀ * (h ^ (2 * β) + max 1 (σ ^ 4) / ((n : ℝ) * h))) :=
        mul_le_mul_of_nonneg_left (hC₀ hn hh0' hh1 hnh hf) zero_le
    _ = ENNReal.ofReal ((C₀ / h_low ^ 2) * (h ^ (2 * β) + max 1 (σ ^ 4) / ((n : ℝ) * h))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end BiasAndVariance

/-! ### 4. Bandwidth Choice and Uniform / Asymptotic `L^2` Minimax Upper Bounds -/

section MinimaxUpper

private lemma mul_speckleDeltaL2_ge_one {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    1 ≤ (n : ℝ) * speckleDeltaL2 n σ β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < speckleDeltaL2 n σ β := speckleDeltaL2_pos hn σ β
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2β : 0 < 2 * β + 1 := by linarith
  have hpow_ge : 1 ≤ ((n : ℝ) * speckleDeltaL2 n σ β) ^ (2 * β + 1) := by
    rw [Real.mul_rpow hn_pos.le hδ_pos.le, speckleDeltaL2_rpow hn hβ σ,
      show (n : ℝ) ^ (2 * β + 1) * (max 1 (σ ^ 4) / (n : ℝ)) =
        (n : ℝ) ^ (2 * β) * max 1 (σ ^ 4) by
          rw [Real.rpow_add_one hn_pos.ne']; field_simp [hn_pos.ne']]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn_ge (by positivity))
      (le_max_left 1 _)
  by_contra hlt; push Not at hlt
  linarith [Real.rpow_lt_one (mul_nonneg hn_pos.le hδ_pos.le) hlt h2β]

private lemma speckleDeltaL2_rpow_two_mul {n : ℕ} (hn : 1 ≤ n) (β σ : ℝ) :
    speckleDeltaL2 n σ β ^ (2 * β) = (max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hratio_nn : 0 ≤ max 1 (σ ^ 4) / (n : ℝ) := by positivity
  rw [speckleDeltaL2_apply, ← Real.rpow_mul hratio_nn, one_div_mul_eq_div]

-- Source correspondence: \label{ssec:upper:lpe}, \label{l_2} (holds for all 0 < h_low).
/-- **Uniform `L^2` speckle minimax upper bound**: for `0 < h_low`, `β > 0`, and `L > 0`, there
exists `C > 0` depending only on `h_low, β, L` such that for all `n ≥ 1` and `σ ≥ 0`,
`speckleMinimaxRiskL2 n σ h_low β L ≤
  ENNReal.ofReal (C * min 1 ((max 1 (σ ^ 4) / n) ^ (2 * β / (2 * β + 1))))`. -/
theorem speckleMinimaxRiskL2_upper_uniform {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      speckleMinimaxRiskL2 n σ h_low β L ≤
        ENNReal.ofReal (C * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) := by
  obtain ⟨C_est, hC_est_pos, hC_est⟩ := exists_l2RiskOnUnit_speckleLpeEstimator_le hh0 hβ hL
  set k : ℕ := Real.holderOrder β; set c_k : ℝ := lpeMinEffectiveSample k
  have hc_k_pos : 0 < c_k := lpeMinEffectiveSample_pos k
  set C_bw : ℝ := C_est * (c_k ^ (2 * β) + c_k⁻¹)
  set C : ℝ := max 1 (max C_bw ((2 * c_k) ^ (2 * β)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn σ _ ↦ ?_⟩
  set R : ℝ := (max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_nn : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have htriv : speckleMinimaxRiskL2 n σ h_low β L ≤ 1 := speckleMinimaxRiskL2_le_one n σ hh0.le
  rcases le_or_gt 1 R with hR1 | hR1
  · rw [min_eq_left hR1]
    exact htriv.trans (ENNReal.one_le_ofReal.mpr (by rw [mul_one]; exact le_max_left 1 _))
  · rw [min_eq_right hR1.le]
    set δ : ℝ := speckleDeltaL2 n σ β; have hδ_pos : 0 < δ := speckleDeltaL2_pos hn σ β
    set h : ℝ := c_k * δ; have hh_pos : 0 < h := mul_pos hc_k_pos hδ_pos
    rcases le_or_gt h (1 / 2) with hh_le | hh_gt
    · have hnh : c_k ≤ (n : ℝ) * h := by
        calc c_k = c_k * 1 := (mul_one c_k).symm
          _ ≤ c_k * ((n : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left (mul_speckleDeltaL2_ge_one hn hβ σ) hc_k_pos.le
          _ = (n : ℝ) * h := by dsimp [h]; ring
      have hrate : h ^ (2 * β) + max 1 (σ ^ 4) / ((n : ℝ) * h) = (c_k ^ (2 * β) + c_k⁻¹) * R := by
        have hh_pow : h ^ (2 * β) = c_k ^ (2 * β) * R := by
          dsimp [h, R]
          rw [Real.mul_rpow hc_k_pos.le hδ_pos.le, speckleDeltaL2_rpow_two_mul hn β σ]
        have hvar_pow : max 1 (σ ^ 4) / ((n : ℝ) * h) = c_k⁻¹ * R := by
          have hδ_split : δ ^ (2 * β + 1) = δ ^ (2 * β) * δ :=
            Real.rpow_add_one hδ_pos.ne' (2 * β)
          have hδ_eq : max 1 (σ ^ 4) / (n : ℝ) = δ ^ (2 * β + 1) :=
            (speckleDeltaL2_rpow hn hβ σ).symm
          calc max 1 (σ ^ 4) / ((n : ℝ) * h) = (max 1 (σ ^ 4) / (n : ℝ)) / (c_k * δ) := by
                dsimp [h]; rw [div_div]
            _ = (δ ^ (2 * β) * δ) / (c_k * δ) := by rw [hδ_eq, hδ_split]
            _ = c_k⁻¹ * δ ^ (2 * β) := by field_simp [hc_k_pos.ne', hδ_pos.ne']
            _ = c_k⁻¹ * R := by dsimp [R]; rw [speckleDeltaL2_rpow_two_mul hn β σ]
        rw [hh_pow, hvar_pow]; ring
      have hrisk : speckleMinimaxRiskL2 n σ h_low β L ≤ ENNReal.ofReal (C_bw * R) := by
        rw [speckleMinimaxRiskL2_def]
        refine iInf₂_le_of_le (speckleLpeEstimator k n h σ)
          (measurable_speckleLpeEstimator k n h σ)
          (iSup₂_le fun f hf ↦ (hC_est hn hh_pos hh_le hnh hf).trans_eq ?_)
        rw [hrate, ← mul_assoc]
      have hC_bw : C_bw ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      exact hrisk.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_bw hR_nn))
    · have hinv_lt : (2 * c_k)⁻¹ < δ := by
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
        change 1 / 2 < c_k * δ at hh_gt; linarith
      have hrpow_lt : ((2 * c_k)⁻¹) ^ (2 * β) < R := by
        dsimp [R]; rw [← speckleDeltaL2_rpow_two_mul hn β σ]
        exact Real.rpow_lt_rpow (by positivity) hinv_lt (by positivity)
      have h1_lt : 1 < (2 * c_k) ^ (2 * β) * R := by
        have hmul := mul_lt_mul_of_pos_left hrpow_lt (Real.rpow_pos_of_pos (by positivity :
          0 < 2 * c_k) (2 * β))
        rwa [Real.inv_rpow (by positivity), mul_inv_cancel₀
          (Real.rpow_pos_of_pos (by positivity : 0 < 2 * c_k) (2 * β)).ne'] at hmul
      have hC_lt : (2 * c_k) ^ (2 * β) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      exact htriv.trans (ENNReal.one_le_ofReal.mpr
        (h1_lt.le.trans (mul_le_mul_of_nonneg_right hC_lt hR_nn)))

/-- Real-valued `.toReal` version of `speckleMinimaxRiskL2_upper_uniform` for all `0 < h_low`,
`0 < β`, and `0 < L`. -/
theorem toReal_speckleMinimaxRiskL2_upper_uniform {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      (speckleMinimaxRiskL2 n σ h_low β L).toReal ≤
        C * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) := by
  obtain ⟨C, hC_pos, hC⟩ := speckleMinimaxRiskL2_upper_uniform hh0 hβ hL
  refine ⟨C, hC_pos, fun n hn σ hσ ↦ ?_⟩
  have hnn : 0 ≤ C * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
    mul_nonneg hC_pos.le (le_min zero_le_one (Real.rpow_nonneg (by positivity) _))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC n hn σ hσ)).trans_eq
    (ENNReal.toReal_ofReal hnn)

-- Source correspondence: \label{l_2}, \label{current bounds} (upper bound).
/-- **Asymptotic `O(...)` formulation of the `L^2` speckle minimax upper bound**: for any
`0 < h_low`, `β > 0`, `L > 0`, and any sequence of noise levels `σ : ℕ → ℝ` with `0 ≤ σ n`,
`(fun n ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =O[atTop]
  (fun n ↦ min 1 ((max 1 (σ n ^ 4) / n) ^ (2 * β / (2 * β + 1))))`. -/
theorem speckleMinimaxRiskL2_upper_isBigO {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hβ : 0 < β) (hL : 0 < L)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) :
    (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =O[Filter.atTop]
      (fun n : ℕ ↦ min (1 : ℝ) ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) := by
  obtain ⟨C, _, hC⟩ := toReal_speckleMinimaxRiskL2_upper_uniform hh0 hβ hL
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hrhs : 0 ≤ min (1 : ℝ) ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
    le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrhs]
  exact hC n hn (σ n) (hσ n)

/-- Joint intended-domain non-vacuity witness (`h_low = 1 / 4`, `β = 3 / 2`, `L = 1`):
`linearHolderWitness` is a genuine non-constant member of `boundedHolderClass (1 / 4) (3 / 2) 1`,
and `speckleMinimaxRiskL2_upper_uniform` / `speckleMinimaxRiskL2_upper_isBigO` hold cleanly on
both this class and the diverging noise schedule `σ n = (n : ℝ) ^ (1 / 8 : ℝ)`. -/
theorem speckleMinimaxRiskL2_upper_nonvacuity_witness :
    (linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
        linearHolderWitness 0 ≠ linearHolderWitness 1) ∧
      (∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
        (speckleMinimaxRiskL2 n σ (1 / 4) (3 / 2) 1).toReal ≤
          C * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^
            (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))) ∧
      ((fun n : ℕ ↦ (speckleMinimaxRiskL2 n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1).toReal)
        =O[Filter.atTop]
        (fun n : ℕ ↦ min (1 : ℝ)
          ((max 1 (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4) / (n : ℝ)) ^
            (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1))))) :=
  ⟨linearHolderWitness_mem_boundedHolderClass,
    toReal_speckleMinimaxRiskL2_upper_uniform (by norm_num) (by norm_num) (by norm_num),
    speckleMinimaxRiskL2_upper_isBigO (by norm_num) (by norm_num) (by norm_num)
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ)) fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _⟩

end MinimaxUpper

/-! ### 5. Sign Invariance, Scaling Equivalence, and Two-Sided `L^2` Minimax Risk -/
section ScalingAndMinimaxTheta

/-- Sign invariance of `speckleSampleMeasure` in the additive noise parameter `σ`. -/
theorem speckleSampleMeasure_eq_abs (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    speckleSampleMeasure n σ f = speckleSampleMeasure n |σ| f := by
  simp only [speckleSampleMeasure_def, speckleVariance_def, sq_abs]
/-- Sign invariance of `speckleMinimaxRiskL2` in the additive noise parameter `σ`. -/
theorem speckleMinimaxRiskL2_eq_abs (n : ℕ) (σ h_low β L : ℝ) :
    speckleMinimaxRiskL2 n σ h_low β L = speckleMinimaxRiskL2 n |σ| h_low β L := by
  rw [speckleMinimaxRiskL2_def, speckleMinimaxRiskL2_def]
  refine iInf_congr fun νHat ↦ iInf_congr fun _ ↦ iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
  rw [speckleSampleMeasure_eq_abs]
/-- Sign invariance of `speckleMinimaxRiskLInf` in the additive noise parameter `σ`. -/
theorem speckleMinimaxRiskLInf_eq_abs (n : ℕ) (σ h_low β L : ℝ) :
    speckleMinimaxRiskLInf n σ h_low β L = speckleMinimaxRiskLInf n |σ| h_low β L := by
  rw [speckleMinimaxRiskLInf_def, speckleMinimaxRiskLInf_def]
  refine iInf_congr fun νHat ↦ iInf_congr fun _ ↦ iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
  rw [speckleSampleMeasure_eq_abs]

-- Source correspondence: \label{remark: scaling} (L130–137).
/-- Rescaling general speckle observations `y_i = f(gridPoint n i) * ξ_i + τ_i` with
`ξ_i ~ N(0, σ_ξ^2)` and `τ_i ~ N(0, σ_n^2)` (`0 < σ_ξ`) by `σ_ξ⁻¹` yields the normalized
speckle law `speckleSampleMeasure n (σ_n / σ_ξ) f`. -/
theorem map_div_generalSpeckleGenerator_eq_speckleSampleMeasure (n : ℕ) {σ_ξ : ℝ}
    (hσ_ξ : 0 < σ_ξ) (σ_n : ℝ) (f : ℝ → ℝ) :
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ_ξ ^ 2) (sq_nonneg σ_ξ))).prod
        (Measure.pi fun _ : Fin n ↦
          gaussianReal 0 (NNReal.mk (σ_n ^ 2) (sq_nonneg σ_n)))).map
      (fun p i ↦ (f (gridPoint n i) * p.1 i + p.2 i) / σ_ξ) =
      speckleSampleMeasure n (σ_n / σ_ξ) f := by
  let v_ξ := NNReal.mk (σ_ξ ^ 2) (sq_nonneg σ_ξ); let v_n := NNReal.mk (σ_n ^ 2) (sq_nonneg σ_n)
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦ σ_ξ⁻¹ * u i
  have hS : Measurable S :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hgen : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      fun i ↦ f (gridPoint n i) * p.1 i + p.2 i) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)
  have hcomp : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      fun i ↦ (f (gridPoint n i) * p.1 i + p.2 i) / σ_ξ) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ f (gridPoint n i) * p.1 i + p.2 i) ∘
        Prod.map S S := by ext p i; dsimp [S]; field_simp [hσ_ξ.ne']
  have hmap_ξ : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v_ξ).map S =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    rw [Measure.pi_map_pi (f := fun _ x ↦ σ_ξ⁻¹ * x) (fun _ ↦ by fun_prop)]
    refine congrArg Measure.pi (funext fun _ ↦ ?_); rw [gaussianReal_map_const_mul, mul_zero]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective
      (by simp [v_ξ, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_ξ.ne')]))
  have hmap_n : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v_n).map S =
      Measure.pi fun _ : Fin n ↦
        gaussianReal 0 (NNReal.mk ((σ_n / σ_ξ) ^ 2) (sq_nonneg (σ_n / σ_ξ))) := by
    rw [Measure.pi_map_pi (f := fun _ x ↦ σ_ξ⁻¹ * x) (fun _ ↦ by fun_prop)]
    refine congrArg Measure.pi (funext fun _ ↦ ?_); rw [gaussianReal_map_const_mul, mul_zero]
    exact congrArg (gaussianReal 0) (NNReal.coe_injective
      (by simp [v_n, div_eq_inv_mul, mul_pow]))
  rw [hcomp, ← Measure.map_map hgen (hS.prodMap hS), ← Measure.map_prod_map _ _ hS hS,
    hmap_ξ, hmap_n, map_speckleGenerator_pi_gaussianReal]

-- Source correspondence: \label{l_2}, \label{current bounds} (L249–254).
/-- **Uniform two-sided `L^2` speckle minimax risk bounds**: for `0 < h_low < 1`, `0 < β`, and
`0 < L`, there exist constants `c, C > 0` depending only on `h_low, β, L` such that for all
`n ≥ 1` and all `σ : ℝ`, `speckleMinimaxRiskL2 n σ h_low β L` is sandwiched between `c` and `C`
times `min 1 ((max 1 (σ ^ 4) / n) ^ (2 * β / (2 * β + 1)))`. -/
theorem speckleMinimaxRiskL2_uniform_bounds {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ,
      ENNReal.ofReal (c * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) ≤
        speckleMinimaxRiskL2 n σ h_low β L ∧
      speckleMinimaxRiskL2 n σ h_low β L ≤
        ENNReal.ofReal (C * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) := by
  obtain ⟨c, hc, hlb⟩ := speckleMinimaxRiskL2_lower_uniform hh0 hh1 hβ hL
  obtain ⟨C, hC, hub⟩ := speckleMinimaxRiskL2_upper_uniform hh0 hβ hL
  refine ⟨c, hc, C, hC, fun n hn σ ↦ ?_⟩
  have habs4 : |σ| ^ 4 = σ ^ 4 := by rw [show |σ| ^ 4 = (|σ| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [speckleMinimaxRiskL2_eq_abs n σ h_low β L, ← habs4]
  exact ⟨hlb n hn |σ| (abs_nonneg σ), hub n hn |σ| (abs_nonneg σ)⟩
/-- **Sequence-form real bounds for `L^2` speckle minimax risk**: for `0 < h_low < 1`, `0 < β`,
and `0 < L`, there exist `c, C > 0` depending only on `h_low, β, L` such that for every noise
sequence `σ : ℕ → ℝ` and every `n ≥ 1`, `(speckleMinimaxRiskL2 n (σ n) h_low β L).toReal` lies
between `c` and `C` times `min 1 ((max 1 (σ n ^ 4) / n) ^ (2 * β / (2 * β + 1)))`. -/
theorem speckleMinimaxRiskL2_bounds {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∃ C > 0, ∀ (σ : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      c * min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) ≤
        (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal ∧
      (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal ≤
        C * min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) := by
  obtain ⟨c, hc, C, hC, hunif⟩ := speckleMinimaxRiskL2_uniform_bounds hh0 hh1 hβ hL
  refine ⟨c, hc, C, hC, fun σ n hn ↦ ?_⟩; obtain ⟨hlb, hub⟩ := hunif n hn (σ n)
  have hne_top : speckleMinimaxRiskL2 n (σ n) h_low β L ≠ ⊤ :=
    ((speckleMinimaxRiskL2_le_one n (σ n) hh0.le).trans_lt ENNReal.one_lt_top).ne
  have hrate_nn : 0 ≤ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
    le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
  exact ⟨(ENNReal.toReal_ofReal (mul_nonneg hc.le hrate_nn)).symm.trans_le
      (ENNReal.toReal_mono hne_top hlb),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hub).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hrate_nn))⟩
-- Source correspondence: \label{l_2}, \label{current bounds} (L249–254).
/-- **Exact asymptotic `Θ` rate for `L^2` speckle minimax risk**: for `0 < h_low < 1`, `0 < β`,
`0 < L`, and any noise sequence `σ : ℕ → ℝ`, `(speckleMinimaxRiskL2 n (σ n) h_low β L).toReal`
is `Θ(min 1 ((max 1 (σ n ^ 4) / n) ^ (2 * β / (2 * β + 1))))` along `Filter.atTop`. -/
theorem speckleMinimaxRiskL2_isTheta {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (σ : ℕ → ℝ) :
    (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) := by
  obtain ⟨c, hc, C, _, hbd⟩ := speckleMinimaxRiskL2_bounds hh0 hh1 hβ hL
  refine ⟨Asymptotics.IsBigO.of_bound C ?_, Asymptotics.IsBigO.of_bound c⁻¹ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hrate_nn : 0 ≤ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
      le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrate_nn]
    exact (hbd σ n hn).2
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hrate_nn : 0 ≤ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
      le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg hrate_nn, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (le_inv_mul_iff₀ hc).mpr (hbd σ n hn).1

/-- Intended-domain two-sided non-vacuity witness at `h_low = 1 / 4`, `β = 3 / 2`, `L = 1`, and
`σ n = (n : ℝ) ^ (1 / 8 : ℝ)`: `linearHolderWitness` is a non-constant member of
`boundedHolderClass (1 / 4) (3 / 2) 1`, `speckleMinimaxRiskL2_uniform_bounds` holds with strictly
positive rates for all `n ≥ 1`, and `speckleMinimaxRiskL2_isTheta` establishes the exact `Θ`
asymptotic rate. -/
theorem speckleMinimaxRiskL2_nonvacuity_witness :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 1 ∧
      (linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
        linearHolderWitness 0 ≠ linearHolderWitness 1) ∧
      (∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        0 < min 1 ((max 1 (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4) / (n : ℝ)) ^
            (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1))) ∧
          ENNReal.ofReal (c * min 1 ((max 1 (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4) / (n : ℝ)) ^
              (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))) ≤
            speckleMinimaxRiskL2 n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1 ∧
          speckleMinimaxRiskL2 n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1 ≤
            ENNReal.ofReal (C * min 1 ((max 1 (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4) / (n : ℝ)) ^
              (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1))))) ∧
      ((fun n : ℕ ↦ (speckleMinimaxRiskL2 n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1).toReal)
        =Θ[Filter.atTop]
        (fun n : ℕ ↦ min 1 ((max 1 (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4) / (n : ℝ)) ^
          (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1))))) := by
  have hh0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hh1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hβ : (0 : ℝ) < 3 / 2 := by norm_num
  have hL : (0 : ℝ) < 1 := by norm_num
  obtain ⟨c, hc, C, hC, hunif⟩ := speckleMinimaxRiskL2_uniform_bounds hh0 hh1 hβ hL
  refine ⟨hh0, hh1, hβ, hL, linearHolderWitness_mem_boundedHolderClass,
    ⟨c, hc, C, hC, fun n hn ↦ ?_⟩,
    speckleMinimaxRiskL2_isTheta hh0 hh1 hβ hL (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ))⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmax_pos : 0 < max (1 : ℝ) (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hmax_pos hn_pos) _), hunif n hn _⟩
end ScalingAndMinimaxTheta

/-! ### 6. `[0, 1]` Hölder Specializations, Supremum Berry–Esseen, and Heterogeneous Bernstein -/
section HolderAndConcentration

-- Source correspondence: \label{lem: all derivatives} (L447–449).
/-- Uniform bound on intermediate derivatives `iteratedDerivWithin r f (Icc 0 1)` (`1 ≤ r ≤ k`)
for `1`-bounded functions `f ∈ holderClass β L` on `[0, 1]`. -/
theorem exists_holderClass_iteratedDerivWithin_bound {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ f ∈ holderClass β L, (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ 1) →
      ∀ r : ℕ, 1 ≤ r → r ≤ Real.holderOrder β → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin r f (Set.Icc (0 : ℝ) 1) x| ≤ c := by
  obtain ⟨c, hc, hbd⟩ := Real.exists_uniform_bound_iteratedDerivWithin_of_isBetaHolderOn
    (a := 0) (b := 1) (M := 1) hβ hL zero_lt_one zero_le_one
  exact ⟨c, hc, fun f hf hf1 ↦ hbd f hf1 (mem_holderClass_iff.mp hf)⟩
-- Source correspondence: \label{lem: product is holder} (L518–520).
/-- Uniform `holderClass` closure under pointwise multiplication for `1`-bounded functions
`f, g ∈ holderClass β L` on `[0, 1]`. -/
theorem exists_holderClass_mul {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ f ∈ holderClass β L, ∀ g ∈ holderClass β L,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 1) →
        (fun x ↦ f x * g x) ∈ holderClass β C := by
  obtain ⟨C, hC, hmul⟩ := Real.exists_isBetaHolderOn_mul (a := 0) (b := 1) hβ hL zero_lt_one
  exact ⟨C, hC, fun f hf g hg hf1 hg1 ↦
    mem_holderClass_iff.mpr (hmul f g hf1 hg1 (mem_holderClass_iff.mp hf)
      (mem_holderClass_iff.mp hg))⟩
-- Source correspondence: \label{BE} (L412–417).
/-- Kolmogorov-supremum formulation of the non-i.i.d. Berry–Esseen bound over `Fin n` with
explicit constant `27`. -/
theorem sSup_berryEsseen_non_iid_kappa_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ j : Fin n, AEMeasurable (X j) P) (hind : iIndepFun X P)
    (hint3 : ∀ j : Fin n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j : Fin n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j : Fin n, ∫ ω, X j ω ^ 2 ∂P)
    {κ : ℝ} (hκ : ∀ j : Fin n, ∫ ω, |X j ω| ^ 3 ∂P ≤ κ * ∫ ω, X j ω ^ 2 ∂P) :
    (⨆ x : ℝ,
        |P.real {ω | (∑ j : Fin n, X j ω) / Real.sqrt (∑ j : Fin n, ∫ ω', X j ω' ^ 2 ∂P) ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤
      27 * κ / Real.sqrt (∑ j : Fin n, ∫ ω, X j ω ^ 2 ∂P) :=
  ciSup_le fun x ↦ berryEsseen_non_iid_kappa_fin hX hind hint3 hmean hB hκ x

-- Source correspondence: \label{berstein's inequality for sub-exponential distribution}
-- (L401–408).
/-- **Heterogeneous sub-exponential Bernstein inequality**: for independent centered random
variables `Z_1, ..., Z_n` with finite `ψ_1`-Orlicz norms `K_j = orliczPsiNorm 1 (Z j) P` and all
`t ≥ 0`,
`P(|∑ j, Z j| ≥ t) ≤ 2 * exp (-(1 / 36) * min (t^2 / ∑ j, K_j^2) (t / max_j K_j))`. -/
theorem bernstein_orliczPsi1_heterogeneous_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ}
    (h_indep : iIndepFun Z P) (hZ : ∀ j, AEStronglyMeasurable (Z j) P)
    (hfin : ∀ j, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Z j) P ≠ ⊤)
    (hmean : ∀ j, ∫ ω, Z j ω ∂P = 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ j : Fin n, Z j ω|} ≤
      2 * Real.exp (-(1 / 36 : ℝ) * min
        (t ^ 2 / ∑ j : Fin n, orliczPsiNorm 1 (Z j) P ^ 2)
        (t / Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          fun j ↦ orliczPsiNorm 1 (Z j) P)) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let K : Fin n → ℝ := fun j ↦ orliczPsiNorm 1 (Z j) P
  let V : ℝ := ∑ j : Fin n, K j ^ 2; let M : ℝ := Finset.univ.sup' hne K
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, min_self,
      mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  rcases eq_or_lt_of_le (show 0 ≤ V from Finset.sum_nonneg fun j _ ↦ sq_nonneg (K j)) with
      hV0 | hpos
  · have hV_eq : ∑ i : Fin n, K i ^ 2 = 0 := hV0.symm
    have hK0 : ∀ j : Fin n, K j = 0 := fun j ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (K i)).mp hV_eq j
        (Finset.mem_univ j))
    have hM0 : M = 0 := le_antisymm (Finset.sup'_le hne K fun j _ ↦ (hK0 j).le)
      ((hK0 ⟨0, hn⟩).symm.trans_le (Finset.le_sup' K (Finset.mem_univ ⟨0, hn⟩)))
    change P.real {ω | t ≤ |∑ j : Fin n, Z j ω|} ≤
      2 * Real.exp (-(1 / 36 : ℝ) * min (t ^ 2 / V) (t / M))
    rw [← hV0, hM0, div_zero, div_zero, min_self, mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  have hM_pos : 0 < M := by
    by_contra! hM_le
    have hK0 : ∀ j : Fin n, K j = 0 := fun j ↦
      le_antisymm ((Finset.le_sup' K (Finset.mem_univ j)).trans hM_le)
        (orliczPsiNorm_nonneg 1 (Z j) P)
    have hV0 : V = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hK0 j, zero_pow two_ne_zero]
    linarith [hpos]
  have h_coord : ∀ (j : Fin n) (u : ℝ), |u| ≤ (3 * M)⁻¹ →
      Integrable (fun ω ↦ Real.exp (u * Z j ω)) P ∧
        mgf (Z j) P u ≤ Real.exp (9 * K j ^ 2 * u ^ 2) := fun j u hu ↦ by
    rcases eq_or_ne (K j) 0 with hKj0 | hKj_ne
    · have he0 : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Z j) P = 0 := by
        have hto : (MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Z j) P).toReal = 0 := by
          simpa only [K, orliczPsiNorm_def] using hKj0
        exact ((ENNReal.toReal_eq_zero_iff _).mp hto).resolve_right (hfin j)
      have hZ0 : Z j =ᵐ[P] 0 := (MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero
        (isYoungFunction_expPowerYoung le_rfl) (hZ j)).mp he0
      have hexp0 : (fun ω ↦ Real.exp (u * Z j ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
        hZ0.mono fun ω hω ↦ by dsimp at hω ⊢; rw [hω, mul_zero, Real.exp_zero]
      refine ⟨(integrable_const (1 : ℝ)).congr hexp0.symm, ?_⟩
      rw [mgf, integral_congr_ae hexp0, integral_const, probReal_univ, one_smul, hKj0]; simp
    · have hKj_pos : 0 < K j := lt_of_le_of_ne (orliczPsiNorm_nonneg 1 (Z j) P) hKj_ne.symm
      have hnorm_j :
          MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Z j) P ≤ ENNReal.ofReal (K j) :=
        (eLuxemburgNorm_expPowerYoung_le_ofReal_iff hKj_pos.le).mpr ⟨hfin j, le_rfl⟩
      have hsub := hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one hKj_pos (hZ j)
        (hmean j) hnorm_j
      have hu_j : |u| ≤ (3 * K j)⁻¹ :=
        hu.trans (inv_anti₀ (by positivity) (by linarith [Finset.le_sup' K (Finset.mem_univ j)]))
      refine ⟨by simpa [hmean j] using hsub.integrable_exp_mul_centered u hu_j, ?_⟩
      simpa [hmean j, show (3 * K j) ^ 2 * u ^ 2 = 9 * K j ^ 2 * u ^ 2 by ring] using
        hsub.centered_mgf_le u hu_j
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, Z j ω
  have hS_mgf : ∀ u : ℝ, |u| ≤ (3 * M)⁻¹ →
      Integrable (fun ω ↦ Real.exp (u * S ω)) P ∧
        mgf S P u ≤ Real.exp (9 * V * u ^ 2) := fun u hu ↦ by
    refine ⟨h_indep.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ)
      (fun j _ ↦ (hZ j).aemeasurable) (fun j _ ↦ (h_coord j u hu).1), ?_⟩
    rw [h_indep.mgf_sum_of_aemeasurable (s := Finset.univ) fun j _ ↦ (hZ j).aemeasurable]
    calc ∏ j : Fin n, mgf (Z j) P u ≤ ∏ j : Fin n, Real.exp (9 * K j ^ 2 * u ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun j _ ↦ (h_coord j u hu).2
      _ = Real.exp (∑ j : Fin n, 9 * K j ^ 2 * u ^ 2) := (Real.exp_sum Finset.univ _).symm
      _ = Real.exp (9 * V * u ^ 2) := by
          congr 1; dsimp [V]
          simp_rw [show ∀ j : Fin n, 9 * K j ^ 2 * u ^ 2 = (9 * u ^ 2) * K j ^ 2
            from fun _ ↦ by ring]
          rw [← Finset.mul_sum]; ring
  set u : ℝ := min (t / (18 * V)) (3 * M)⁻¹
  have hu_pos : 0 < u := lt_min (div_pos ht (by positivity)) (by positivity)
  have hu_abs : |u| ≤ (3 * M)⁻¹ := by rw [abs_of_pos hu_pos]; exact min_le_right _ _
  set E : ℝ := -(1 / 36 : ℝ) * min (t ^ 2 / V) (t / M)
  have hexp_bd : -u * t + 9 * V * u ^ 2 ≤ E := by
    rcases le_total (t / (18 * V)) (3 * M)⁻¹ with h1 | h2
    · have hu_eq : u = t / (18 * V) := min_eq_left h1
      rw [show -u * t + 9 * V * u ^ 2 = -(1 / 36 : ℝ) * (t ^ 2 / V) by
        rw [hu_eq]; field_simp [hpos.ne']; ring]
      exact mul_le_mul_of_nonpos_left (min_le_left _ _) (by norm_num)
    · have hu_eq : u = (3 * M)⁻¹ := min_eq_right h2
      have h9Vu : 9 * V * u ≤ t / 2 := by
        linarith [(le_div_iff₀ (by positivity : 0 < 18 * V)).mp (hu_eq ▸ h2)]
      have hquad : 9 * V * u ^ 2 ≤ (t / 2) * u := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h9Vu hu_pos.le
      have htm_nn : 0 ≤ t / M := div_nonneg ht.le hM_pos.le
      calc -u * t + 9 * V * u ^ 2 ≤ -u * t + (t / 2) * u := by linarith
        _ = -(1 / 6 : ℝ) * (t / M) := by rw [hu_eq]; field_simp [hM_pos.ne']; ring
        _ ≤ -(1 / 36 : ℝ) * (t / M) := by linarith
        _ ≤ E := mul_le_mul_of_nonpos_left (min_le_right _ _) (by norm_num)
  have hupper : P.real {ω | t ≤ S ω} ≤ Real.exp E :=
    (measure_ge_le_exp_mul_mgf t hu_pos.le (hS_mgf u hu_abs).1).trans
      ((mul_le_mul_of_nonneg_left (hS_mgf u hu_abs).2 (Real.exp_nonneg _)).trans
        ((Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr hexp_bd))
  have hlower : P.real {ω | t ≤ -S ω} ≤ Real.exp E := by
    have hu_neg : |-u| ≤ (3 * M)⁻¹ := by rwa [abs_neg]
    have hint_neg : Integrable (fun ω ↦ Real.exp (u * (-S ω))) P :=
      (hS_mgf (-u) hu_neg).1.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp; ring_nf)
    have hmgf_neg : mgf (fun ω ↦ -S ω) P u = mgf S P (-u) := mgf_neg
    exact (measure_ge_le_exp_mul_mgf t hu_pos.le hint_neg).trans
      ((hmgf_neg ▸ mul_le_mul_of_nonneg_left (hS_mgf (-u) hu_neg).2 (Real.exp_nonneg _)).trans
        (by rw [neg_sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_bd))
  have hsubset : {ω | t ≤ |S ω|} ⊆ {ω | t ≤ S ω} ∪ {ω | t ≤ -S ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (S ω) with hs | hs
    · exact Or.inl (by rwa [abs_of_nonneg hs] at hω)
    · exact Or.inr (by rwa [abs_of_neg hs] at hω)
  calc P.real {ω | t ≤ |S ω|}
      ≤ P.real ({ω | t ≤ S ω} ∪ {ω | t ≤ -S ω}) := measureReal_mono hsubset
    _ ≤ P.real {ω | t ≤ S ω} + P.real {ω | t ≤ -S ω} := measureReal_union_le _ _
    _ ≤ Real.exp E + Real.exp E := add_le_add hupper hlower
    _ = 2 * Real.exp E := (two_mul _).symm

end HolderAndConcentration

end Papers.arxiv_2409_16585

end
