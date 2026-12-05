module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.ProbabilityFlowInvariance
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.ScoreFlowExpr
public import Papers.arxiv_2410_23285.PosteriorComparison

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum
import Papers.arxiv_2410_23285.CondDensityBounds
import Papers.arxiv_2410_23285.ScoreFlowCalc
import Papers.arxiv_2410_23285.ScoreFlowU1Bounds

/-!
# Discretization Map, Marginal Law Equivalence, and Outlier Bounds

Formalizes the exact probability-flow discretization maps `varphiStar`, `discretizationMap`
(`\Phi_t`), `psiMap` (`\Psi_t`), `yStar` (`Y_{t-1}^\star`), and `varphiAcc`
(`\varphi_t^{\mathrm{acc}}`), Lemma `lem:discretization` (`eq:phi=d=X-t-1`), the double-integral
representation `eq:Psi-expression-integral`, and the typical-set and outlier bounds
`eq:E-subset-Psi` and `eq:psi-E-c-ub` of Lemma `lem:outlier` in `arXiv:2410.23285v3` under
standard Lean axioms.

## Main declarations

* `varphiStar`, `varphiStar_def`, `continuous_varphiStar`, `varphiStar_div_sqrt_eq`
* `discretizationMap`, `discretizationMap_def`, `continuous_discretizationMap`,
  `discretizationMap_eq_sub_integral`
* `psiMap`, `psiMap_def`, `continuous_psiMap`
* `yStar`, `yStar_def`, `yStar_of_mem_typicalSet`
* `varphiAcc`, `varphiAcc_def`, `yStarMid_div_sqrt_eq`, `varphiAcc_div_sqrt_eq_integral`,
  `yStar_sub_rescaled_varphiAcc`
* `lemma_discretization_conv`, `lemma_discretization`
* `psiMap_eq_double_integral`
* `norm_psiMap_le_of_mem_typicalSet`
* `integral_psiMap_pow_four_le`, `integral_psiMap_compl_typicalSet_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal Topology Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Discretization maps and algebraic identities -/

section DiscretizationDefs

/-- Probability flow map `\varphi_t^\star(x) = x_{\tau_{t-1}}^\star` starting from `(τ_t, x)`. -/
def varphiStar {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  probFlow P₀ (tau T C₀ C₁ t) (tauPrev T C₀ C₁ t) x

/-- Unfolding formula for `varphiStar`. -/
theorem varphiStar_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    varphiStar P₀ T C₀ C₁ t x = probFlow P₀ (tau T C₀ C₁ t) (tauPrev T C₀ C₁ t) x := by
  rw [varphiStar]

/-- Continuity of `varphiStar P₀ T C₀ C₁ t` when `tau t, tauPrev t ∈ (0, 1)`. -/
theorem continuous_varphiStar {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hτPrev : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1) :
    Continuous (varphiStar P₀ T C₀ C₁ t) := by
  rw [show varphiStar P₀ T C₀ C₁ t = probFlow P₀ (tau T C₀ C₁ t) (tauPrev T C₀ C₁ t) from
    funext (varphiStar_def P₀ T C₀ C₁ t)]
  exact (contDiff_probFlow P₀ hτ hτPrev).continuous

/-- Integral identity for `\varphi_t^\star(x) / \sqrt{1 - \tau_{t-1}}`
(`eq:x-star-tau-integral`). -/
theorem varphiStar_div_sqrt_eq {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    (√(1 - tauPrev T C₀ C₁ t))⁻¹ • varphiStar P₀ T C₀ C₁ t x =
      (√(1 - tau T C₀ C₁ t))⁻¹ • x -
        (1 / 2 : ℝ) • ∫ r in tau T C₀ C₁ t..tauPrev T C₀ C₁ t,
          u0Expr P₀ r (probFlow P₀ (tau T C₀ C₁ t) r x) := by
  set τ₀ := tau T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  have hτ₀ : τ₀ ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτ₁_pos : 0 < τ₁ := tauPrev_pos hT hC₀ hC₁ hStep ht₁
  have hτ₁_lt : τ₁ < τ₀ :=
    (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)
  have hsub : Set.uIcc τ₀ τ₁ ⊆ Set.Ioo 0 1 := by
    rw [Set.uIcc_of_ge hτ₁_lt.le]
    exact fun r hr ↦ ⟨lt_of_lt_of_le hτ₁_pos hr.1, lt_of_le_of_lt hr.2 hτ₀.2⟩
  have hint : IntervalIntegrable
      (fun r ↦ -(1 / 2 : ℝ) • u0Expr P₀ r (probFlow P₀ τ₀ r x)) volume τ₀ τ₁ :=
    (((continuousOn_u0Flow P₀ hτ₀ x).mono hsub).const_smul (-(1 / 2 : ℝ))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ (√(1 - r))⁻¹ • probFlow P₀ τ₀ r x)
    (f' := fun r ↦ -(1 / 2 : ℝ) • u0Expr P₀ r (probFlow P₀ τ₀ r x))
    (fun r hr ↦ hasDerivAt_probFlow_div_sqrt_u0 P₀ hτ₀ (hsub hr) x) hint
  simp_rw [neg_smul] at hftc
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul,
    probFlow_init P₀ hτ₀.2 x] at hftc
  rw [varphiStar_def]
  exact eq_sub_of_add_eq (by
    have h := congrArg (fun v ↦ v + (√(1 - τ₀))⁻¹ • x) hftc
    rw [sub_add_cancel] at h
    rw [← h]; abel)

/-- Exact discretization map `\Phi_t(x) = \sqrt{(1 - \tau_t) / (1 - \tau_{t-1})} \varphi_t^\star(x)`
(`eq:phi-construction`). -/
def discretizationMap {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) • varphiStar P₀ T C₀ C₁ t x

/-- Unfolding formula for `discretizationMap`. -/
theorem discretizationMap_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    discretizationMap P₀ T C₀ C₁ t x =
      √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) • varphiStar P₀ T C₀ C₁ t x := by
  rw [discretizationMap]

/-- Continuity of `discretizationMap P₀ T C₀ C₁ t` when `tau t, tauPrev t ∈ (0, 1)`. -/
theorem continuous_discretizationMap {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hτPrev : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1) :
    Continuous (discretizationMap P₀ T C₀ C₁ t) := by
  rw [show discretizationMap P₀ T C₀ C₁ t =
      fun x ↦ √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) • varphiStar P₀ T C₀ C₁ t x from
    funext (discretizationMap_def P₀ T C₀ C₁ t)]
  exact (continuous_varphiStar P₀ hτ hτPrev).const_smul
    √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t))

/-- Integral representation of `\Phi_t` (`eq:phi-construction`). -/
theorem discretizationMap_eq_sub_integral {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    discretizationMap P₀ T C₀ C₁ t x =
      x - ((1 / 2 : ℝ) * √(1 - tau T C₀ C₁ t)) •
        ∫ r in tau T C₀ C₁ t..tauPrev T C₀ C₁ t,
          u0Expr P₀ r (probFlow P₀ (tau T C₀ C₁ t) r x) := by
  have h1τ : 0 < 1 - tau T C₀ C₁ t := sub_pos.mpr (tau_lt_one hT hC₀ hC₁ hStep t)
  have hsτ : 0 < √(1 - tau T C₀ C₁ t) := Real.sqrt_pos.mpr h1τ
  rw [discretizationMap_def, Real.sqrt_div h1τ.le, div_eq_mul_inv, mul_smul,
    varphiStar_div_sqrt_eq P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x, smul_sub, smul_smul,
    mul_inv_cancel₀ hsτ.ne', one_smul, smul_smul, mul_comm]

/-- Discretization residual map `\Psi_t` (`eq:psi-defn`). -/
def psiMap {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - alpha T C₀ C₁ t)⁻¹ •
    (discretizationMap P₀ T C₀ C₁ t x - x -
      (1 - alpha T C₀ C₁ t) • tildeScore P₀ (tau T C₀ C₁ t) x)

/-- Unfolding formula for `psiMap`. -/
theorem psiMap_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    psiMap P₀ T C₀ C₁ t x =
      (1 - alpha T C₀ C₁ t)⁻¹ •
        (discretizationMap P₀ T C₀ C₁ t x - x -
          (1 - alpha T C₀ C₁ t) • tildeScore P₀ (tau T C₀ C₁ t) x) := by
  rw [psiMap]

/-- Continuity of `psiMap P₀ T C₀ C₁ t` when `tau t, tauPrev t ∈ (0, 1)`. -/
theorem continuous_psiMap {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hτPrev : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1) :
    Continuous (psiMap P₀ T C₀ C₁ t) := by
  rw [show psiMap P₀ T C₀ C₁ t = fun x ↦ (1 - alpha T C₀ C₁ t)⁻¹ •
      (discretizationMap P₀ T C₀ C₁ t x - x -
        (1 - alpha T C₀ C₁ t) • tildeScore P₀ (tau T C₀ C₁ t) x) from
    funext (psiMap_def P₀ T C₀ C₁ t)]
  exact (((continuous_discretizationMap P₀ hτ hτPrev).sub continuous_id).sub
    ((contDiff_tildeScore P₀ hτ).continuous.const_smul (1 - alpha T C₀ C₁ t))).const_smul
    ((1 - alpha T C₀ C₁ t)⁻¹)

/-- Auxiliary noiseless accelerated step `Y_{t-1}^\star` (`eq:Y-star-defn-1`). -/
def yStar {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ C₂ C₃ c_R : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + (1 - alpha T C₀ C₁ t) •
    (tildeScore P₀ (tau T C₀ C₁ t) x +
      (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun _ ↦
        (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
          tildeScore P₀ (tau T C₀ C₁ t) x) x)

/-- Unfolding formula for `yStar`. -/
theorem yStar_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ C₂ C₃ c_R : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    yStar P₀ T C₀ C₁ C₂ C₃ c_R t x =
      x + (1 - alpha T C₀ C₁ t) •
        (tildeScore P₀ (tau T C₀ C₁ t) x +
          (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun _ ↦
            (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
                tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
              tildeScore P₀ (tau T C₀ C₁ t) x) x) := by
  rw [yStar]

/-- Simplification of `yStar` on the typical set `E_t`. -/
theorem yStar_of_mem_typicalSet {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ C₂ C₃ c_R : ℝ) (t : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t) :
    yStar P₀ T C₀ C₁ C₂ C₃ c_R t x =
      x + (1 - alpha T C₀ C₁ t) •
        (tildeScore P₀ (tau T C₀ C₁ t) x +
          ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
              tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ (tau T C₀ C₁ t) x)) := by
  rw [yStar_def, Set.indicator_of_mem hx]

/-- Accelerated midpoint discretization map `\varphi_t^{\mathrm{acc}}`
(`eq:x-tau-t-1-expression`). -/
def varphiAcc {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  √(1 - tauPrev T C₀ C₁ t) •
    ((√(1 - tau T C₀ C₁ t))⁻¹ • x -
      ((1 / 2 : ℝ) * (tauPrev T C₀ C₁ t - tau T C₀ C₁ t)) •
        (u0Expr P₀ (tau T C₀ C₁ t) x +
          ((1 / 2 : ℝ) * ((tauPrev T C₀ C₁ t - tau T C₀ C₁ t) /
            (tauMid T C₀ C₁ t - tau T C₀ C₁ t))) •
            (u0Expr P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
              u0Expr P₀ (tau T C₀ C₁ t) x)))

/-- Unfolding formula for `varphiAcc`. -/
theorem varphiAcc_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    varphiAcc P₀ T C₀ C₁ t x =
      √(1 - tauPrev T C₀ C₁ t) •
        ((√(1 - tau T C₀ C₁ t))⁻¹ • x -
          ((1 / 2 : ℝ) * (tauPrev T C₀ C₁ t - tau T C₀ C₁ t)) •
            (u0Expr P₀ (tau T C₀ C₁ t) x +
              ((1 / 2 : ℝ) * ((tauPrev T C₀ C₁ t - tau T C₀ C₁ t) /
                (tauMid T C₀ C₁ t - tau T C₀ C₁ t))) •
                (u0Expr P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
                  u0Expr P₀ (tau T C₀ C₁ t) x))) := by
  rw [varphiAcc]

private lemma rpow_three_halves_eq_sqrt_mul {a : ℝ} (ha : 0 < a) :
    a ^ ((3 : ℝ) / 2) = √a * a := by
  rw [Real.sqrt_eq_rpow]
  conv_rhs => rhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha]; norm_num

private lemma rpow_neg_three_halves_eq_inv {a : ℝ} (ha : 0 < a) :
    a ^ (-(3 : ℝ) / 2) = (√a * a)⁻¹ := by
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg ha.le,
    rpow_three_halves_eq_sqrt_mul ha]

/-- Rescaled midpoint identity for `yStarMid` (`eq:x-tau-minus-defn`). -/
theorem yStarMid_div_sqrt_eq {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    (√(1 - tauMid T C₀ C₁ t))⁻¹ • yStarMid P₀ T C₀ C₁ t x =
      (√(1 - tau T C₀ C₁ t))⁻¹ • x -
        ((1 / 2 : ℝ) * (tauMid T C₀ C₁ t - tau T C₀ C₁ t)) •
          u0Expr P₀ (tau T C₀ C₁ t) x := by
  have hbar_pos : 0 < alphaBar T C₀ C₁ t := alphaBar_pos hT hC₀ hC₁ hStep t
  have hprev_pos : 0 < alphaBar T C₀ C₁ (t - 1) := alphaBar_pos hT hC₀ hC₁ hStep (t - 1)
  have ha_pos : 0 < alpha T C₀ C₁ t := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have ha_eq : alpha T C₀ C₁ t = alphaBar T C₀ C₁ t / alphaBar T C₀ C₁ (t - 1) :=
    alpha_of_two_le T C₀ C₁ ht₁
  have hprod : alphaBar T C₀ C₁ (t - 1) * alpha T C₀ C₁ t = alphaBar T C₀ C₁ t := by
    rw [ha_eq, mul_div_cancel₀ _ hprev_pos.ne']
  have hsqrt_prod : √(alphaBar T C₀ C₁ (t - 1)) * √(alpha T C₀ C₁ t) = √(alphaBar T C₀ C₁ t) := by
    rw [← Real.sqrt_mul hprev_pos.le, hprod]
  have hsub : tauMid T C₀ C₁ t - tau T C₀ C₁ t =
      -(alphaBar T C₀ C₁ (t - 1) * (1 - alpha T C₀ C₁ t)) := by
    linarith [tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁]
  rw [yStarMid_def, smul_smul, smul_add, smul_smul, u0Expr_def, smul_smul, hsub, tauMid_def,
    sub_sub_cancel, tau_def, sub_sub_cancel, ← mul_inv, hsqrt_prod]
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [rpow_neg_three_halves_eq_inv hbar_pos]
  have hs_ne : √(alphaBar T C₀ C₁ t) ≠ 0 := (Real.sqrt_pos.mpr hbar_pos).ne'
  rw [← hprod]
  field_simp [hs_ne, hprev_pos.ne', ha_pos.ne']

/-- Integral characterization of `\varphi_t^{\mathrm{acc}}` (`eq:x-tau-t-1-defn`). -/
theorem varphiAcc_div_sqrt_eq_integral {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    (√(1 - tauPrev T C₀ C₁ t))⁻¹ • varphiAcc P₀ T C₀ C₁ t x =
      (√(1 - tau T C₀ C₁ t))⁻¹ • x -
        (1 / 2 : ℝ) • ∫ r in tau T C₀ C₁ t..tauPrev T C₀ C₁ t,
          (u0Expr P₀ (tau T C₀ C₁ t) x +
            ((r - tau T C₀ C₁ t) / (tauMid T C₀ C₁ t - tau T C₀ C₁ t)) •
              (u0Expr P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
                u0Expr P₀ (tau T C₀ C₁ t) x)) := by
  set τ₀ := tau T C₀ C₁ t
  set τm := tauMid T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  set v := u0Expr P₀ τ₀ x
  set w := u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - v
  have h1τ₁ : 0 < 1 - τ₁ := by
    have hlt := (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans
      (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)
    linarith [tau_lt_one hT hC₀ hC₁ hStep t]
  have hs1τ₁ : 0 < √(1 - τ₁) := Real.sqrt_pos.mpr h1τ₁
  rw [varphiAcc_def, smul_smul, inv_mul_cancel₀ hs1τ₁.ne', one_smul]
  have hlin_int : ∫ r in τ₀..τ₁, (r - τ₀) / (τm - τ₀) =
      (1 / 2 : ℝ) * ((τ₁ - τ₀) ^ 2 / (τm - τ₀)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (r - τ₀) ^ 2 / (2 * (τm - τ₀)))
      (f' := fun r ↦ (r - τ₀) / (τm - τ₀))
      (fun r _ ↦ by
        have hd : HasDerivAt (fun s ↦ (s - τ₀) ^ 2) (2 * (r - τ₀)) r := by
          simpa using ((hasDerivAt_id r).sub_const τ₀).fun_pow 2
        refine (hd.div_const (2 * (τm - τ₀))).congr_deriv ?_
        by_cases h0 : τm - τ₀ = 0
        · simp [h0]
        · field_simp [h0])
      ((by fun_prop : Continuous fun r ↦ (r - τ₀) / (τm - τ₀)).intervalIntegrable τ₀ τ₁)
    have hm0 : τm - τ₀ ≠ 0 := sub_ne_zero.mpr (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂).ne
    rw [hftc]; field_simp [hm0]; ring
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ v) volume τ₀ τ₁ := intervalIntegrable_const
  have hint_lin : IntervalIntegrable (fun r : ℝ ↦ ((r - τ₀) / (τm - τ₀)) • w) volume τ₀ τ₁ :=
    (((by fun_prop : Continuous fun r ↦ (r - τ₀) / (τm - τ₀)).smul
      continuous_const).intervalIntegrable τ₀ τ₁)
  have hsc : (1 / 2 : ℝ) * (τ₁ - τ₀) * ((1 / 2 : ℝ) * ((τ₁ - τ₀) / (τm - τ₀))) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((τ₁ - τ₀) ^ 2 / (τm - τ₀))) := by ring
  rw [intervalIntegral.integral_add hint_const hint_lin, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, hlin_int, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, hsc]

private lemma rescaled_varphiAcc_eq {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) • varphiAcc P₀ T C₀ C₁ t x =
      x + (1 - alpha T C₀ C₁ t) •
        (tildeScore P₀ (tau T C₀ C₁ t) x +
          alpha T C₀ C₁ t •
            ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
                tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
              tildeScore P₀ (tau T C₀ C₁ t) x)) := by
  have hbar_pos : 0 < alphaBar T C₀ C₁ t := alphaBar_pos hT hC₀ hC₁ hStep t
  have hprev_pos : 0 < alphaBar T C₀ C₁ (t - 1) := alphaBar_pos hT hC₀ hC₁ hStep (t - 1)
  have h1a_pos : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have h1τ : 0 < 1 - tau T C₀ C₁ t := sub_pos.mpr (tau_lt_one hT hC₀ hC₁ hStep t)
  have hs1τ : 0 < √(1 - tau T C₀ C₁ t) := Real.sqrt_pos.mpr h1τ
  have h1τ₁ : 0 < 1 - tauPrev T C₀ C₁ t := by
    have hlt := (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans
      (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)
    linarith [tau_lt_one hT hC₀ hC₁ hStep t]
  have hs1τ₁ : 0 < √(1 - tauPrev T C₀ C₁ t) := Real.sqrt_pos.mpr h1τ₁
  have ha_eq : alpha T C₀ C₁ t = alphaBar T C₀ C₁ t / alphaBar T C₀ C₁ (t - 1) :=
    alpha_of_two_le T C₀ C₁ ht₁
  have hsub1 : tauPrev T C₀ C₁ t - tau T C₀ C₁ t =
      -(2 * alphaBar T C₀ C₁ t * (1 - alpha T C₀ C₁ t)) := by
    linarith [tau_sub_tauPrev_eq T C₀ C₁ t]
  have hsub2 : tauMid T C₀ C₁ t - tau T C₀ C₁ t =
      -(alphaBar T C₀ C₁ (t - 1) * (1 - alpha T C₀ C₁ t)) := by
    linarith [tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁]
  have hratio : (1 / 2 : ℝ) * ((tauPrev T C₀ C₁ t - tau T C₀ C₁ t) /
      (tauMid T C₀ C₁ t - tau T C₀ C₁ t)) = alpha T C₀ C₁ t := by
    rw [hsub1, hsub2]
    conv_rhs => rw [ha_eq]
    field_simp [hprev_pos.ne', h1a_pos.ne']
  have hrpow_self : (1 - tau T C₀ C₁ t) ^ ((3 : ℝ) / 2) *
      (1 - tau T C₀ C₁ t) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h1τ]; norm_num
  have hrpow_mid : (1 - tau T C₀ C₁ t) ^ ((3 : ℝ) / 2) *
      (1 - tauMid T C₀ C₁ t) ^ (-(3 : ℝ) / 2) = (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) := by
    rw [tau_def, tauMid_def, sub_sub_cancel, sub_sub_cancel, ha_eq,
      Real.div_rpow hbar_pos.le hprev_pos.le, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg hprev_pos.le]
    conv_lhs => rw [← div_eq_mul_inv]
  conv_lhs =>
    rw [varphiAcc_def, Real.sqrt_div h1τ.le, smul_smul, div_mul_cancel₀ _ hs1τ₁.ne', smul_sub,
      smul_smul, mul_inv_cancel₀ hs1τ.ne', one_smul, smul_smul, hratio, hsub1, sub_eq_add_neg,
      ← neg_smul]
  congr 1
  have hcoef : -(√(1 - tau T C₀ C₁ t) * ((1 / 2 : ℝ) *
      -(2 * alphaBar T C₀ C₁ t * (1 - alpha T C₀ C₁ t)))) =
      (1 - alpha T C₀ C₁ t) * (1 - tau T C₀ C₁ t) ^ ((3 : ℝ) / 2) := by
    have hbar_eq : alphaBar T C₀ C₁ t = 1 - tau T C₀ C₁ t := by rw [tau_def]; ring
    rw [hbar_eq, rpow_three_halves_eq_sqrt_mul h1τ]; ring
  rw [hcoef, mul_smul]
  congr 1
  rw [smul_add]
  conv_lhs => lhs; rw [u0Expr_def, smul_smul, hrpow_self, one_smul]
  congr 1
  rw [smul_comm ((1 - tau T C₀ C₁ t) ^ ((3 : ℝ) / 2)) (alpha T C₀ C₁ t)]
  congr 1
  rw [smul_sub, u0Expr_def, u0Expr_def, smul_smul, smul_smul, hrpow_mid, hrpow_self, one_smul]

/-- Difference between `Y_{t-1}^\star` and `\sqrt{(1 - \tau_t) / (1 - \tau_{t-1})}` times
`\varphi_t^{\mathrm{acc}}` on the typical set `E_t` (`eq:Y-t-1-alt`). -/
theorem yStar_sub_rescaled_varphiAcc {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {C₀ C₁ C₂ C₃ c_R : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t) :
    yStar P₀ T C₀ C₁ C₂ C₃ c_R t x -
        √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) • varphiAcc P₀ T C₀ C₁ t x =
      (1 - alpha T C₀ C₁ t) ^ 2 •
        ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
          tildeScore P₀ (tau T C₀ C₁ t) x) := by
  rw [yStar_of_mem_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t hx,
    rescaled_varphiAcc_eq P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x]
  set a := alpha T C₀ C₁ t
  set s := tildeScore P₀ (tau T C₀ C₁ t) x
  set d_s := a ^ ((3 : ℝ) / 2) •
    tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) - s
  rw [add_sub_add_left_eq_sub, ← smul_sub, add_sub_add_left_eq_sub,
    show d_s - a • d_s = (1 - a) • d_s by rw [sub_smul, one_smul], smul_smul, ← sq]

end DiscretizationDefs

/-! ### 2. Lemma `lem:discretization` (`eq:phi=d=X-t-1`) -/

section LemmaDiscretization

/-- Convolution form of Lemma `lem:discretization` (`eq:phi=d=X-t-1`): pushing forward
`forwardLaw P₀ α t` by `x ↦ (√α_t)⁻¹ • Φ_t(x)` and convolving with `N(0, (σ_t² / α_t) I_d)`
recovers `forwardLaw P₀ α (t - 1)`. -/
theorem lemma_discretization_conv {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    ((forwardLaw P₀ (alpha T C₀ C₁) t).map
        (fun x ↦ (√(alpha T C₀ C₁ t))⁻¹ • discretizationMap P₀ T C₀ C₁ t x)) ∗
      multivariateGaussian 0
        ((sigmaSq T C₀ C₁ t / alpha T C₀ C₁ t) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      forwardLaw P₀ (alpha T C₀ C₁) (t - 1) := by
  set a := alpha T C₀ C₁ t
  set τ₀ := tau T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  set σ₂ := sigmaSq T C₀ C₁ t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hσ₂_pos : 0 < σ₂ := sigmaSq_pos hT hC₀ hC₁ hStep ht₂
  have hτ₀ : τ₀ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτ₁_lt : τ₁ < τ₀ :=
    (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)
  have hτ₁ : τ₁ ∈ Set.Ioo 0 1 := ⟨tauPrev_pos hT hC₀ hC₁ hStep ht₁, hτ₁_lt.trans hτ₀.2⟩
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2
  have h1τ₁ : 0 < 1 - τ₁ := sub_pos.mpr hτ₁.2
  set c : ℝ := (√a)⁻¹ * √((1 - τ₀) / (1 - τ₁))
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hL_coe : (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x ↦ c • x := by
    ext x i; simp [L]
  have hcomp : (fun x ↦ (√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x) =
      (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘ probFlow P₀ τ₀ τ₁ := by
    funext x
    simp only [Function.comp_apply, hL_coe, c, discretizationMap_def, varphiStar_def, smul_smul]
    rfl
  rw [forwardLaw_eq_tildeLaw P₀ hT hC₀ hC₁ hStep (by omega) ht₂,
    forwardLaw_eq_tildeLaw P₀ hT hC₀ hC₁ hStep (by omega) (by omega), hcomp,
    ← Measure.map_map L.continuous.measurable (contDiff_probFlow P₀ hτ₀ hτ₁).continuous.measurable,
    tildeLaw_map_probFlow P₀ hτ₀ hτ₁, tildeLaw_def, tildeLaw_def,
    Measure.map_conv_continuousLinearMap L, Measure.conv_assoc]
  have hbar_prev_pos : 0 < alphaBar T C₀ C₁ (t - 1) := alphaBar_pos hT hC₀ hC₁ hStep (t - 1)
  have ha_eq : a = alphaBar T C₀ C₁ t / alphaBar T C₀ C₁ (t - 1) := alpha_of_two_le T C₀ C₁ ht₁
  have hmap1 : (P₀.map (fun x ↦ √(1 - τ₁) • x)).map L =
      P₀.map (fun x ↦ √(1 - tau T C₀ C₁ (t - 1)) • x) := by
    rw [Measure.map_map L.continuous.measurable (by fun_prop)]; congr 1; funext x
    simp only [Function.comp_apply, hL_coe, smul_smul, c]
    congr 1
    rw [Real.sqrt_div h1τ₀.le, mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1τ₁).ne',
      ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr ha_pos.le)]
    congr 1
    rw [show τ₀ = 1 - alphaBar T C₀ C₁ t from tau_def T C₀ C₁ t, tau_def, sub_sub_cancel,
      sub_sub_cancel, ha_eq]
    field_simp [hbar_prev_pos.ne', (alphaBar_pos hT hC₀ hC₁ hStep t).ne']
  have hc_sq : c ^ 2 = (1 - τ₀) / (a * (1 - τ₁)) := by
    dsimp only [c]
    rw [mul_pow, inv_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt (div_nonneg h1τ₀.le h1τ₁.le)]
    field_simp [ha_pos.ne', h1τ₁.ne']
  have hmap2 : (multivariateGaussian 0 (τ₁ • (1 : Matrix (Fin d) (Fin d) ℝ))).map L =
      multivariateGaussian 0 ((c ^ 2 * τ₁) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one.smul hτ₁.1.le) 0 c
    simp only [smul_zero, add_zero, smul_smul] at h
    simpa [hL_coe] using h
  have hconv : multivariateGaussian 0 ((c ^ 2 * τ₁) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∗
        multivariateGaussian 0 ((σ₂ / a) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      multivariateGaussian 0 (tau T C₀ C₁ (t - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (Matrix.PosSemidef.one.smul (mul_nonneg (sq_nonneg c) hτ₁.1.le))
      (Matrix.PosSemidef.one.smul (div_nonneg hσ₂_pos.le ha_pos.le)), add_zero, ← add_smul]
    congr 2
    have hvar := tau_variance_identity hT hC₀ hC₁ hStep ht₁
    rw [hc_sq, tau_def]
    calc (1 - τ₀) / (a * (1 - τ₁)) * τ₁ + σ₂ / a
        = ((1 - τ₀) * τ₁ / (1 - τ₁) + σ₂) / a := by field_simp [ha_pos.ne', h1τ₁.ne']
      _ = (a * (1 - alphaBar T C₀ C₁ (t - 1))) / a := by rw [hvar]
      _ = 1 - alphaBar T C₀ C₁ (t - 1) := mul_div_cancel_left₀ _ ha_pos.ne'
  rw [hmap1, hmap2, hconv]

/-- **Lemma `lem:discretization`** (`eq:phi=d=X-t-1`): for `2 ≤ t ≤ T`,
`(√α_t)⁻¹ (Φ_t(X_t) + σ_t Z_t)` has the exact marginal distribution of `X_{t-1}`. -/
theorem lemma_discretization {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ (√(alpha T C₀ C₁ t))⁻¹ •
          (discretizationMap P₀ T C₀ C₁ t p.1 + √(sigmaSq T C₀ C₁ t) • p.2)) =
      forwardLaw P₀ (alpha T C₀ C₁) (t - 1) := by
  set a := alpha T C₀ C₁ t
  set σ₂ := sigmaSq T C₀ C₁ t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hσ₂_pos : 0 < σ₂ := sigmaSq_pos hT hC₀ hC₁ hStep ht₂
  have hτ₀ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτ₁ : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tauPrev_pos hT hC₀ hC₁ hStep ht₁,
      ((tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans
        (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)).trans hτ₀.2⟩
  have hgauss : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ √(σ₂ / a) • z) =
      multivariateGaussian 0 ((σ₂ / a) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← multivariateGaussian_zero_one]
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 0 (√(σ₂ / a))
    simp only [smul_zero, add_zero, Real.sq_sqrt (div_nonneg hσ₂_pos.le ha_pos.le)] at h
    simpa using h
  have hf_meas : Measurable (fun x ↦ (√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x) :=
    ((continuous_discretizationMap P₀ hτ₀ hτ₁).const_smul (√a)⁻¹).measurable
  have hg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ √(σ₂ / a) • z) := by fun_prop
  have hmap_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (√a)⁻¹ • (discretizationMap P₀ T C₀ C₁ t p.1 + √σ₂ • p.2)) =
      (fun p ↦ p.1 + p.2) ∘
        Prod.map (fun x ↦ (√a)⁻¹ • discretizationMap P₀ T C₀ C₁ t x) (fun z ↦ √(σ₂ / a) • z) := by
    funext ⟨x, z⟩
    simp only [Function.comp_apply, Prod.map_apply, smul_add, smul_smul,
      Real.sqrt_div hσ₂_pos.le, inv_mul_eq_div]
  rw [hmap_eq, ← Measure.map_map (by fun_prop) (hf_meas.prodMap hg_meas),
    ← Measure.map_prod_map _ _ hf_meas hg_meas, hgauss, ← Measure.conv]
  exact lemma_discretization_conv P₀ hT hC₀ hC₁ hStep ht₁ ht₂

end LemmaDiscretization

/-! ### 3. Double-integral representation of `\Psi_t` (`eq:Psi-expression-integral`) -/

section DoubleIntegralRep

/-- Double-integral representation of `\Psi_t(x)` (`eq:Psi-expression-integral`). -/
theorem psiMap_eq_double_integral {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    psiMap P₀ T C₀ C₁ t x =
      -(((1 - tau T C₀ C₁ t) ^ ((3 : ℝ) / 2) / (tau T C₀ C₁ t - tauPrev T C₀ C₁ t)) •
        ∫ r' in tau T C₀ C₁ t..tauPrev T C₀ C₁ t,
          ∫ r in tau T C₀ C₁ t..r',
            u1Expr P₀ r (probFlow P₀ (tau T C₀ C₁ t) r x)) := by
  set τ₀ := tau T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  set a := alpha T C₀ C₁ t
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hτ₀ : τ₀ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2
  have hτ₁_pos : 0 < τ₁ := tauPrev_pos hT hC₀ hC₁ hStep ht₁
  have hτ₁_lt : τ₁ < τ₀ :=
    (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)
  have hsub : Set.uIcc τ₀ τ₁ ⊆ Set.Ioo 0 1 := by
    rw [Set.uIcc_of_ge hτ₁_lt.le]
    exact fun r hr ↦ ⟨lt_of_lt_of_le hτ₁_pos hr.1, lt_of_le_of_lt hr.2 hτ₀.2⟩
  have hinner : ∀ r' ∈ Set.uIcc τ₀ τ₁,
      ∫ r in τ₀..r', u1Expr P₀ r (probFlow P₀ τ₀ r x) =
        u0Expr P₀ r' (probFlow P₀ τ₀ r' x) - u0Expr P₀ τ₀ x := by
    intro r' hr'
    have hsub' : Set.uIcc τ₀ r' ⊆ Set.Ioo 0 1 := fun r hr ↦
      hsub (Set.uIcc_subset_uIcc_left hr' hr)
    have hint' : IntervalIntegrable
        (fun r ↦ u1Expr P₀ r (probFlow P₀ τ₀ r x)) volume τ₀ r' :=
      ((continuousOn_u1Flow P₀ hτ₀ x).mono hsub').intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ u0Expr P₀ r (probFlow P₀ τ₀ r x))
      (f' := fun r ↦ u1Expr P₀ r (probFlow P₀ τ₀ r x))
      (fun r hr ↦ hasDerivAt_u0Flow P₀ hτ₀ (hsub' hr) x) hint', probFlow_init P₀ hτ₀.2 x]
  have hdouble : ∫ r' in τ₀..τ₁, ∫ r in τ₀..r', u1Expr P₀ r (probFlow P₀ τ₀ r x) =
      (∫ r' in τ₀..τ₁, u0Expr P₀ r' (probFlow P₀ τ₀ r' x)) - (τ₁ - τ₀) • u0Expr P₀ τ₀ x := by
    rw [intervalIntegral.integral_congr hinner,
      intervalIntegral.integral_sub (((continuousOn_u0Flow P₀ hτ₀ x).mono hsub).intervalIntegrable)
        intervalIntegrable_const, intervalIntegral.integral_const]
  rw [hdouble, smul_sub, smul_smul, neg_sub, psiMap_def,
    discretizationMap_eq_sub_integral P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x,
    sub_sub_cancel_left, smul_sub, smul_neg, smul_smul, smul_smul,
    inv_mul_cancel₀ h1a_pos.ne', one_smul]
  dsimp only [τ₀, τ₁, a] at *
  have hdiff_ne : τ₀ - τ₁ ≠ 0 := (sub_pos.mpr hτ₁_lt).ne'
  have hc1 : (1 - a)⁻¹ * ((1 / 2 : ℝ) * √(1 - τ₀)) = (1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁) := by
    rw [← two_div_tau_sub_tauPrev hT hC₀ hC₁ hStep t, rpow_three_halves_eq_sqrt_mul h1τ₀]
    field_simp [hdiff_ne]; ring
  have hc2 : ((1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁) * (τ₁ - τ₀)) • u0Expr P₀ τ₀ x =
      -tildeScore P₀ τ₀ x := by
    rw [show (1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁) * (τ₁ - τ₀) = -(1 - τ₀) ^ ((3 : ℝ) / 2) by
      field_simp [hdiff_ne]; ring, u0Expr_def, smul_smul, neg_mul, ← Real.rpow_add h1τ₀]
    norm_num
  rw [hc1, hc2]; abel

end DoubleIntegralRep

/-! ### 4. Double-integral norm bounds and Carathéodory measurability -/

section DoubleIntegralHelpers

private lemma norm_double_intervalIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    ‖∫ r' in b..a, ∫ r in b..r', f r‖ ≤ (b - a) * ∫ r in a..b, ‖f r‖ := by
  have hswap : ∫ r' in b..a, ∫ r in b..r', f r = ∫ r' in a..b, ∫ r in r'..b, f r := by
    rw [intervalIntegral.integral_symm a b]
    simp_rw [intervalIntegral.integral_symm (a := _) (b := b)]
    rw [intervalIntegral.integral_neg, neg_neg]
  rw [hswap]
  have hcont_norm : ContinuousOn (fun r ↦ ‖f r‖) (Set.Icc a b) := hf.norm
  have hint_norm : IntervalIntegrable (fun r ↦ ‖f r‖) volume a b :=
    hcont_norm.intervalIntegrable_of_Icc hab
  have hinner_le : ∀ r' ∈ Set.Icc a b, ‖∫ r in r'..b, f r‖ ≤ ∫ r in a..b, ‖f r‖ := by
    intro r' hr'
    have h1 := intervalIntegral.norm_integral_le_integral_norm hr'.2 (μ := volume) (f := f)
    have h2 : ∫ r in r'..b, ‖f r‖ ≤ ∫ r in a..b, ‖f r‖ := by
      rw [intervalIntegral.integral_of_le hr'.2, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set hint_norm.1 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun r hr ↦ ⟨hr'.1.trans_lt hr.1, hr.2⟩)
    exact h1.trans h2
  have hcont_inner : ContinuousOn (fun r' ↦ ∫ r in r'..b, f r) (Set.Icc a b) := by
    have hsplit : ∀ r' ∈ Set.Icc a b,
        ∫ r in r'..b, f r = (∫ r in a..b, f r) - ∫ r in a..r', f r := by
      intro r' hr'
      have h1 : IntervalIntegrable f volume a r' :=
        (hf.mono (Set.Icc_subset_Icc_right hr'.2)).intervalIntegrable_of_Icc hr'.1
      have h2 : IntervalIntegrable f volume r' b :=
        (hf.mono (Set.Icc_subset_Icc_left hr'.1)).intervalIntegrable_of_Icc hr'.2
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
    refine (continuousOn_const.sub ?_).congr hsplit
    exact (intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc hab) (Set.left_mem_uIcc)).mono (by rw [Set.uIcc_of_le hab])
  have houter := (intervalIntegral.norm_integral_le_integral_norm hab
    (f := fun r' ↦ ∫ r in r'..b, f r)).trans
    (intervalIntegral.integral_mono_on (μ := volume) hab
      (hcont_inner.norm.intervalIntegrable_of_Icc hab) intervalIntegrable_const hinner_le)
  have hconst : ∫ _ in a..b, (∫ r in a..b, ‖f r‖) = (b - a) * ∫ r in a..b, ‖f r‖ := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  exact houter.trans_eq hconst

private lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ r in a..b, g r) ^ 2 ≤ (b - a) * ∫ r in a..b, g r ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  set c : ℝ := (∫ r in a..b, g r) / (b - a)
  have h1 : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable (fun r ↦ g r ^ 2) volume a b :=
    (hg.fun_pow 2).intervalIntegrable_of_Icc hab
  have hnn : 0 ≤ ∫ r in a..b, (g r - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun r _ ↦ sq_nonneg _
  have hexp : (fun r ↦ (g r - c) ^ 2) = fun r ↦ g r ^ 2 - (2 * c) * g r + c ^ 2 := by
    funext r; ring
  rw [hexp, intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hsimp : (2 * c) * (∫ r in a..b, g r) - (b - a) * c ^ 2 =
      (∫ r in a..b, g r) ^ 2 / (b - a) := by
    dsimp only [c]; field_simp [hba.ne']; ring
  have hdiv : (∫ r in a..b, g r) ^ 2 / (b - a) ≤ ∫ r in a..b, g r ^ 2 := by linarith
  exact (div_le_iff₀' hba).mp hdiv

private lemma norm_double_intervalIntegral_pow_four_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    ‖∫ r' in b..a, ∫ r in b..r', f r‖ ^ 4 ≤ (b - a) ^ 7 * ∫ r in a..b, ‖f r‖ ^ 4 := by
  have h1 := norm_double_intervalIntegral_le hab hf
  have h2 := sq_intervalIntegral_le hab hf.norm
  have h3 := sq_intervalIntegral_le hab (hf.norm.fun_pow 2)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hint_nn : 0 ≤ ∫ r in a..b, ‖f r‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  have hint2_nn : 0 ≤ ∫ r in a..b, ‖f r‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hpow4 : (∫ r in a..b, ‖f r‖) ^ 4 ≤ (b - a) ^ 3 * ∫ r in a..b, ‖f r‖ ^ 4 := by
    have hsq2 : ((∫ r in a..b, ‖f r‖) ^ 2) ^ 2 ≤ ((b - a) * ∫ r in a..b, ‖f r‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2 2
    have h4eq : (fun r ↦ (‖f r‖ ^ 2) ^ 2) = fun r ↦ ‖f r‖ ^ 4 := by funext r; ring
    rw [h4eq] at h3
    calc (∫ r in a..b, ‖f r‖) ^ 4 = ((∫ r in a..b, ‖f r‖) ^ 2) ^ 2 := by ring
      _ ≤ ((b - a) * ∫ r in a..b, ‖f r‖ ^ 2) ^ 2 := hsq2
      _ = (b - a) ^ 2 * (∫ r in a..b, ‖f r‖ ^ 2) ^ 2 := by ring
      _ ≤ (b - a) ^ 2 * ((b - a) * ∫ r in a..b, ‖f r‖ ^ 4) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (b - a) ^ 3 * ∫ r in a..b, ‖f r‖ ^ 4 := by ring
  calc ‖∫ r' in b..a, ∫ r in b..r', f r‖ ^ 4
      ≤ ((b - a) * ∫ r in a..b, ‖f r‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h1 4
    _ = (b - a) ^ 4 * (∫ r in a..b, ‖f r‖) ^ 4 := by ring
    _ ≤ (b - a) ^ 4 * ((b - a) ^ 3 * ∫ r in a..b, ‖f r‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4 (pow_nonneg hba 4)
    _ = (b - a) ^ 7 * ∫ r in a..b, ‖f r‖ ^ 4 := by ring

private lemma aemeasurable_caratheodory_Ioc {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {a b : ℝ} (hab : a < b) {f : ℝ → X → ℝ}
    (hf_cont : ∀ x, ContinuousOn (fun r ↦ f r x) (Set.Icc a b))
    (hf_meas : ∀ r ∈ Set.Icc a b, Measurable (f r)) :
    AEMeasurable (fun p : ℝ × X ↦ f p.1 p.2) ((volume.restrict (Set.Ioc a b)).prod μ) := by
  let pt (n k : ℕ) : ℝ := a + ((k : ℝ) + 1) * (b - a) / ((n : ℝ) + 1)
  let seg (n k : ℕ) : Set ℝ :=
    Set.Ioc (a + (k : ℝ) * (b - a) / ((n : ℝ) + 1)) (pt n k)
  let g (n : ℕ) (p : ℝ × X) : ℝ :=
    ∑ k ∈ Finset.range (n + 1), if p.1 ∈ seg n k then f (pt n k) p.2 else 0
  have hpt_mem : ∀ n k, k < n + 1 → pt n k ∈ Set.Icc a b := by
    intro n k hk
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hk
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨?_, ?_⟩
    · dsimp only [pt]; linarith [div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        hba.le) hn.le]
    · dsimp only [pt]
      have hdiv : ((k : ℝ) + 1) * (b - a) / ((n : ℝ) + 1) ≤ b - a :=
        (div_le_iff₀ hn).mpr ((mul_le_mul_of_nonneg_right hk1 hba.le).trans_eq (mul_comm _ _))
      linarith
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    exact Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      ((hf_meas _ (hpt_mem n k hk')).comp measurable_snd) measurable_const
  let target : ℝ × X → ℝ := (Set.Ioc a b ×ˢ Set.univ).indicator (fun p ↦ f p.1 p.2)
  have htend : ∀ p : ℝ × X, Filter.Tendsto (fun n ↦ g n p) Filter.atTop (𝓝 (target p)) := by
    intro ⟨r, x⟩
    by_cases hr : r ∈ Set.Ioc a b
    · have htarget : target (r, x) = f r x := by
        simp only [target, Set.indicator_of_mem (Set.mk_mem_prod hr (Set.mem_univ x))]
      rw [htarget]
      have hba : 0 < b - a := sub_pos.mpr hab
      have hval : ∀ n, ∃ k < n + 1, g n (r, x) = f (pt n k) x ∧
          |pt n k - r| ≤ (b - a) / ((n : ℝ) + 1) := by
        intro n
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        set u : ℝ := (r - a) * ((n : ℝ) + 1) / (b - a)
        have hu_pos : 0 < u := div_pos (mul_pos (sub_pos.mpr hr.1) hn) hba
        have hu_le : u ≤ (n : ℝ) + 1 :=
          (div_le_iff₀ hba).mpr (by nlinarith [hr.2])
        set m : ℕ := Nat.ceil u - 1
        have hceil_pos : 1 ≤ Nat.ceil u := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hu_pos)
        have hceil_le : Nat.ceil u ≤ n + 1 := Nat.ceil_le.mpr (by exact_mod_cast hu_le)
        have hm_lt : m < n + 1 := by omega
        have hm_cast : (m : ℝ) + 1 = (Nat.ceil u : ℝ) := by
          have : m + 1 = Nat.ceil u := Nat.sub_add_cancel hceil_pos
          exact_mod_cast this
        have hm_in : r ∈ seg n m := by
          refine ⟨?_, ?_⟩
          · have hlt : (m : ℝ) < u := by
              have hlt_nat : m < Nat.ceil u := by omega
              exact (Nat.lt_ceil).mp hlt_nat
            have h1 : (m : ℝ) * (b - a) < (r - a) * ((n : ℝ) + 1) := by
              have := (lt_div_iff₀ hba).mp hlt; linarith
            have h2 : (m : ℝ) * (b - a) / ((n : ℝ) + 1) < r - a :=
              (div_lt_iff₀ hn).mpr h1
            linarith
          · have hle : u ≤ (m : ℝ) + 1 := by rw [hm_cast]; exact Nat.le_ceil u
            have h1 : (r - a) * ((n : ℝ) + 1) ≤ ((m : ℝ) + 1) * (b - a) := by
              have := (div_le_iff₀ hba).mp hle; linarith
            have h2 : r - a ≤ ((m : ℝ) + 1) * (b - a) / ((n : ℝ) + 1) :=
              (le_div_iff₀ hn).mpr h1
            dsimp only [pt]; linarith
        have huniq : ∀ j, j ≠ m → r ∉ seg n j := by
          intro j hj hmem
          rcases lt_or_gt_of_ne hj with hjm | hmj
          · have hle : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjm
            have h1 : pt n j ≤ a + (m : ℝ) * (b - a) / ((n : ℝ) + 1) := by
              dsimp only [pt]
              linarith [div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle hba.le) hn.le]
            linarith [hmem.2, hm_in.1]
          · have hle : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmj
            have h1 : pt n m ≤ a + (j : ℝ) * (b - a) / ((n : ℝ) + 1) := by
              dsimp only [pt]
              linarith [div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle hba.le) hn.le]
            linarith [hm_in.2, hmem.1]
        refine ⟨m, hm_lt, ?_, ?_⟩
        · dsimp only [g]
          rw [Finset.sum_eq_single m
            (fun j _ hj ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem (huniq j hj))
            (fun hm' ↦ absurd (Finset.mem_range.mpr hm_lt) hm'),
            ite_eq_left_iff.mpr (fun h ↦ absurd hm_in h)]
        · rw [abs_of_nonneg (sub_nonneg.mpr hm_in.2)]
          have h1 : pt n m - (a + (m : ℝ) * (b - a) / ((n : ℝ) + 1)) = (b - a) / ((n : ℝ) + 1) := by
            dsimp only [pt]; ring
          linarith [hm_in.1]
      choose k hk_lt hk_eq hk_dist using hval
      simp_rw [hk_eq]
      have hpt_tend : Filter.Tendsto (fun n ↦ pt n (k n)) Filter.atTop (𝓝 r) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlt : (b - a) / ((n : ℝ) + 1) < ε :=
          (div_lt_iff₀ hn_pos).mpr (by
            have h1 := (div_lt_iff₀ hε).mp hN
            nlinarith)
        exact (hk_dist n).trans_lt hlt
      exact (hf_cont x r ⟨hr.1.le, hr.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_tend
          (Filter.Eventually.of_forall fun n ↦ hpt_mem n (k n) (hk_lt n)))
    · have htarget : target (r, x) = 0 := by simp [target, hr]
      rw [htarget]
      have hzero : ∀ n, g n (r, x) = 0 := fun n ↦ by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : k < n + 1 := Finset.mem_range.mp hk
        have hsub : seg n k ⊆ Set.Ioc a b := fun s hs ↦ by
          refine ⟨?_, hs.2.trans (hpt_mem n k hk').2⟩
          have hnn : 0 ≤ (k : ℝ) * (b - a) / ((n : ℝ) + 1) := by positivity
          linarith [hs.1]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hsub h) hr
      simp_rw [hzero]; exact tendsto_const_nhds
  have htarget_meas : Measurable target := measurable_of_tendsto_metrizable hg_meas
    (tendsto_pi_nhds.mpr htend)
  refine ⟨target, htarget_meas, ?_⟩
  have hmem : ∀ᵐ p : ℝ × X ∂((volume.restrict (Set.Ioc a b)).prod μ), p.1 ∈ Set.Ioc a b := by
    have h1 : ∀ᵐ r ∂(volume.restrict (Set.Ioc a b)), r ∈ Set.Ioc a b :=
      ae_restrict_mem measurableSet_Ioc
    exact MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
  filter_upwards [hmem] with p hp
  simp only [target, Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ p.2))]

end DoubleIntegralHelpers

/-! ### 5. Typical-set uniform bound `eq:E-subset-Psi` -/

section TypicalSetBound

/-- **Lemma `lem:outlier` (Part 1, `eq:E-subset-Psi`)**: uniform norm bound on `\Psi_t(x)` over
the typical set `E_t`. -/
theorem norm_psiMap_le_of_mem_typicalSet {C₀ C₁ C₂ : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC₂ : 1 ≤ C₂) :
    ∃ C₄ > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {C₃ c_R : ℝ}, 1 ≤ d → 2 ≤ T →
      2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ →
      ∀ {t : ℕ}, 2 ≤ t → t ≤ T → ∀ {x : EuclideanSpace ℝ (Fin d)},
      x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t →
      ‖psiMap P₀ T C₀ C₁ t x‖ ≤
        C₄ * (1 - alpha T C₀ C₁ t) *
          ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hc_nn : 0 ≤ 2 * C₁ + 2 := by linarith
  obtain ⟨Cu1, hCu1_pos, hu1_bd⟩ := norm_u1Expr_le_of_neg_log_density hc_nn
  refine ⟨2 * Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2), by positivity,
    fun {d T} P₀ _ {C₃ c_R} hd hT hStep_sm {t} ht₁ ht₂ {x} hx ↦ ?_⟩
  have hStep_inv : (32 * (2 * C₁ + 21))⁻¹ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by linarith) (by norm_num)]
    linarith
  have hStep4 : C₁ * Real.log T / T ≤ 1 / 4 := by
    have h1 : 2 * (C₁ * Real.log T / T) ≤ 1 / 2 :=
      (le_of_eq (by ring)).trans (hStep_sm.trans hStep_inv)
    linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set τ₀ := tau T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  set a := alpha T C₀ C₁ t
  have hτ₀ : τ₀ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτ₀_pos : 0 < τ₀ := hτ₀.1
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2
  have hτ₁_pos : 0 < τ₁ := tauPrev_pos hT hC₀_pos hC₁ hStep ht₁
  have hτ₁_lt : τ₁ < τ₀ :=
    (tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂).trans
      (tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂)
  have hT_ge2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlogT : 0 < Real.log T := by linarith [log_ge_half hT]
  have hτ₁_lb : (T : ℝ) ^ (-(2 * C₁ + 2)) ≤ τ₁ := by
    have hτ₀_lb := tau_rpow_lb hT hC₀ hC₁ hStep t
    have hhalf := half_tau_le_tauPrev hT hC₀_pos hC₁ hStep4 ht₁
    have hinv_le : (T : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hT_ge2
    have hrpow : (T : ℝ) ^ (-(2 * C₁ + 2)) = (T : ℝ)⁻¹ * (T : ℝ) ^ (-(2 * C₁ + 1)) := by
      rw [show -(2 * C₁ + 2) = (-1 : ℝ) + -(2 * C₁ + 1) by ring, Real.rpow_add hT_pos,
        Real.rpow_neg_one]
    rw [hrpow]
    exact (mul_le_mul hinv_le hτ₀_lb (Real.rpow_nonneg hT_pos.le _) (by norm_num)).trans hhalf
  have hsub : Set.Icc τ₁ τ₀ ⊆ Set.Ioo 0 1 :=
    fun r hr ↦ ⟨lt_of_lt_of_le hτ₁_pos hr.1, lt_of_le_of_lt hr.2 hτ₀.2⟩
  have hx_dens : -Real.log (tildeDensity P₀ τ₀ x) ≤ C₂ * d * Real.log T :=
    ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t x).mp hx).1
  set M : ℝ := Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * (1 - τ₀)⁻¹ *
    ((d : ℝ) * Real.log T / (τ₀ * (1 - τ₀))) ^ ((3 : ℝ) / 2)
  have hu1_pt : ∀ r ∈ Set.Icc τ₁ τ₀, ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ≤ M := by
    intro r hr
    have hr_ioo : r ∈ Set.Ioo 0 1 := hsub hr
    have hr_pos : 0 < r := hr_ioo.1
    have h1r : 0 < 1 - r := sub_pos.mpr hr_ioo.2
    have hdens_r := neg_log_tildeDensity_probFlow_schedule_le P₀ hd hT hC₀ hC₁ hStep_sm hC₂
      ht₁ ht₂ hx_dens hr
    have hpt := hu1_bd P₀ hd hT (by linarith : 1 ≤ 2 * C₂) hr_ioo (hτ₁_lb.trans hr.1) hdens_r
    have hinv_le : (1 - r)⁻¹ ≤ (1 - τ₀)⁻¹ := inv_anti₀ h1τ₀ (by linarith [hr.2])
    have hprod_ge := tau_mul_one_sub_le_of_mem_Icc hT hC₀_pos hC₁ hStep4 ht₁ hr
    have hfrac_le : 2 * C₂ * d * Real.log T / (r * (1 - r)) ≤
        4 * C₂ * ((d : ℝ) * Real.log T / (τ₀ * (1 - τ₀))) := by
      have hnum_nn : 0 ≤ 2 * C₂ * d * Real.log T := by positivity
      calc 2 * C₂ * d * Real.log T / (r * (1 - r))
          ≤ 2 * C₂ * d * Real.log T / ((1 / 2) * (τ₀ * (1 - τ₀))) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hprod_ge
        _ = 4 * C₂ * ((d : ℝ) * Real.log T / (τ₀ * (1 - τ₀))) := by
            rw [show (1 / 2 : ℝ) * (τ₀ * (1 - τ₀)) = (τ₀ * (1 - τ₀)) / 2 by ring]
            field_simp [hτ₀_pos.ne', h1τ₀.ne']; ring
    have hrpow_le : (2 * C₂ * d * Real.log T / (r * (1 - r))) ^ ((3 : ℝ) / 2) ≤
        (4 * C₂) ^ ((3 : ℝ) / 2) * ((d : ℝ) * Real.log T / (τ₀ * (1 - τ₀))) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hfrac_le (by norm_num)
    refine hpt.trans ?_
    calc Cu1 * (1 - r)⁻¹ * (2 * C₂ * d * Real.log T / (r * (1 - r))) ^ ((3 : ℝ) / 2)
        ≤ Cu1 * (1 - τ₀)⁻¹ *
            ((4 * C₂) ^ ((3 : ℝ) / 2) *
              ((d : ℝ) * Real.log T / (τ₀ * (1 - τ₀))) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hCu1_pos.le) hrpow_le (by positivity)
            (by positivity)
      _ = M := by dsimp only [M]; ring
  have hcont_u1 : ContinuousOn (fun r ↦ u1Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Icc τ₁ τ₀) :=
    (continuousOn_u1Flow P₀ hτ₀ x).mono hsub
  have hdb : ‖∫ r' in τ₀..τ₁, ∫ r in τ₀..r', u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ≤
      (τ₀ - τ₁) ^ 2 * M := by
    have h1 := norm_double_intervalIntegral_le hτ₁_lt.le hcont_u1
    have h2 : ∫ r in τ₁..τ₀, ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ≤ (τ₀ - τ₁) * M := by
      have h2' := intervalIntegral.integral_mono_on (μ := volume) hτ₁_lt.le
        (hcont_u1.norm.intervalIntegrable_of_Icc hτ₁_lt.le) intervalIntegrable_const hu1_pt
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2'
      exact h2'
    calc ‖∫ r' in τ₀..τ₁, ∫ r in τ₀..r', u1Expr P₀ r (probFlow P₀ τ₀ r x)‖
        ≤ (τ₀ - τ₁) * ∫ r in τ₁..τ₀, ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ := h1
      _ ≤ (τ₀ - τ₁) * ((τ₀ - τ₁) * M) :=
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hτ₁_lt.le)
      _ = (τ₀ - τ₁) ^ 2 * M := by ring
  have hnorm_psi : ‖psiMap P₀ T C₀ C₁ t x‖ ≤
      ((1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁)) * ((τ₀ - τ₁) ^ 2 * M) := by
    rw [psiMap_eq_double_integral P₀ hT hC₀_pos hC₁ hStep ht₁ ht₂ x, norm_neg,
      norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h1τ₀.le _)
        (sub_nonneg.mpr hτ₁_lt.le))]
    exact mul_le_mul_of_nonneg_left hdb (by positivity)
  refine hnorm_psi.trans_eq ?_
  have hrpow_split : ((d : ℝ) * Real.log T / (τ₀ * (1 - τ₀))) ^ ((3 : ℝ) / 2) =
      ((d : ℝ) * Real.log T / τ₀) ^ ((3 : ℝ) / 2) / (1 - τ₀) ^ ((3 : ℝ) / 2) := by
    rw [show (d : ℝ) * Real.log T / (τ₀ * (1 - τ₀)) = ((d : ℝ) * Real.log T / τ₀) / (1 - τ₀) by
      field_simp [hτ₀_pos.ne', h1τ₀.ne'], Real.div_rpow (by positivity) h1τ₀.le]
  have hdiff_eq : τ₀ - τ₁ = 2 * (1 - τ₀) * (1 - a) := by
    rw [tau_sub_tauPrev_eq, show τ₀ = 1 - alphaBar T C₀ C₁ t from tau_def T C₀ C₁ t]; ring
  dsimp only [M]
  rw [hrpow_split, show 1 - alphaBar T C₀ C₁ t = τ₀ from (tau_def T C₀ C₁ t).symm]
  have hdiff_ne : τ₀ - τ₁ ≠ 0 := (sub_pos.mpr hτ₁_lt).ne'
  have hrpow_ne : (1 - τ₀) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1τ₀ _).ne'
  calc (1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁) * ((τ₀ - τ₁) ^ 2 *
        (Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * (1 - τ₀)⁻¹ *
          (((d : ℝ) * Real.log T / τ₀) ^ ((3 : ℝ) / 2) / (1 - τ₀) ^ ((3 : ℝ) / 2))))
      = Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * ((τ₀ - τ₁) / (1 - τ₀)) *
          ((d : ℝ) * Real.log T / τ₀) ^ ((3 : ℝ) / 2) := by
        field_simp [hdiff_ne, h1τ₀.ne', hrpow_ne]
    _ = 2 * Cu1 * (4 * C₂) ^ ((3 : ℝ) / 2) * (1 - a) *
          ((d : ℝ) * Real.log T / τ₀) ^ ((3 : ℝ) / 2) := by
        rw [hdiff_eq]; field_simp [h1τ₀.ne']

end TypicalSetBound

/-! ### 6. Fourth-moment bound and outlier complement bound `eq:psi-E-c-ub` -/

section OutlierBound

/-- Fourth-moment bound for `\Psi_t(X_t)` under `forwardLaw P₀ α t`. -/
theorem integral_psiMap_pow_four_le :
    ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {C₀ C₁ : ℝ}, 1 ≤ d → 2 ≤ T → 0 < C₀ → 8 * C₀ + 8 ≤ C₁ →
      C₁ * Real.log T / T ≤ 1 / 4 → ∀ {t : ℕ}, 2 ≤ t → t ≤ T →
      Integrable (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4) (forwardLaw P₀ (alpha T C₀ C₁) t) ∧
      ∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
        C * (1 - alpha T C₀ C₁ t) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 6 := by
  obtain ⟨Cm, hCm_pos, hmom⟩ := moment_u1Expr_le_pos (k := 4) (by norm_num)
  refine ⟨1024 * Cm, by positivity, fun {d T} P₀ _ {C₀ C₁} hd hT hC₀ hC₁ hStep4 {t} ht₁ ht₂ ↦ ?_⟩
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  rw [forwardLaw_eq_tildeLaw P₀ hT hC₀ hC₁ hStep (by omega) ht₂]
  set τ₀ := tau T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  set a := alpha T C₀ C₁ t
  set μ := tildeLaw P₀ τ₀
  have hτ₀ : τ₀ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτ₀_pos : 0 < τ₀ := hτ₀.1
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2
  have hτ₁_pos : 0 < τ₁ := tauPrev_pos hT hC₀ hC₁ hStep ht₁
  have hτ₁_lt : τ₁ < τ₀ :=
    (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂).trans (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂)
  have hτ₁ : τ₁ ∈ Set.Ioo 0 1 := ⟨hτ₁_pos, hτ₁_lt.trans hτ₀.2⟩
  have hsub : Set.Icc τ₁ τ₀ ⊆ Set.Ioo 0 1 :=
    fun r hr ↦ ⟨lt_of_lt_of_le hτ₁_pos hr.1, lt_of_le_of_lt hr.2 hτ₀.2⟩
  set K : ℝ := (1 - τ₀) ^ 6 * (τ₀ - τ₁) ^ 3
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t x‖ ^ 4) ≤
        ENNReal.ofReal K *
          ∫⁻ r in Set.Ioc τ₁ τ₀, ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) := by
    intro x
    have hcont : ContinuousOn (fun r ↦ u1Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Icc τ₁ τ₀) :=
      (continuousOn_u1Flow P₀ hτ₀ x).mono hsub
    have h4 := norm_double_intervalIntegral_pow_four_le hτ₁_lt.le hcont
    have hnorm_psi : ‖psiMap P₀ T C₀ C₁ t x‖ =
        ((1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁)) *
          ‖∫ r' in τ₀..τ₁, ∫ r in τ₀..r', u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ := by
      rw [psiMap_eq_double_integral P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x, norm_neg,
        norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h1τ₀.le _)
          (sub_nonneg.mpr hτ₁_lt.le))]
    have hpow4 : ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 ≤
        K * ∫ r in τ₁..τ₀, ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4 := by
      have hcoef : ((1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁)) ^ 4 * (τ₀ - τ₁) ^ 7 = K := by
        have hrpow4 : ((1 - τ₀) ^ ((3 : ℝ) / 2)) ^ 4 = (1 - τ₀) ^ 6 := by
          rw [← Real.rpow_natCast ((1 - τ₀) ^ ((3 : ℝ) / 2)) 4, ← Real.rpow_mul h1τ₀.le]
          norm_num
        rw [div_pow, hrpow4]
        dsimp only [K]; field_simp [(sub_pos.mpr hτ₁_lt).ne']
      calc ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4
          = (((1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁)) *
              ‖∫ r' in τ₀..τ₁, ∫ r in τ₀..r', u1Expr P₀ r (probFlow P₀ τ₀ r x)‖) ^ 4 := by
            rw [hnorm_psi]
        _ = ((1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁)) ^ 4 *
              ‖∫ r' in τ₀..τ₁, ∫ r in τ₀..r', u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4 := by ring
        _ ≤ ((1 - τ₀) ^ ((3 : ℝ) / 2) / (τ₀ - τ₁)) ^ 4 *
              ((τ₀ - τ₁) ^ 7 * ∫ r in τ₁..τ₀, ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = K * ∫ r in τ₁..τ₀, ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4 := by
            rw [← mul_assoc, hcoef]
    have hint_Ioc : IntegrableOn (fun r ↦ ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4)
        (Set.Ioc τ₁ τ₀) volume :=
      ((hcont.norm.pow 4).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hofReal : ENNReal.ofReal (∫ r in τ₁..τ₀, ‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) =
        ∫⁻ r in Set.Ioc τ₁ τ₀, ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) := by
      rw [intervalIntegral.integral_of_le hτ₁_lt.le,
        ofReal_integral_eq_lintegral_ofReal hint_Ioc
          (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    exact (ENNReal.ofReal_le_ofReal hpow4).trans_eq (by rw [ENNReal.ofReal_mul hK_nn, hofReal])
  have haem_real : AEMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖u1Expr P₀ p.1 (probFlow P₀ τ₀ p.1 p.2)‖ ^ 4)
      ((volume.restrict (Set.Ioc τ₁ τ₀)).prod μ) :=
    aemeasurable_caratheodory_Ioc μ hτ₁_lt
      (fun x ↦ ((continuousOn_u1Flow P₀ hτ₀ x).mono hsub).norm.pow 4)
      (fun r hr ↦ (((continuous_u1Expr P₀ (hsub hr)).comp
        (contDiff_probFlow P₀ hτ₀ (hsub hr)).continuous).norm.pow 4).measurable)
  have haem : AEMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖u1Expr P₀ p.1 (probFlow P₀ τ₀ p.1 p.2)‖ ^ 4))
      ((volume.restrict (Set.Ioc τ₁ τ₀)).prod μ) :=
    ENNReal.measurable_ofReal.comp_aemeasurable haem_real
  have hswap : ∫⁻ x, (∫⁻ r in Set.Ioc τ₁ τ₀,
        ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4)) ∂μ =
      ∫⁻ r in Set.Ioc τ₁ τ₀, ∫⁻ x,
        ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) ∂μ :=
    (lintegral_lintegral_swap haem).symm
  set M : ℝ := 64 * Cm * ((d : ℝ) / τ₀) ^ 6 / (1 - τ₀) ^ 10
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hinner_bd : ∀ r ∈ Set.Ioc τ₁ τ₀,
      ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) ∂μ ≤ ENNReal.ofReal M := by
    intro r hr
    have hr_icc : r ∈ Set.Icc τ₁ τ₀ := Set.Ioc_subset_Icc_self hr
    have hr_ioo : r ∈ Set.Ioo 0 1 := hsub hr_icc
    have h1r : 0 < 1 - r := sub_pos.mpr hr_ioo.2
    have hpush : ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) ∂μ =
        ∫⁻ y, ENNReal.ofReal (‖u1Expr P₀ r y‖ ^ 4) ∂(tildeLaw P₀ r) := by
      rw [← tildeLaw_map_probFlow P₀ hτ₀ hr_ioo,
        lintegral_map (f := fun y ↦ ENNReal.ofReal (‖u1Expr P₀ r y‖ ^ 4))
          (ENNReal.measurable_ofReal.comp ((continuous_u1Expr P₀ hr_ioo).norm.fun_pow 4).measurable)
          (contDiff_probFlow P₀ hτ₀ hr_ioo).continuous.measurable]
    obtain ⟨hint_r, hbd_r⟩ := hmom P₀ hr_ioo hd
    rw [hpush, ← ofReal_integral_eq_lintegral_ofReal hint_r
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal (hbd_r.trans ?_)
    have hprod_ge := tau_mul_one_sub_le_of_mem_Icc hT hC₀ hC₁ hStep4 ht₁ hr_icc
    have hrpow_simp : (d : ℝ) ^ ((3 : ℝ) * (4 : ℕ) / 2) * r ^ (-(3 : ℝ) * (4 : ℕ) / 2) *
        (1 - r) ^ (-(5 : ℝ) * (4 : ℕ) / 2) =
        (d : ℝ) ^ 6 / ((1 - r) ^ 4 * (r * (1 - r)) ^ 6) := by
      rw [show (3 : ℝ) * (4 : ℕ) / 2 = (6 : ℕ) by norm_num, Real.rpow_natCast,
        show -(3 : ℝ) * (4 : ℕ) / 2 = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_ioo.1.le,
        Real.rpow_natCast,
        show -(5 : ℝ) * (4 : ℕ) / 2 = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le,
        Real.rpow_natCast]
      field_simp [hr_ioo.1.ne', h1r.ne']
    rw [hrpow_simp]
    have hden_ge : (1 - τ₀) ^ 4 * ((1 / 2) * (τ₀ * (1 - τ₀))) ^ 6 ≤
        (1 - r) ^ 4 * (r * (1 - r)) ^ 6 :=
      mul_le_mul (pow_le_pow_left₀ h1τ₀.le (by linarith [hr_icc.2]) 4)
        (pow_le_pow_left₀ (by positivity) hprod_ge 6) (by positivity) (by positivity)
    calc Cm * ((d : ℝ) ^ 6 / ((1 - r) ^ 4 * (r * (1 - r)) ^ 6))
        ≤ Cm * ((d : ℝ) ^ 6 / ((1 - τ₀) ^ 4 * ((1 / 2) * (τ₀ * (1 - τ₀))) ^ 6)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge) hCm_pos.le
      _ = M := by
          dsimp only [M]; field_simp [hτ₀.1.ne', h1τ₀.ne']; ring
  set B : ℝ := 1024 * Cm * (1 - a) ^ 4 * ((d : ℝ) / τ₀) ^ 6
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hlint_bd : ∫⁻ x, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t x‖ ^ 4) ∂μ ≤ ENNReal.ofReal B := by
    have h1 : ∫⁻ x, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t x‖ ^ 4) ∂μ ≤
        ENNReal.ofReal K * ∫⁻ r in Set.Ioc τ₁ τ₀,
          ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) ∂μ := by
      rw [← hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hpt
    have h2 : ∫⁻ r in Set.Ioc τ₁ τ₀,
          ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) ∂μ ≤
        ENNReal.ofReal (M * (τ₀ - τ₁)) := by
      calc ∫⁻ r in Set.Ioc τ₁ τ₀,
              ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ r (probFlow P₀ τ₀ r x)‖ ^ 4) ∂μ
          ≤ ∫⁻ _ in Set.Ioc τ₁ τ₀, ENNReal.ofReal M :=
            setLIntegral_mono' measurableSet_Ioc hinner_bd
        _ = ENNReal.ofReal M * volume (Set.Ioc τ₁ τ₀) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal (M * (τ₀ - τ₁)) := by
            rw [Real.volume_Ioc, ENNReal.ofReal_mul hM_nn]
    have hKM_eq : K * (M * (τ₀ - τ₁)) = B := by
      have hdiff_eq : τ₀ - τ₁ = 2 * (1 - τ₀) * (1 - a) := by
        rw [tau_sub_tauPrev_eq, show τ₀ = 1 - alphaBar T C₀ C₁ t from tau_def T C₀ C₁ t]; ring
      dsimp only [K, M, B]
      rw [show ((1 - τ₀) ^ 6 * (τ₀ - τ₁) ^ 3) * (64 * Cm * ((d : ℝ) / τ₀) ^ 6 /
            (1 - τ₀) ^ 10 * (τ₀ - τ₁)) =
          64 * Cm * ((τ₀ - τ₁) ^ 4 / (1 - τ₀) ^ 4) * ((d : ℝ) / τ₀) ^ 6 by
        field_simp [h1τ₀.ne'], hdiff_eq]
      field_simp [h1τ₀.ne']; ring
    exact h1.trans ((mul_le_mul_right h2 _).trans_eq (by
      rw [← ENNReal.ofReal_mul hK_nn, hKM_eq]))
  have hmeas_psi : AEStronglyMeasurable (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4) μ :=
    ((continuous_psiMap P₀ hτ₀ hτ₁).norm.pow 4).aestronglyMeasurable
  have hint_psi : Integrable (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4) μ := by
    refine ⟨hmeas_psi, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    exact lt_of_le_of_lt hlint_bd ENNReal.ofReal_lt_top
  refine ⟨hint_psi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
    hmeas_psi, show 1 - alphaBar T C₀ C₁ t = τ₀ from (tau_def T C₀ C₁ t).symm]
  exact ENNReal.toReal_le_of_le_ofReal hB_nn hlint_bd

/-- **Lemma `lem:outlier` (Part 2, `eq:psi-E-c-ub`)**: complement-event expectation bound on
`E_tᶜ` combining the fourth moment of `\Psi_t(X_t)` with the `T^{-20}` typical-set tail bound. -/
theorem integral_psiMap_compl_typicalSet_le :
    ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {C₀ C₁ C₂ C₃ C_R c_R : ℝ}, 1 ≤ d → 2 ≤ T → 1 ≤ C₀ → 8 * C₀ + 8 ≤ C₁ →
      C₁ * Real.log T / T ≤ 1 / 4 → MomentAssumption P₀ T C_R → 0 ≤ c_R →
      C_R + 20 ≤ 4 * c_R → 10 ≤ C₃ → 2 * c_R + 2 * C₃ + 30 ≤ C₂ →
      ∀ {t : ℕ}, 2 ≤ t → t ≤ T →
      let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
      Integrable (Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
        (1 - alpha T C₀ C₁ t) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3))
        (forwardLaw P₀ (alpha T C₀ C₁) t) ∧
      ∫ x, Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
        (1 - alpha T C₀ C₁ t) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
        C * (T : ℝ) ^ (-(10 : ℝ)) * (1 - alpha T C₀ C₁ t) ^ 2 *
          ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3 := by
  obtain ⟨C4, hC4_pos, h4_all⟩ := integral_psiMap_pow_four_le
  refine ⟨√(3 * C4) + 3, by positivity,
    fun {d T} P₀ _ {C₀ C₁ C₂ C₃ C_R c_R} hd hT hC₀ hC₁ hStep4 hMom hcR_nn hcR hC₃ hC₂
      {t} ht₁ ht₂ ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set μ := forwardLaw P₀ (alpha T C₀ C₁) t
  set E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  set a := alpha T C₀ C₁ t
  set τ₀ := 1 - alphaBar T C₀ C₁ t
  have hτ₀_pos : 0 < τ₀ := by
    rw [show τ₀ = tau T C₀ C₁ t from (tau_def T C₀ C₁ t).symm]
    exact tau_pos hT hC₀_pos hC₁ hStep t
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀_pos hC₁ hStep ht₂)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hτ₀_ioo : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτ₁_ioo : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tauPrev_pos hT hC₀_pos hC₁ hStep ht₁,
      ((tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂).trans
        (tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂)).trans hτ₀_ioo.2⟩
  obtain ⟨hint4, hbd4⟩ := h4_all P₀ hd hT hC₀_pos hC₁ hStep4 ht₁ ht₂
  have hEc : MeasurableSet Eᶜ := (measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).compl
  have hint2 : Integrable (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) μ := by
    refine ((integrable_const (1 : ℝ)).add hint4).mono'
      ((continuous_psiMap P₀ hτ₀_ioo hτ₁_ioo).norm.fun_pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [show ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 = (‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) ^ 2 by ring]
  set c_const : ℝ := (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τ₀) ^ 3
  have hint_ind1 : Integrable (Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2)) μ :=
    hint2.indicator hEc
  have hint_ind2 : Integrable (Eᶜ.indicator (fun _ ↦ c_const)) μ :=
    (integrable_const c_const).indicator hEc
  have hsplit : Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 + c_const) =
      fun x ↦ Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) x +
        Eᶜ.indicator (fun _ ↦ c_const) x := by
    funext x; by_cases hx : x ∈ Eᶜ <;> simp [hx]
  refine ⟨by rw [hsplit]; exact hint_ind1.add hint_ind2, ?_⟩
  rw [hsplit, integral_add hint_ind1 hint_ind2]
  have hprob : μ.real Eᶜ ≤ 3 * (T : ℝ) ^ (-(20 : ℝ)) :=
    forwardLaw_not_mem_typicalSet_le P₀ hd hT hC₀ hC₁ hStep hMom hcR_nn hcR hC₃ hC₂
      (by omega) ht₂
  set A : ℝ := C4 * (1 - a) ^ 4 * ((d : ℝ) / τ₀) ^ 6
  set P : ℝ := 3 * (T : ℝ) ^ (-(20 : ℝ))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  set lam : ℝ := √(A / P)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hA_pos hP_pos)
  have hterm1 : ∫ x, Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) x ∂μ ≤
      √(3 * C4) * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3 := by
    have hpt_cs : ∀ x, Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) x ≤
        (2 * lam)⁻¹ * ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 +
        (lam / 2) * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ Eᶜ
      · simp only [Set.indicator_of_mem hx, mul_one]
        have h4eq : ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 = (‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) ^ 2 := by ring
        rw [h4eq]
        have hmul : 2 * lam * ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 ≤
            (‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) ^ 2 + lam ^ 2 := by
          nlinarith [sq_nonneg (‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 - lam)]
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * lam)
        have h1 : (2 * lam * ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) / (2 * lam) =
            ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 := by field_simp [hlam_pos.ne']
        have h2 : ((‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) ^ 2 + lam ^ 2) / (2 * lam) =
            (2 * lam)⁻¹ * (‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) ^ 2 + lam / 2 := by
          field_simp [hlam_pos.ne']
        linarith
      · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero]
        positivity
    have hint_rhs : Integrable (fun x ↦ (2 * lam)⁻¹ * ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 +
        (lam / 2) * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
      (hint4.const_mul _).add (((integrable_const (1 : ℝ)).indicator hEc).const_mul _)
    have hmono := integral_mono hint_ind1 hint_rhs hpt_cs
    rw [integral_add (hint4.const_mul _) (((integrable_const (1 : ℝ)).indicator hEc).const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator_const _ hEc, smul_eq_mul,
      mul_one] at hmono
    have hbd_AP : (2 * lam)⁻¹ * A + (lam / 2) * P = √(A * P) := by
      have hlam_sq : lam ^ 2 = A / P := Real.sq_sqrt (div_nonneg hA_pos.le hP_pos.le)
      have hlamP : lam * P = √(A * P) := by
        dsimp only [lam]
        rw [Real.sqrt_div hA_pos.le, Real.sqrt_mul hA_pos.le]
        have hsp : 0 < √P := Real.sqrt_pos.mpr hP_pos
        field_simp [hsp.ne']; rw [Real.sq_sqrt hP_pos.le]
      calc (2 * lam)⁻¹ * A + (lam / 2) * P
          = (A + lam ^ 2 * P) / (2 * lam) := by field_simp [hlam_pos.ne']
        _ = (A + (A / P) * P) / (2 * lam) := by rw [hlam_sq]
        _ = (2 * A) / (2 * lam) := by rw [div_mul_cancel₀ _ hP_pos.ne']; ring
        _ = (lam ^ 2 * P) / lam := by
            rw [hlam_sq, div_mul_cancel₀ _ hP_pos.ne']; field_simp [hlam_pos.ne']
        _ = lam * P := by field_simp [hlam_pos.ne']
        _ = √(A * P) := hlamP
    have hsqrt_AP : √(A * P) =
        √(3 * C4) * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3 := by
      have hsq : (√(3 * C4) * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3) ^ 2 =
          A * P := by
        have hT20 : ((T : ℝ) ^ (-(10 : ℝ))) ^ 2 = (T : ℝ) ^ (-(20 : ℝ)) := by
          rw [← Real.rpow_natCast ((T : ℝ) ^ (-(10 : ℝ))) 2, ← Real.rpow_mul hT_pos.le]
          norm_num
        dsimp only [A, P]
        calc (√(3 * C4) * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3) ^ 2
            = (√(3 * C4)) ^ 2 * ((T : ℝ) ^ (-(10 : ℝ))) ^ 2 * (1 - a) ^ 4 *
                ((d : ℝ) / τ₀) ^ 6 := by ring
          _ = (3 * C4) * (T : ℝ) ^ (-(20 : ℝ)) * (1 - a) ^ 4 * ((d : ℝ) / τ₀) ^ 6 := by
              rw [Real.sq_sqrt (by positivity), hT20]
          _ = C4 * (1 - a) ^ 4 * ((d : ℝ) / τ₀) ^ 6 * (3 * (T : ℝ) ^ (-(20 : ℝ))) := by ring
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hbd4 (by positivity : 0 ≤ (2 * lam)⁻¹))
      (mul_le_mul_of_nonneg_left hprob (by positivity : 0 ≤ lam / 2))
    exact hmono.trans (hcomb.trans_eq (hbd_AP.trans hsqrt_AP))
  have hterm2 : ∫ x, Eᶜ.indicator (fun _ ↦ c_const) x ∂μ ≤
      3 * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3 := by
    rw [integral_indicator_const _ hEc, smul_eq_mul]
    have hlog_le : Real.log T ≤ (T : ℝ) := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
    have hlog3_le : Real.log T ^ 3 ≤ (T : ℝ) ^ (10 : ℝ) := by
      calc Real.log T ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_le 3
        _ = (T : ℝ) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
        _ ≤ (T : ℝ) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    have hT_rpow : (T : ℝ) ^ (-(20 : ℝ)) * Real.log T ^ 3 ≤ (T : ℝ) ^ (-(10 : ℝ)) := by
      calc (T : ℝ) ^ (-(20 : ℝ)) * Real.log T ^ 3
          ≤ (T : ℝ) ^ (-(20 : ℝ)) * (T : ℝ) ^ (10 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog3_le (Real.rpow_nonneg hT_pos.le _)
        _ = (T : ℝ) ^ (-(10 : ℝ)) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hc_eq : c_const = (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3 * Real.log T ^ 3 := by
      dsimp only [c_const]; ring
    have hc_nn : 0 ≤ c_const := by dsimp only [c_const]; positivity
    calc μ.real Eᶜ * c_const
        ≤ (3 * (T : ℝ) ^ (-(20 : ℝ))) * c_const := mul_le_mul_of_nonneg_right hprob hc_nn
      _ = 3 * ((T : ℝ) ^ (-(20 : ℝ)) * Real.log T ^ 3) * (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3 := by
          rw [hc_eq]; ring
      _ ≤ 3 * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 * ((d : ℝ) / τ₀) ^ 3 := by
          have h1 := mul_le_mul_of_nonneg_left hT_rpow (by norm_num : (0 : ℝ) ≤ 3)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

end OutlierBound

end

end Papers.arxiv_2410_23285
