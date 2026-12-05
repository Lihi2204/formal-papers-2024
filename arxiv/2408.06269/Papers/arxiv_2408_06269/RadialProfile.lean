module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.Setup
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Radial Likelihood Ratio Profile and Lambert W Inversion

This module formalizes the Lambert $W$ parameterization of the level sets $\{r : \ell(r) \ge \eta\}$
of the radial likelihood ratio $\ell(r)$ from Section 4.1 (`Preliminaries`) and Section 4.2
(`Operating Regime`) of Fahs, Abou-Faycal, and Issa (`arXiv:2408.06269v1`).

## Main declarations

* `Papers.«arxiv-2408.06269».argW`: Lambert $W$ argument
  $\mathrm{Arg}\mathcal{W}(n) = -e^{-1}(\eta/\eta_{\max})^{2/(n+1)}$.
* `Papers.«arxiv-2408.06269».rootR1Sq`, `Papers.«arxiv-2408.06269».rootR2Sq`: squared inner and
  outer intersection radii $r_1^2$ and $r_2^2$ via `Real.lambertW` and `Real.lambertWNeg`.
* `Papers.«arxiv-2408.06269».eta_le_radialLikelihoodRatio_iff`: exact equivalence between
  $\eta \le \ell(r)$ and $r_1^2 \le r^2 \le r_2^2$ for $0 < \eta \le \eta_{\max}$.
* Regime bounds, monotonicity, continuity, limits at $0^+$ and $\eta_{\max}$, and acceptance-set
  identities in `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

* `Arxiv.tex`:
  - Section 4.1 (`Preliminaries`), Eq. `\eqref{eq:eta0}` and properties of $\ell(r)$.
  - Section 4.2 (`\label{sec:or}`), Eq. `\eqref{eq:arglw}`, `\eqref{lw0}`, `\eqref{lw-1}`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2408_06269

/-! ### Lambert W argument and root functions -/

/-- Argument of the Lambert W branches: `ArgW(n) = -exp(-1) * (η / η_max)^(2 / (n + 1))`. -/
def argW (n : ℕ) (ξ η : ℝ) : ℝ :=
  -Real.exp (-1) * (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))

/-- Unfolding lemma for `argW`. -/
theorem argW_def (n : ℕ) (ξ : ℝ) :
    argW n ξ = fun η ↦ -Real.exp (-1) * (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by rfl

/-- Evaluation lemma for `argW`. -/
@[simp]
theorem argW_apply (n : ℕ) (ξ η : ℝ) :
    argW n ξ η = -Real.exp (-1) * (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by rfl

/-- Inner squared intersection radius `r₁² = -ξ² ((n + 1) / 2) W₀(argW) - 1`. -/
def rootR1Sq (n : ℕ) (ξ η : ℝ) : ℝ :=
  -ξ ^ 2 * (((n : ℝ) + 1) / 2) * Real.lambertW (argW n ξ η) - 1

/-- Unfolding lemma for `rootR1Sq`. -/
theorem rootR1Sq_def (n : ℕ) (ξ : ℝ) :
    rootR1Sq n ξ = fun η ↦ -ξ ^ 2 * (((n : ℝ) + 1) / 2) * Real.lambertW (argW n ξ η) - 1 := by
  rfl

/-- Evaluation lemma for `rootR1Sq`. -/
@[simp]
theorem rootR1Sq_apply (n : ℕ) (ξ η : ℝ) :
    rootR1Sq n ξ η = -ξ ^ 2 * (((n : ℝ) + 1) / 2) * Real.lambertW (argW n ξ η) - 1 := by rfl

/-- Outer squared intersection radius `r₂² = -ξ² ((n + 1) / 2) W₋₁(argW) - 1`. -/
def rootR2Sq (n : ℕ) (ξ η : ℝ) : ℝ :=
  -ξ ^ 2 * (((n : ℝ) + 1) / 2) * Real.lambertWNeg (argW n ξ η) - 1

/-- Unfolding lemma for `rootR2Sq`. -/
theorem rootR2Sq_def (n : ℕ) (ξ : ℝ) :
    rootR2Sq n ξ = fun η ↦
      -ξ ^ 2 * (((n : ℝ) + 1) / 2) * Real.lambertWNeg (argW n ξ η) - 1 := by rfl

/-- Evaluation lemma for `rootR2Sq`. -/
@[simp]
theorem rootR2Sq_apply (n : ℕ) (ξ η : ℝ) :
    rootR2Sq n ξ η = -ξ ^ 2 * (((n : ℝ) + 1) / 2) * Real.lambertWNeg (argW n ξ η) - 1 := by rfl

/-! ### Basic properties of `argW` -/

/-- Value of `argW` at `η_max`. -/
theorem argW_etaMax (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    argW n ξ (etaMax n ξ) = -Real.exp (-1) := by
  have hm : etaMax n ξ ≠ 0 := (etaMax_pos n hξ).ne'
  rw [argW_apply, div_self hm, Real.one_rpow, mul_one]

/-- Algebraic form of `argW` in terms of `η₀`. -/
theorem argW_eq_etaZero (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 ≤ η) :
    argW n ξ η = -(η / etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) *
      Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) * (2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
  have h0 : 0 < etaZero n ξ := etaZero_pos n hξ
  have hbase : 0 ≤ ((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1) := by positivity
  rw [argW_apply, etaMax_apply]
  have hdiv : η / (Real.exp (1 / ξ ^ 2) *
      (((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1)) ^ (((n : ℝ) + 1) / 2) * etaZero n ξ) =
      (η / etaZero n ξ) * (Real.exp (1 / ξ ^ 2) *
        (((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1)) ^ (((n : ℝ) + 1) / 2))⁻¹ := by
    have ha : Real.exp (1 / ξ ^ 2) ≠ 0 := Real.exp_ne_zero _
    have hb : (((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1)) ^ (((n : ℝ) + 1) / 2) ≠ 0 := by
      positivity
    field_simp [h0.ne', ha, hb]
  rw [hdiv, Real.mul_rpow (div_nonneg hη h0.le) (inv_nonneg.mpr (by positivity))]
  have h1 : (Real.exp (1 / ξ ^ 2))⁻¹ ^ ((2 : ℝ) / ((n : ℝ) + 1)) =
      Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
    rw [← Real.exp_neg, ← Real.exp_mul]
    congr 1
    field_simp [hξ.ne']
  have h2 : (((((n : ℝ) + 1) / 2 * ξ ^ 2 * Real.exp (-1)) ^ (((n : ℝ) + 1) / 2))⁻¹) ^
      ((2 : ℝ) / ((n : ℝ) + 1)) =
      Real.exp 1 * (2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
    rw [← Real.rpow_neg hbase, ← Real.rpow_mul hbase]
    have hexp : -(((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = -1 := by field_simp
    rw [hexp, Real.rpow_neg_one, mul_inv, mul_inv, ← Real.exp_neg, neg_neg]
    field_simp [hξ.ne']
  rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr (Real.exp_nonneg _)) (inv_nonneg.mpr (by positivity)),
    h1, h2]
  have he : -Real.exp (-1) * Real.exp 1 = -1 := by
    rw [neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    -Real.exp (-1) * ((η / etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) *
        (Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) *
          (Real.exp 1 * (2 / (((n : ℝ) + 1) * ξ ^ 2)))))
      = (η / etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) *
          Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) * (2 / (((n : ℝ) + 1) * ξ ^ 2)) *
          (-Real.exp (-1) * Real.exp 1) := by ring
    _ = -(η / etaZero n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) *
          Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) * (2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
      rw [he]
      ring

/-- Value of `argW` at `η₀ = ℓ(0)`. -/
theorem argW_etaZero (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    argW n ξ (etaZero n ξ) =
      -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * Real.exp (-(2 / (((n : ℝ) + 1) * ξ ^ 2))) := by
  have h0 : 0 < etaZero n ξ := etaZero_pos n hξ
  rw [argW_eq_etaZero n hξ h0.le, div_self h0.ne', Real.one_rpow]
  ring_nf

/-- Negativity of `argW` when `0 < η`. -/
theorem argW_neg (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) : argW n ξ η < 0 := by
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  have hp : 0 < (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by positivity
  rw [argW_apply]
  nlinarith [Real.exp_pos (-1)]

/-- `argW n ξ η` lies in `[-exp(-1), 0)` when `0 < η ≤ η_max`. -/
theorem neg_exp_neg_one_le_argW (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η ≤ etaMax n ξ) : -Real.exp (-1) ≤ argW n ξ η := by
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  have hr : (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hη₀.le hm.le) ((div_le_one hm).mpr hη) (by positivity)
  rw [argW_apply]
  nlinarith [Real.exp_pos (-1)]

/-- `argW n ξ η` lies strictly above `-exp(-1)` when `0 < η < η_max`. -/
theorem neg_exp_neg_one_lt_argW (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η < etaMax n ξ) : -Real.exp (-1) < argW n ξ η := by
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  have hr : (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) < 1 :=
    Real.rpow_lt_one (div_nonneg hη₀.le hm.le) ((div_lt_one hm).mpr hη) (by positivity)
  rw [argW_apply]
  nlinarith [Real.exp_pos (-1)]

/-- `argW n ξ η < -exp(-1)` when `η > η_max`. -/
theorem argW_lt_neg_exp_neg_one (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : etaMax n ξ < η) :
    argW n ξ η < -Real.exp (-1) := by
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  have hr : 1 < (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
    Real.one_lt_rpow ((one_lt_div hm).mpr hη) (by positivity)
  rw [argW_apply]
  nlinarith [Real.exp_pos (-1)]

/-- `argW n ξ` is strictly antitone on `[0, ∞)` (assuming `0 < ξ`). -/
theorem strictAntiOn_argW (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    StrictAntiOn (argW n ξ) (Ici 0) := by
  intro a ha b hb hab
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  have hr : (a / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) <
      (b / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
    Real.rpow_lt_rpow (div_nonneg ha hm.le) (div_lt_div_of_pos_right hab hm) (by positivity)
  rw [argW_apply, argW_apply]
  nlinarith [Real.exp_pos (-1)]

/-- Continuity of `argW n ξ` on `[0, ∞)`. -/
theorem continuousOn_argW (n : ℕ) (ξ : ℝ) : ContinuousOn (argW n ξ) (Ici 0) := by
  have hc : ContinuousOn (fun η : ℝ ↦ (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) (Ici 0) := by
    refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (by positivity)
    exact continuousOn_id.div_const _
  rw [argW_def]
  exact continuousOn_const.mul hc

/-- As `η → 0⁺`, `argW n ξ η → 0` through negative values. -/
theorem tendsto_argW_nhdsGT_zero (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (argW n ξ) (𝓝[>] 0) (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h0 : argW n ξ 0 = 0 := by
      rw [argW_apply, zero_div, Real.zero_rpow (by positivity), mul_zero]
    have hc : ContinuousWithinAt (argW n ξ) (Ici 0) 0 := (continuousOn_argW n ξ) 0 le_rfl
    have ht : Tendsto (argW n ξ) (𝓝[>] 0) (𝓝 (argW n ξ 0)) :=
      (hc.mono Ioi_subset_Ici_self).tendsto
    rw [h0] at ht
    exact ht
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact argW_neg n hξ hη

/-! ### Exact equivalence between `η ≤ ℓ(r)` and `r₁² ≤ r² ≤ r₂²` -/

/-- Rescaled radial coordinate `w(r) = -(2 / ((n + 1) ξ²)) (1 + r²)`. -/
private def wCoord (n : ℕ) (ξ r : ℝ) : ℝ :=
  -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2)

private lemma wCoord_neg (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : wCoord n ξ r < 0 := by
  rw [wCoord]
  have h1 : 0 < (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) := by positivity
  linarith

private lemma wCoord_mul_exp (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    wCoord n ξ r * Real.exp (wCoord n ξ r) = argW n ξ (radialLikelihoodRatio n ξ r) := by
  have hℓ : 0 < radialLikelihoodRatio n ξ r := radialLikelihoodRatio_pos n hξ r
  rw [argW_eq_etaZero n hξ hℓ.le, radialLikelihoodRatio_apply, etaZero_apply]
  have h0ne : Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n) ≠ 0 := by
    rw [← etaZero_apply n ξ]
    exact (etaZero_pos n hξ).ne'
  have hdiv : Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n) *
      Real.exp (-r ^ 2 / ξ ^ 2) * (1 + r ^ 2) ^ (((n : ℝ) + 1) / 2) /
      (Real.sqrt Real.pi / (Real.Gamma (((n : ℝ) + 1) / 2) * ξ ^ n)) =
      Real.exp (-r ^ 2 / ξ ^ 2) * (1 + r ^ 2) ^ (((n : ℝ) + 1) / 2) := by
    field_simp [h0ne]
  rw [hdiv, Real.mul_rpow (Real.exp_nonneg _) (by positivity)]
  have hexp : Real.exp (-r ^ 2 / ξ ^ 2) ^ ((2 : ℝ) / ((n : ℝ) + 1)) =
      Real.exp (-2 * r ^ 2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hξ.ne']
  have hpow : ((1 + r ^ 2) ^ (((n : ℝ) + 1) / 2)) ^ ((2 : ℝ) / ((n : ℝ) + 1)) = 1 + r ^ 2 := by
    rw [← Real.rpow_mul (by positivity)]
    have hone : (((n : ℝ) + 1) / 2) * (2 / ((n : ℝ) + 1)) = 1 := by field_simp
    rw [hone, Real.rpow_one]
  rw [hexp, hpow, wCoord]
  have hexpsum : Real.exp (-(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2)) =
      Real.exp (-2 * r ^ 2 / (((n : ℝ) + 1) * ξ ^ 2)) *
        Real.exp (-2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hξ.ne']
    ring
  rw [hexpsum]
  ring

private lemma wCoord_le_iff_rootR1Sq_le (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r a : ℝ) :
    -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) ≤ a ↔
      -ξ ^ 2 * (((n : ℝ) + 1) / 2) * a - 1 ≤ r ^ 2 := by
  have hc : 0 < 2 / (((n : ℝ) + 1) * ξ ^ 2) := by positivity
  have hmul :
      -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) ≤ a ↔
        -(1 + r ^ 2) ≤ ξ ^ 2 * (((n : ℝ) + 1) / 2) * a := by
    constructor <;> intro h
    · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ξ ^ 2 * (((n : ℝ) + 1) / 2) by positivity),
        show (ξ ^ 2 * (((n : ℝ) + 1) / 2)) * (-(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2)) =
          -(1 + r ^ 2) by field_simp [hξ.ne']]
    · nlinarith [mul_le_mul_of_nonneg_left h hc.le,
        show (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (ξ ^ 2 * (((n : ℝ) + 1) / 2) * a) = a by
          field_simp [hξ.ne'],
        show (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (-(1 + r ^ 2)) =
          -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) by ring]
  rw [hmul]
  constructor <;> intro h <;> linarith

private lemma le_wCoord_iff_le_rootR2Sq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r a : ℝ) :
    a ≤ -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) ↔
      r ^ 2 ≤ -ξ ^ 2 * (((n : ℝ) + 1) / 2) * a - 1 := by
  have hc : 0 < 2 / (((n : ℝ) + 1) * ξ ^ 2) := by positivity
  have hmul :
      a ≤ -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) ↔
        ξ ^ 2 * (((n : ℝ) + 1) / 2) * a ≤ -(1 + r ^ 2) := by
    constructor <;> intro h
    · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ξ ^ 2 * (((n : ℝ) + 1) / 2) by positivity),
        show (ξ ^ 2 * (((n : ℝ) + 1) / 2)) * (-(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2)) =
          -(1 + r ^ 2) by field_simp [hξ.ne']]
    · nlinarith [mul_le_mul_of_nonneg_left h hc.le,
        show (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (ξ ^ 2 * (((n : ℝ) + 1) / 2) * a) = a by
          field_simp [hξ.ne'],
        show (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (-(1 + r ^ 2)) =
          -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) by ring]
  rw [hmul]
  constructor <;> intro h <;> linarith

private lemma wCoord_lt_iff_rootR1Sq_lt (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r a : ℝ) :
    -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) < a ↔
      -ξ ^ 2 * (((n : ℝ) + 1) / 2) * a - 1 < r ^ 2 := by
  have hc : 0 < 2 / (((n : ℝ) + 1) * ξ ^ 2) := by positivity
  have hd : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
  constructor <;> intro h
  · have h1 := mul_lt_mul_of_pos_left h hd
    have heq : ξ ^ 2 * (((n : ℝ) + 1) / 2) *
        (-(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2)) = -(1 + r ^ 2) := by
      field_simp [hξ.ne']
    rw [heq] at h1
    linarith
  · have h1 : -(1 + r ^ 2) < ξ ^ 2 * (((n : ℝ) + 1) / 2) * a := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hc
    have heq1 : (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (-(1 + r ^ 2)) =
        -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) := by ring
    have heq2 : (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (ξ ^ 2 * (((n : ℝ) + 1) / 2) * a) = a := by
      field_simp [hξ.ne']
    rw [heq1, heq2] at h2
    exact h2

private lemma lt_wCoord_iff_lt_rootR2Sq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r a : ℝ) :
    a < -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) ↔
      r ^ 2 < -ξ ^ 2 * (((n : ℝ) + 1) / 2) * a - 1 := by
  have hc : 0 < 2 / (((n : ℝ) + 1) * ξ ^ 2) := by positivity
  have hd : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
  constructor <;> intro h
  · have h1 := mul_lt_mul_of_pos_left h hd
    have heq : ξ ^ 2 * (((n : ℝ) + 1) / 2) *
        (-(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2)) = -(1 + r ^ 2) := by
      field_simp [hξ.ne']
    rw [heq] at h1
    linarith
  · have h1 : ξ ^ 2 * (((n : ℝ) + 1) / 2) * a < -(1 + r ^ 2) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hc
    have heq1 : (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (-(1 + r ^ 2)) =
        -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * (1 + r ^ 2) := by ring
    have heq2 : (2 / (((n : ℝ) + 1) * ξ ^ 2)) * (ξ ^ 2 * (((n : ℝ) + 1) / 2) * a) = a := by
      field_simp [hξ.ne']
    rw [heq1, heq2] at h2
    exact h2

/-- Global characterization of `w * exp w ≤ c` for `c ∈ [-exp (-1), 0)`. -/
private lemma mul_exp_le_iff_lambertWNeg_le_and_le_lambertW {c w : ℝ}
    (hc₁ : -Real.exp (-1) ≤ c) (hc₂ : c < 0) :
    w * Real.exp w ≤ c ↔ Real.lambertWNeg c ≤ w ∧ w ≤ Real.lambertW c := by
  have hcIco : c ∈ Ico (-Real.exp (-1)) 0 := ⟨hc₁, hc₂⟩
  have hcIci : c ∈ Ici (-Real.exp (-1)) := hc₁
  constructor
  · intro hw
    have hw_neg : w < 0 := by
      by_contra h
      push Not at h
      have h0 : 0 ≤ w * Real.exp w := mul_nonneg h (Real.exp_nonneg w)
      linarith
    have hwe_neg : w * Real.exp w < 0 := mul_neg_of_neg_of_pos hw_neg (Real.exp_pos w)
    have hweIco : w * Real.exp w ∈ Ico (-Real.exp (-1)) 0 :=
      ⟨Real.neg_exp_neg_one_le_mul_exp w, hwe_neg⟩
    rcases le_total w (-1) with hle | hge
    · refine ⟨?_, hle.trans (Real.lambertW_ge_neg_one hc₁)⟩
      have hanti := Real.lambertWNeg_antiOn hweIco hcIco hw
      rwa [Real.lambertWNeg_mul_exp_self hle] at hanti
    · refine ⟨(Real.lambertWNeg_le_neg_one hc₁ hc₂).trans hge, ?_⟩
      have hmono := Real.lambertW_monoOn (Real.neg_exp_neg_one_le_mul_exp w) hcIci hw
      rwa [Real.lambertW_mul_exp_self hge] at hmono
  · rintro ⟨h1, h2⟩
    rcases le_total w (-1) with hle | hge
    · by_contra hlt
      push Not at hlt
      have hw_neg : w < 0 := lt_of_le_of_lt hle (by norm_num)
      have hweIco : w * Real.exp w ∈ Ico (-Real.exp (-1)) 0 :=
        ⟨Real.neg_exp_neg_one_le_mul_exp w, mul_neg_of_neg_of_pos hw_neg (Real.exp_pos w)⟩
      have hs := Real.lambertWNeg_strictAntiOn hcIco hweIco hlt
      rw [Real.lambertWNeg_mul_exp_self hle] at hs
      linarith
    · by_contra hlt
      push Not at hlt
      have hs := Real.lambertW_strictMonoOn hcIci (Real.neg_exp_neg_one_le_mul_exp w) hlt
      rw [Real.lambertW_mul_exp_self hge] at hs
      linarith

/-- Strict characterization of `w * exp w < c` for `c ∈ (-exp (-1), 0)`. -/
private lemma mul_exp_lt_iff_lambertWNeg_lt_and_lt_lambertW {c w : ℝ}
    (hc₁ : -Real.exp (-1) < c) (hc₂ : c < 0) :
    w * Real.exp w < c ↔ Real.lambertWNeg c < w ∧ w < Real.lambertW c := by
  have hcIco : c ∈ Ico (-Real.exp (-1)) 0 := ⟨hc₁.le, hc₂⟩
  have hcIci : c ∈ Ici (-Real.exp (-1)) := hc₁.le
  constructor
  · intro hw
    have hw_neg : w < 0 := by
      by_contra h
      push Not at h
      have h0 : 0 ≤ w * Real.exp w := mul_nonneg h (Real.exp_nonneg w)
      linarith
    have hwe_neg : w * Real.exp w < 0 := mul_neg_of_neg_of_pos hw_neg (Real.exp_pos w)
    have hweIco : w * Real.exp w ∈ Ico (-Real.exp (-1)) 0 :=
      ⟨Real.neg_exp_neg_one_le_mul_exp w, hwe_neg⟩
    rcases le_total w (-1) with hle | hge
    · refine ⟨?_, hle.trans_lt (Real.lambertW_neg_one_lt hc₁)⟩
      have hanti := Real.lambertWNeg_strictAntiOn hweIco hcIco hw
      rwa [Real.lambertWNeg_mul_exp_self hle] at hanti
    · refine ⟨(Real.lambertWNeg_lt_neg_one hc₁ hc₂).trans_le hge, ?_⟩
      have hmono := Real.lambertW_strictMonoOn (Real.neg_exp_neg_one_le_mul_exp w) hcIci hw
      rwa [Real.lambertW_mul_exp_self hge] at hmono
  · rintro ⟨h1, h2⟩
    rcases le_total w (-1) with hle | hge
    · by_contra hge_c
      push Not at hge_c
      have hw_neg : w < 0 := lt_of_le_of_lt hle (by norm_num)
      have hweIco : w * Real.exp w ∈ Ico (-Real.exp (-1)) 0 :=
        ⟨Real.neg_exp_neg_one_le_mul_exp w, mul_neg_of_neg_of_pos hw_neg (Real.exp_pos w)⟩
      have hs := Real.lambertWNeg_antiOn hcIco hweIco hge_c
      rw [Real.lambertWNeg_mul_exp_self hle] at hs
      linarith
    · by_contra hge_c
      push Not at hge_c
      have hs := Real.lambertW_monoOn hcIci (Real.neg_exp_neg_one_le_mul_exp w) hge_c
      rw [Real.lambertW_mul_exp_self hge] at hs
      linarith

/-- Upper bound `ℓ(r) ≤ η_max` for all `r : ℝ` and `ξ > 0`. -/
theorem radialLikelihoodRatio_le_etaMax (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    radialLikelihoodRatio n ξ r ≤ etaMax n ξ := by
  by_contra hlt
  push Not at hlt
  have hanti := strictAntiOn_argW n hξ (etaMax_pos n hξ).le
    (radialLikelihoodRatio_pos n hξ r).le hlt
  rw [argW_etaMax n hξ, ← wCoord_mul_exp n hξ r] at hanti
  linarith [Real.neg_exp_neg_one_le_mul_exp (wCoord n ξ r)]

/-- Strict bound `ℓ(r) < η` when `η > η_max`. -/
theorem radialLikelihoodRatio_lt_of_etaMax_lt (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ)
    (hη : etaMax n ξ < η) (r : ℝ) :
    radialLikelihoodRatio n ξ r < η :=
  lt_of_le_of_lt (radialLikelihoodRatio_le_etaMax n hξ r) hη

/-- Exact characterization `η ≤ ℓ(r) ↔ r₁² ≤ r² ≤ r₂²` for `0 < η ≤ η_max`. -/
theorem eta_le_radialLikelihoodRatio_iff (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η ≤ etaMax n ξ) (r : ℝ) :
    η ≤ radialLikelihoodRatio n ξ r ↔ rootR1Sq n ξ η ≤ r ^ 2 ∧ r ^ 2 ≤ rootR2Sq n ξ η := by
  have hℓ : 0 < radialLikelihoodRatio n ξ r := radialLikelihoodRatio_pos n hξ r
  have hanti : argW n ξ (radialLikelihoodRatio n ξ r) ≤ argW n ξ η ↔
      η ≤ radialLikelihoodRatio n ξ r := by
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      exact absurd h (not_le_of_gt (strictAntiOn_argW n hξ hℓ.le hη₀.le hlt))
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · exact (strictAntiOn_argW n hξ hη₀.le hℓ.le hlt).le
  rw [← hanti, ← wCoord_mul_exp n hξ r,
    mul_exp_le_iff_lambertWNeg_le_and_le_lambertW (neg_exp_neg_one_le_argW n hξ hη₀ hη)
      (argW_neg n hξ hη₀), and_comm]
  exact and_congr (wCoord_le_iff_rootR1Sq_le n hξ r _) (le_wCoord_iff_le_rootR2Sq n hξ r _)

/-- Strict characterization `η < ℓ(r) ↔ r₁² < r² < r₂²` for `0 < η < η_max`. -/
theorem eta_lt_radialLikelihoodRatio_iff (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η < etaMax n ξ) (r : ℝ) :
    η < radialLikelihoodRatio n ξ r ↔ rootR1Sq n ξ η < r ^ 2 ∧ r ^ 2 < rootR2Sq n ξ η := by
  have hℓ : 0 < radialLikelihoodRatio n ξ r := radialLikelihoodRatio_pos n hξ r
  have hanti : argW n ξ (radialLikelihoodRatio n ξ r) < argW n ξ η ↔
      η < radialLikelihoodRatio n ξ r := by
    constructor
    · intro h
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at h; exact lt_irrefl _ h
      · exact absurd h (not_lt_of_gt (strictAntiOn_argW n hξ hℓ.le hη₀.le hlt))
    · intro h
      exact strictAntiOn_argW n hξ hη₀.le hℓ.le h
  rw [← hanti, ← wCoord_mul_exp n hξ r,
    mul_exp_lt_iff_lambertWNeg_lt_and_lt_lambertW (neg_exp_neg_one_lt_argW n hξ hη₀ hη)
      (argW_neg n hξ hη₀), and_comm]
  exact and_congr (wCoord_lt_iff_rootR1Sq_lt n hξ r _) (lt_wCoord_iff_lt_rootR2Sq n hξ r _)

/-! ### Ordering, bounds, monotonicity, and continuity of `r₁²` and `r₂²` -/

/-- `r₁²` and `r₂²` both equal `r_max² = ξ²(n+1)/2 - 1` at `η = η_max`. -/
theorem rootR1Sq_etaMax (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    rootR1Sq n ξ (etaMax n ξ) = ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1 := by
  rw [rootR1Sq_apply, argW_etaMax n hξ, Real.lambertW_neg_exp_neg_one]
  ring

/-- `r₂²` equals `ξ²(n+1)/2 - 1` at `η = η_max`. -/
theorem rootR2Sq_etaMax (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    rootR2Sq n ξ (etaMax n ξ) = ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1 := by
  rw [rootR2Sq_apply, argW_etaMax n hξ, Real.lambertWNeg_neg_exp_neg_one]
  ring

/-- Ordering `r₁² ≤ r₂²` for `0 < η ≤ η_max`. -/
theorem rootR1Sq_le_rootR2Sq (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η ≤ etaMax n ξ) : rootR1Sq n ξ η ≤ rootR2Sq n ξ η := by
  have h1 : Real.lambertWNeg (argW n ξ η) ≤ -1 :=
    Real.lambertWNeg_le_neg_one (neg_exp_neg_one_le_argW n hξ hη₀ hη) (argW_neg n hξ hη₀)
  have h2 : -1 ≤ Real.lambertW (argW n ξ η) :=
    Real.lambertW_ge_neg_one (neg_exp_neg_one_le_argW n hξ hη₀ hη)
  rw [rootR1Sq_apply, rootR2Sq_apply]
  nlinarith [show 0 ≤ ξ ^ 2 * (((n : ℝ) + 1) / 2) by positivity]

/-- Strict ordering `r₁² < r_max² < r₂²` for `0 < η < η_max`. -/
theorem rootR1Sq_lt_rMaxSq (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η < etaMax n ξ) : rootR1Sq n ξ η < ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1 := by
  have hW : -1 < Real.lambertW (argW n ξ η) :=
    Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_argW n hξ hη₀ hη)
  rw [rootR1Sq_apply]
  have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
  nlinarith

/-- Strict lower bound `r_max² < r₂²` for `0 < η < η_max`. -/
theorem rMaxSq_lt_rootR2Sq (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η < etaMax n ξ) : ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1 < rootR2Sq n ξ η := by
  have hW : Real.lambertWNeg (argW n ξ η) < -1 :=
    Real.lambertWNeg_lt_neg_one (neg_exp_neg_one_lt_argW n hξ hη₀ hη) (argW_neg n hξ hη₀)
  rw [rootR2Sq_apply]
  have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
  nlinarith

/-- Value `r₁²(η₀) = 0` when `2 ≤ ξ²(n + 1)`. -/
theorem rootR1Sq_etaZero (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (hn : 2 ≤ ξ ^ 2 * ((n : ℝ) + 1)) : rootR1Sq n ξ (etaZero n ξ) = 0 := by
  have hw0 : -1 ≤ -(2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
    have hdiv : 2 / (((n : ℝ) + 1) * ξ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  rw [rootR1Sq_apply, argW_etaZero n hξ, Real.lambertW_mul_exp_self hw0]
  field_simp [hξ.ne']
  ring

/-- `0 ≤ r₁²` when `2 ≤ ξ²(n + 1)` and `η₀ ≤ η ≤ η_max`. -/
theorem rootR1Sq_nonneg_of_etaZero_le (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ)
    (hn : 2 ≤ ξ ^ 2 * ((n : ℝ) + 1)) (h0 : etaZero n ξ ≤ η) (hη : η ≤ etaMax n ξ) :
    0 ≤ rootR1Sq n ξ η := by
  have hmono := strictAntiOn_argW n hξ
  have harg : argW n ξ η ≤ argW n ξ (etaZero n ξ) := by
    rcases eq_or_lt_of_le h0 with heq | hlt
    · rw [heq]
    · exact (hmono (etaZero_pos n hξ).le (lt_of_lt_of_le (etaZero_pos n hξ) h0).le hlt).le
  have hw : Real.lambertW (argW n ξ η) ≤ Real.lambertW (argW n ξ (etaZero n ξ)) :=
    Real.lambertW_monoOn
      (neg_exp_neg_one_le_argW n hξ (lt_of_lt_of_le (etaZero_pos n hξ) h0) hη)
      (by rw [argW_etaZero n hξ]; exact Real.neg_exp_neg_one_le_mul_exp _) harg
  have hr : rootR1Sq n ξ (etaZero n ξ) ≤ rootR1Sq n ξ η := by
    rw [rootR1Sq_apply, rootR1Sq_apply]
    nlinarith [show 0 ≤ ξ ^ 2 * (((n : ℝ) + 1) / 2) by positivity]
  rwa [rootR1Sq_etaZero n hξ hn] at hr

/-- `0 < r₁²` when `2 ≤ ξ²(n + 1)` and `η₀ < η ≤ η_max`. -/
theorem rootR1Sq_pos_of_etaZero_lt (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ)
    (hn : 2 ≤ ξ ^ 2 * ((n : ℝ) + 1)) (h0 : etaZero n ξ < η) (hη : η ≤ etaMax n ξ) :
    0 < rootR1Sq n ξ η := by
  have harg : argW n ξ η < argW n ξ (etaZero n ξ) :=
    strictAntiOn_argW n hξ (etaZero_pos n hξ).le (lt_trans (etaZero_pos n hξ) h0).le h0
  have hw : Real.lambertW (argW n ξ η) < Real.lambertW (argW n ξ (etaZero n ξ)) :=
    Real.lambertW_strictMonoOn
      (neg_exp_neg_one_le_argW n hξ (lt_trans (etaZero_pos n hξ) h0) hη)
      (by rw [argW_etaZero n hξ]; exact Real.neg_exp_neg_one_le_mul_exp _) harg
  have hr : rootR1Sq n ξ (etaZero n ξ) < rootR1Sq n ξ η := by
    rw [rootR1Sq_apply, rootR1Sq_apply]
    nlinarith [show 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) by positivity]
  rwa [rootR1Sq_etaZero n hξ hn] at hr

/-- `r₁² ≤ 0` when `0 < η ≤ η₀` (and `η ≤ η_max`). -/
theorem rootR1Sq_nonpos_of_le_etaZero (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (h0 : η ≤ etaZero n ξ) : rootR1Sq n ξ η ≤ 0 := by
  by_cases hn : 2 ≤ ξ ^ 2 * ((n : ℝ) + 1)
  · have harg : argW n ξ (etaZero n ξ) ≤ argW n ξ η := by
      rcases eq_or_lt_of_le h0 with heq | hlt
      · rw [heq]
      · exact (strictAntiOn_argW n hξ hη₀.le (etaZero_pos n hξ).le hlt).le
    have hw : Real.lambertW (argW n ξ (etaZero n ξ)) ≤ Real.lambertW (argW n ξ η) :=
      Real.lambertW_monoOn
        (by rw [argW_etaZero n hξ]; exact Real.neg_exp_neg_one_le_mul_exp _)
        (by
          have harg0 := argW_etaZero n hξ
          exact (Real.neg_exp_neg_one_le_mul_exp _).trans (harg0 ▸ harg)) harg
    have hr : rootR1Sq n ξ η ≤ rootR1Sq n ξ (etaZero n ξ) := by
      rw [rootR1Sq_apply, rootR1Sq_apply]
      nlinarith [show 0 ≤ ξ ^ 2 * (((n : ℝ) + 1) / 2) by positivity]
    rwa [rootR1Sq_etaZero n hξ hn] at hr
  · push Not at hn
    have hhm : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) < -1 := by
      rw [neg_lt_neg_iff, one_lt_div (by positivity)]
      linarith
    have hηm : η ≤ etaMax n ξ := by
      calc
        η ≤ etaZero n ξ := h0
        _ = radialLikelihoodRatio n ξ 0 := (radialLikelihoodRatio_zero n ξ).symm
        _ ≤ etaMax n ξ := radialLikelihoodRatio_le_etaMax n hξ 0
    have hw : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) ≤ Real.lambertW (argW n ξ η) :=
      hhm.le.trans (Real.lambertW_ge_neg_one (neg_exp_neg_one_le_argW n hξ hη₀ hηm))
    rw [rootR1Sq_apply]
    have h1 : ξ ^ 2 * (((n : ℝ) + 1) / 2) * (-(2 / (((n : ℝ) + 1) * ξ ^ 2))) = -1 := by
      field_simp [hξ.ne']
    nlinarith [show 0 ≤ ξ ^ 2 * (((n : ℝ) + 1) / 2) by positivity]

/-- `0 < r₂²` when `0 < η < η₀`. -/
theorem rootR2Sq_pos_of_lt_etaZero (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (h0 : η < etaZero n ξ) : 0 < rootR2Sq n ξ η := by
  have hηm : η < etaMax n ξ := by
    calc
      η < etaZero n ξ := h0
      _ = radialLikelihoodRatio n ξ 0 := (radialLikelihoodRatio_zero n ξ).symm
      _ ≤ etaMax n ξ := radialLikelihoodRatio_le_etaMax n hξ 0
  have harg : argW n ξ (etaZero n ξ) < argW n ξ η :=
    strictAntiOn_argW n hξ hη₀.le (etaZero_pos n hξ).le h0
  rw [argW_etaZero n hξ] at harg
  have hlt : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) * Real.exp (-(2 / (((n : ℝ) + 1) * ξ ^ 2))) <
      argW n ξ η := harg
  by_cases hn : 2 ≤ ξ ^ 2 * ((n : ℝ) + 1)
  · have h2 : Real.lambertWNeg (argW n ξ η) < -1 :=
      Real.lambertWNeg_lt_neg_one (neg_exp_neg_one_lt_argW n hξ hη₀ hηm) (argW_neg n hξ hη₀)
    have hr : ξ ^ 2 * ((n : ℝ) + 1) / 2 - 1 < rootR2Sq n ξ η :=
      rMaxSq_lt_rootR2Sq n hξ hη₀ hηm
    nlinarith
  · push Not at hn
    have hhm : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) ≤ -1 := by
      rw [neg_le_neg_iff, one_le_div (by positivity)]
      linarith
    have haIco : argW n ξ η ∈ Ico (-Real.exp (-1)) 0 :=
      ⟨neg_exp_neg_one_le_argW n hξ hη₀ hηm.le, argW_neg n hξ hη₀⟩
    have h0Ico : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) *
        Real.exp (-(2 / (((n : ℝ) + 1) * ξ ^ 2))) ∈ Ico (-Real.exp (-1)) 0 :=
      ⟨Real.neg_exp_neg_one_le_mul_exp _,
        mul_neg_of_neg_of_pos (hhm.trans_lt (by norm_num)) (Real.exp_pos _)⟩
    have hs := Real.lambertWNeg_strictAntiOn h0Ico haIco hlt
    rw [Real.lambertWNeg_mul_exp_self hhm] at hs
    rw [rootR2Sq_apply]
    have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
    have heq : -ξ ^ 2 * (((n : ℝ) + 1) / 2) * (-(2 / (((n : ℝ) + 1) * ξ ^ 2))) - 1 = 0 := by
      field_simp [hξ.ne']
      ring
    nlinarith

/-- In the degenerate case `ξ² (n + 1) ≤ 2`, `ℓ(r) ≤ η₀` everywhere. -/
theorem radialLikelihoodRatio_le_etaZero_of_small_dim (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (hn : ξ ^ 2 * ((n : ℝ) + 1) ≤ 2) (r : ℝ) :
    radialLikelihoodRatio n ξ r ≤ etaZero n ξ := by
  have hw₀ : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) ≤ -1 := by
    rw [neg_le_neg_iff, one_le_div (by positivity)]
    linarith
  have hwr : wCoord n ξ r ≤ -(2 / (((n : ℝ) + 1) * ξ ^ 2)) := by
    rw [wCoord]
    have hc : 0 < 2 / (((n : ℝ) + 1) * ξ ^ 2) := by positivity
    nlinarith [sq_nonneg r]
  have hw1 : wCoord n ξ r ≤ -1 := hwr.trans hw₀
  have h0Ico : wCoord n ξ r * Real.exp (wCoord n ξ r) ∈ Ico (-Real.exp (-1)) 0 :=
    ⟨Real.neg_exp_neg_one_le_mul_exp _,
      mul_neg_of_neg_of_pos (wCoord_neg n hξ r) (Real.exp_pos _)⟩
  have h1Ico : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) *
      Real.exp (-(2 / (((n : ℝ) + 1) * ξ ^ 2))) ∈ Ico (-Real.exp (-1)) 0 :=
    ⟨Real.neg_exp_neg_one_le_mul_exp _,
      mul_neg_of_neg_of_pos (hw₀.trans_lt (by norm_num)) (Real.exp_pos _)⟩
  by_contra hlt
  push Not at hlt
  have harg := strictAntiOn_argW n hξ (etaZero_pos n hξ).le
    (radialLikelihoodRatio_pos n hξ r).le hlt
  rw [← wCoord_mul_exp n hξ r, argW_etaZero n hξ] at harg
  have hW := Real.lambertWNeg_strictAntiOn h0Ico h1Ico harg
  rw [Real.lambertWNeg_mul_exp_self hw1, Real.lambertWNeg_mul_exp_self hw₀] at hW
  linarith

/-- Strict monotonicity of `rootR1Sq n ξ` on `(0, η_max]`. -/
theorem strictMonoOn_rootR1Sq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    StrictMonoOn (rootR1Sq n ξ) (Ioc 0 (etaMax n ξ)) := by
  intro a ha b hb hab
  have haIci : argW n ξ a ∈ Ici (-Real.exp (-1)) := neg_exp_neg_one_le_argW n hξ ha.1 ha.2
  have hbIci : argW n ξ b ∈ Ici (-Real.exp (-1)) := neg_exp_neg_one_le_argW n hξ hb.1 hb.2
  have harg : argW n ξ b < argW n ξ a := strictAntiOn_argW n hξ ha.1.le hb.1.le hab
  have hW := Real.lambertW_strictMonoOn hbIci haIci harg
  rw [rootR1Sq_apply, rootR1Sq_apply]
  have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
  nlinarith

/-- Strict antitonicity of `rootR2Sq n ξ` on `(0, η_max]`. -/
theorem strictAntiOn_rootR2Sq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    StrictAntiOn (rootR2Sq n ξ) (Ioc 0 (etaMax n ξ)) := by
  intro a ha b hb hab
  have haIco : argW n ξ a ∈ Ico (-Real.exp (-1)) 0 :=
    ⟨neg_exp_neg_one_le_argW n hξ ha.1 ha.2, argW_neg n hξ ha.1⟩
  have hbIco : argW n ξ b ∈ Ico (-Real.exp (-1)) 0 :=
    ⟨neg_exp_neg_one_le_argW n hξ hb.1 hb.2, argW_neg n hξ hb.1⟩
  have harg : argW n ξ b < argW n ξ a := strictAntiOn_argW n hξ ha.1.le hb.1.le hab
  have hW := Real.lambertWNeg_strictAntiOn hbIco haIco harg
  rw [rootR2Sq_apply, rootR2Sq_apply]
  have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
  nlinarith

/-- Continuity of `rootR1Sq n ξ` on `(0, η_max]`. -/
theorem continuousOn_rootR1Sq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ContinuousOn (rootR1Sq n ξ) (Ioc 0 (etaMax n ξ)) := by
  have hcomp : ContinuousOn (fun η ↦ Real.lambertW (argW n ξ η)) (Ioc 0 (etaMax n ξ)) := by
    refine ContinuousOn.comp Real.continuousOn_lambertW
      ((continuousOn_argW n ξ).mono (fun _ h ↦ h.1.le)) ?_
    intro η hη
    exact neg_exp_neg_one_le_argW n hξ hη.1 hη.2
  rw [rootR1Sq_def]
  exact (continuousOn_const.mul hcomp).sub continuousOn_const

/-- Continuity of `rootR2Sq n ξ` on `(0, η_max]`. -/
theorem continuousOn_rootR2Sq (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ContinuousOn (rootR2Sq n ξ) (Ioc 0 (etaMax n ξ)) := by
  have hcomp : ContinuousOn (fun η ↦ Real.lambertWNeg (argW n ξ η)) (Ioc 0 (etaMax n ξ)) := by
    refine ContinuousOn.comp Real.continuousOn_lambertWNeg
      ((continuousOn_argW n ξ).mono (fun _ h ↦ h.1.le)) ?_
    intro η hη
    exact ⟨neg_exp_neg_one_le_argW n hξ hη.1 hη.2, argW_neg n hξ hη.1⟩
  rw [rootR2Sq_def]
  exact (continuousOn_const.mul hcomp).sub continuousOn_const

/-- `rootR2Sq n ξ η → +∞` as `η → 0⁺`. -/
theorem tendsto_rootR2Sq_nhdsGT_zero (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (rootR2Sq n ξ) (𝓝[>] 0) atTop := by
  have hcomp : Tendsto (fun η ↦ Real.lambertWNeg (argW n ξ η)) (𝓝[>] 0) atBot :=
    Real.tendsto_lambertWNeg_nhdsLT_zero.comp (tendsto_argW_nhdsGT_zero n hξ)
  rw [rootR2Sq_def]
  have hneg : Tendsto (fun η ↦ -(ξ ^ 2 * (((n : ℝ) + 1) / 2)) *
      Real.lambertWNeg (argW n ξ η)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atBot_of_neg ?_ hcomp
    have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
    linarith
  have heq : (fun η ↦ -ξ ^ 2 * (((n : ℝ) + 1) / 2) * Real.lambertWNeg (argW n ξ η) - 1) =
      fun η ↦ -(ξ ^ 2 * (((n : ℝ) + 1) / 2)) * Real.lambertWNeg (argW n ξ η) + (-1) := by
    ext η; ring
  rw [heq]
  exact hneg.atTop_add tendsto_const_nhds

/-! ### Acceptance region set equalities -/

/-- Acceptance region `lrtAcceptGaussian` is empty for `η > η_max`. -/
theorem lrtAcceptGaussian_eq_empty_of_etaMax_lt (n : ℕ) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη : etaMax n (xiParam σ γ) < η) :
    lrtAcceptGaussian n σ γ η = ∅ := by
  ext y
  simp only [mem_lrtAcceptGaussian_iff_radial n hσ hγ, mem_empty_iff_false, iff_false, not_le]
  exact radialLikelihoodRatio_lt_of_etaMax_lt n (xiParam_pos hσ hγ) hη _

/-- Acceptance region `lrtAcceptGaussian` is `univ` for `η ≤ 0`. -/
theorem lrtAcceptGaussian_eq_univ_of_nonpos (n : ℕ) (σ γ : ℝ) {η : ℝ} (hη : η ≤ 0) :
    lrtAcceptGaussian n σ γ η = univ := by
  ext y
  simp only [mem_lrtAcceptGaussian_iff, mem_univ, iff_true]
  exact (mul_nonpos_of_nonpos_of_nonneg hη (cauchyPDF_nonneg n γ y)).trans
    (gaussianPDF_nonneg n σ y)

/-- Acceptance region `lrtAcceptGaussian` is empty when `ξ² (n + 1) ≤ 2` and `η > η₀`. -/
theorem lrtAcceptGaussian_eq_empty_of_small_dim (n : ℕ) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hn : (xiParam σ γ) ^ 2 * ((n : ℝ) + 1) ≤ 2)
    (h0 : etaZero n (xiParam σ γ) < η) :
    lrtAcceptGaussian n σ γ η = ∅ := by
  ext y
  simp only [mem_lrtAcceptGaussian_iff_radial n hσ hγ, mem_empty_iff_false, iff_false, not_le]
  exact lt_of_le_of_lt
    (radialLikelihoodRatio_le_etaZero_of_small_dim n (xiParam_pos hσ hγ) hn _) h0

/-- Radial norm-squared characterization of `lrtAcceptGaussian` for `0 < η ≤ η_max`. -/
theorem mem_lrtAcceptGaussian_iff_rootR1Sq_rootR2Sq (n : ℕ) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ))
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ lrtAcceptGaussian n σ γ η ↔
      rootR1Sq n (xiParam σ γ) η ≤ ‖γ⁻¹ • y‖ ^ 2 ∧
        ‖γ⁻¹ • y‖ ^ 2 ≤ rootR2Sq n (xiParam σ γ) η := by
  rw [mem_lrtAcceptGaussian_iff_radial n hσ hγ]
  exact eta_le_radialLikelihoodRatio_iff n (xiParam_pos hσ hγ) hη₀ hη _

end Papers.arxiv_2408_06269
