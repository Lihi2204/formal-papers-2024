module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17373.LaplaceInner

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Outer Quantitative Laplace Principles and Integrated Inner-Consensus Bounds

Formalizes outer consensus regularity, the idealized and perturbed quantitative Laplace
principles for the outer consensus point (Proposition 3.2), and the integrated $L^2$ and pointwise
uniform ball inner-consensus error estimates needed for mean-field convergence.

## Main declarations

- **Regularity and weight lower bounds for outer consensus maps**:
  - `integral_cboWeight_exactOuter_ge`, `integral_cboWeight_exactOuter_pos`,
    `integral_cboWeight_outer_ge`, `integral_cboWeight_outer_pos`.
- **Outer quantitative Laplace principles**:
  - `norm_xStar_sub_exactOuterConsensus_le_of_radius`, `norm_xStar_sub_exactOuterConsensus_le`.
  - `Papers.«arxiv-2407.17373».outerPerturbConst`, `outerPerturbConst_def`,
    `outerPerturbConst_pos`, `norm_exactOuterConsensus_sub_outerConsensus_le`,
    `norm_xStar_sub_outerConsensus_le`.
- **Integrated $L^2$ and pointwise inner-consensus bounds**:
  - `integral_sq_yBar_sub_innerConsensus_le`, `integral_sq_yStar_sub_innerConsensus_le`,
    `norm_yStar_sub_innerConsensus_le_on_ball`.

## Source correspondence

- `propX` (`CBO_for_MinMax_Problems.tex`, lines 622--690, Proposition 3.2):
  `norm_xStar_sub_exactOuterConsensus_le_of_radius`, `norm_xStar_sub_exactOuterConsensus_le`,
  `outerPerturbConst`, `norm_exactOuterConsensus_sub_outerConsensus_le`,
  `norm_xStar_sub_outerConsensus_le`.
- `eq47`, `eq47'` (`CBO_for_MinMax_Problems.tex`, lines 736--815):
  `integral_sq_yBar_sub_innerConsensus_le`, `integral_sq_yStar_sub_innerConsensus_le`,
  `norm_yStar_sub_innerConsensus_le_on_ball`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2407_17373

/-! ### Outer Consensus Regularity and Weight Lower Bounds -/

section Regularity

private lemma continuous_cboWeight_comp {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hE : Continuous (Function.uncurry E)) (α : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ cboWeight E α (f z) (g z)) := by
  simp only [cboWeight_apply]
  exact Real.continuous_exp.comp (continuous_const.mul (hE.comp (hf.prodMk hg)))

private lemma integrable_of_continuous_nonneg_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hf : Continuous f) (hnn : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ C) :
    Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]; exact hle z)

private lemma integrable_mul_of_continuous_nonneg_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hf : Integrable f μ) (hf_nn : ∀ z, 0 ≤ f z)
    (hg : Continuous g) (hg_nn : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ C) :
    Integrable (fun z ↦ f z * g z) μ :=
  Integrable.mono' (hf.mul_const C)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn z) (hg_nn z))]
      exact mul_le_mul_of_nonneg_left (hg_le z) (hf_nn z))

private lemma integrable_smul_of_continuous_nonneg_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hInt : Integrable (fun z ↦ ‖z‖) μ)
    (hw : Continuous w) (hnn : ∀ z, 0 ≤ w z) (hle : ∀ z, w z ≤ C) :
    Integrable (fun z ↦ w z • z) μ :=
  Integrable.mono' (hInt.const_mul C) (hw.smul continuous_id).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
      exact mul_le_mul_of_nonneg_right (hle z) (norm_nonneg z))

private lemma cboWeight_inner_le {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {cHigh : ℝ} (hHigh : ∀ x y, E x y ≤ cHigh)
    {β : ℝ} (hβ : 0 ≤ β) (x y : EuclideanSpace ℝ (Fin d)) :
    cboWeight E (-β) x y ≤ Real.exp (β * cHigh) := by
  rw [cboWeight_apply, neg_neg]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hHigh x y) hβ)

private lemma integrable_cboWeight_inner_smul {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E)) (hHigh : ∀ x y, E x y ≤ cHigh)
    {ρY : Measure (EuclideanSpace ℝ (Fin d))}
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ cboWeight E (-β) x y • y) ρY :=
  integrable_smul_of_continuous_nonneg_le hIntY
    (continuous_cboWeight_comp hE_cont (-β) continuous_const continuous_id)
    (fun y ↦ (cboWeight_pos E (-β) x y).le) (cboWeight_inner_le hHigh hβ x)

private lemma continuous_yBar_of_landscape {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
    (h : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
      EInfStar etaStar) : Continuous yBar := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / cBar1, div_pos hε h.cBar1_pos, fun x' hx' ↦ ?_⟩
  rw [dist_eq_norm] at hx' ⊢
  calc ‖yBar x' - yBar x‖ ≤ cBar1 * ‖x' - x‖ := h.lip_yBar x' x
    _ < cBar1 * (ε / cBar1) := mul_lt_mul_of_pos_left hx' h.cBar1_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt h.cBar1_pos)


section LandscapeRegularity

variable {d : ℕ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {xStar yStar : EuclideanSpace ℝ (Fin d)}
  {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
  (h : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
    EInfStar etaStar)
include h

private lemma integrable_cboWeight_exactOuter
    {ρX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρX]
    {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun x ↦ cboWeight E α x (yBar x)) ρX :=
  integrable_of_continuous_nonneg_le
    (continuous_cboWeight_comp h.continuous_E α continuous_id (continuous_yBar_of_landscape h))
    (fun x ↦ (cboWeight_pos E α x (yBar x)).le)
    (fun x ↦ cboWeight_le hα (h.cLow_le x (yBar x)))

private lemma integrable_cboWeight_exactOuter_smul
    {ρX : Measure (EuclideanSpace ℝ (Fin d))}
    (hIntX : Integrable (fun x ↦ ‖x‖) ρX) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun x ↦ cboWeight E α x (yBar x) • x) ρX :=
  integrable_smul_of_continuous_nonneg_le hIntX
    (continuous_cboWeight_comp h.continuous_E α continuous_id (continuous_yBar_of_landscape h))
    (fun x ↦ (cboWeight_pos E α x (yBar x)).le)
    (fun x ↦ cboWeight_le hα (h.cLow_le x (yBar x)))

/-- Uniform positive lower bound `exp (-α * cHigh) ≤ ∫ x, cboWeight E α x (yBar x) ∂ρX`. -/
theorem integral_cboWeight_exactOuter_ge
    {ρX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρX]
    {α : ℝ} (hα : 0 ≤ α) :
    Real.exp (-α * cHigh) ≤ ∫ x, cboWeight E α x (yBar x) ∂ρX := by
  have hconst : ∫ _x, Real.exp (-α * cHigh) ∂ρX = Real.exp (-α * cHigh) := by simp
  rw [← hconst]
  exact integral_mono (integrable_const _) (integrable_cboWeight_exactOuter h hα)
    fun x ↦ le_cboWeight hα (h.le_cHigh x (yBar x))

/-- Strict positivity of the exact outer CBO normalizing denominator. -/
theorem integral_cboWeight_exactOuter_pos
    {ρX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρX]
    {α : ℝ} (hα : 0 ≤ α) :
    0 < ∫ x, cboWeight E α x (yBar x) ∂ρX :=
  lt_of_lt_of_le (Real.exp_pos _) (integral_cboWeight_exactOuter_ge h hα)

private lemma integrable_cboWeight_outer
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Integrable (fun x ↦ cboWeight E α x (innerConsensus E β ρY x)) ρX :=
  integrable_of_continuous_nonneg_le
    (continuous_cboWeight_comp h.continuous_E α continuous_id
      (continuous_innerConsensus h.continuous_E h.cLow_le h.le_cHigh hIntY hβ))
    (fun x ↦ (cboWeight_pos E α x _).le)
    (fun x ↦ cboWeight_le hα (h.cLow_le x _))

private lemma integrable_cboWeight_outer_smul
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρY]
    (hIntX : Integrable (fun x ↦ ‖x‖) ρX) (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Integrable (fun x ↦ cboWeight E α x (innerConsensus E β ρY x) • x) ρX :=
  integrable_smul_of_continuous_nonneg_le hIntX
    (continuous_cboWeight_comp h.continuous_E α continuous_id
      (continuous_innerConsensus h.continuous_E h.cLow_le h.le_cHigh hIntY hβ))
    (fun x ↦ (cboWeight_pos E α x _).le)
    (fun x ↦ cboWeight_le hα (h.cLow_le x _))

/-- Uniform positive lower bound on the outer CBO normalizing denominator. -/
theorem integral_cboWeight_outer_ge
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Real.exp (-α * cHigh) ≤ ∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX := by
  have hconst : ∫ _x, Real.exp (-α * cHigh) ∂ρX = Real.exp (-α * cHigh) := by simp
  rw [← hconst]
  exact integral_mono (integrable_const _) (integrable_cboWeight_outer h hIntY hα hβ)
    fun x ↦ le_cboWeight hα (h.le_cHigh x (innerConsensus E β ρY x))

/-- Strict positivity of the outer CBO normalizing denominator. -/
theorem integral_cboWeight_outer_pos
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 < ∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX :=
  lt_of_lt_of_le (Real.exp_pos _) (integral_cboWeight_outer_ge h hIntY hα hβ)

end LandscapeRegularity

end Regularity

/-! ### Outer Quantitative Laplace Principle -/

section QuantitativeLaplace

private lemma integrable_norm_sub {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hInt : Integrable (fun z ↦ ‖z‖) μ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖z - z₀‖) μ := by
  refine Integrable.mono' (hInt.add (integrable_const ‖z₀‖))
    ((continuous_id.sub continuous_const).norm.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_sub_le z z₀

section LandscapeLaplace

variable {d : ℕ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {xStar yStar : EuclideanSpace ℝ (Fin d)}
  {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
  (h : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
    EInfStar etaStar)
include h

/-- Quantitative Laplace principle for the idealized outer consensus point at any radius `r` whose
outer modulus is bounded by `qStar`. -/
theorem norm_xStar_sub_exactOuterConsensus_le_of_radius
    {ρX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρX]
    (hIntX : Integrable (fun x ↦ ‖x‖) ρX)
    {r qStar α : ℝ}
    (hr_mod : outerModulus E yBar xStar r ≤ qStar)
    (hqStar : 0 < qStar) (hqStar_le : qStar ≤ EInfStar / 2) (hα : 0 < α)
    (hρX_pos : 0 < (ρX (linfClosedBall xStar r)).toReal) :
    ‖xStar - exactOuterConsensus E yBar α ρX‖ ≤
      (2 * qStar) ^ nu / etaStar +
        Real.exp (-α * qStar) / (ρX (linfClosedBall xStar r)).toReal *
          ∫ x, ‖x - xStar‖ ∂ρX := by
  set mod0 := outerModulus E yBar xStar r
  have hmod_nn : 0 ≤ mod0 := outerModulus_nonneg r
  set rTilde := (qStar + mod0) ^ nu / etaStar
  set cB := Real.exp (-α * (E xStar (yBar xStar) + mod0))
  have hB_ge : ∀ x ∈ linfClosedBall xStar r, cB ≤ cboWeight E α x (yBar x) := fun x hx ↦ by
    rw [cboWeight_apply]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (abs_sub_le_outerModulus h hx)).2, hα])
  have hDc_le : ∀ x, rTilde < ‖x - xStar‖ →
      cboWeight E α x (yBar x) ≤ Real.exp (-α * qStar) * cB := fun x hx ↦ by
    have hgap_x : qStar + mod0 ≤ E x (yBar x) - E xStar (yBar xStar) := by
      by_cases hxR : x ∈ linfClosedBall xStar R0
      · have hinv := h.invCont_x x hxR
        have hdiff_nn : 0 ≤ E x (yBar x) - E xStar (yBar xStar) := sub_nonneg.mpr (h.isMin_xStar x)
        rw [abs_of_nonneg hdiff_nn] at hinv
        have hlt : (qStar + mod0) ^ nu < (E x (yBar x) - E xStar (yBar xStar)) ^ nu := by
          calc (qStar + mod0) ^ nu = etaStar * rTilde := by
                dsimp [rTilde]; rw [mul_div_cancel₀ _ h.etaStar_pos.ne']
            _ < etaStar * ‖x - xStar‖ := mul_lt_mul_of_pos_left hx h.etaStar_pos
            _ ≤ (E x (yBar x) - E xStar (yBar xStar)) ^ nu := hinv
        exact le_of_lt ((Real.rpow_lt_rpow_iff (by linarith) hdiff_nn h.nu_pos).mp hlt)
      · linarith [h.farField_x x hxR]
    rw [cboWeight_apply, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmain := norm_sub_weightedBarycenter_le
    (μ := ρX) (w := fun x ↦ cboWeight E α x (yBar x)) (Wmax := Real.exp (-α * cLow))
    (rTilde := rTilde) (cB := cB) (gap := Real.exp (-α * qStar))
    (z₀ := xStar) (B := linfClosedBall xStar r)
    hIntX (integrable_cboWeight_exactOuter h hα.le)
    (integrable_cboWeight_exactOuter_smul h hIntX hα.le)
    (fun x ↦ cboWeight_pos E α x (yBar x)) (fun x ↦ cboWeight_le hα.le (h.cLow_le x (yBar x)))
    (div_nonneg (Real.rpow_nonneg (by linarith) nu) h.etaStar_pos.le)
    (Real.exp_pos _) (Real.exp_pos _).le
    (measurableSet_linfClosedBall xStar r) hρX_pos hB_ge hDc_le
  rw [← exactOuterConsensus_apply] at hmain
  exact hmain.trans (add_le_add (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by linarith) (by linarith) h.nu_pos.le) h.etaStar_pos.le) le_rfl)

/-- Quantitative Laplace principle for the idealized outer consensus point at the maximal outer
continuity radius `r = outerRadius E yBar xStar R0 qStar`. -/
theorem norm_xStar_sub_exactOuterConsensus_le
    {ρX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρX]
    (hIntX : Integrable (fun x ↦ ‖x‖) ρX)
    {qStar α : ℝ}
    (hqStar : 0 < qStar) (hqStar_le : qStar ≤ EInfStar / 2) (hα : 0 < α)
    (hρX_pos : 0 < (ρX (linfClosedBall xStar (outerRadius E yBar xStar R0 qStar))).toReal) :
    ‖xStar - exactOuterConsensus E yBar α ρX‖ ≤
      (2 * qStar) ^ nu / etaStar +
        Real.exp (-α * qStar) /
          (ρX (linfClosedBall xStar (outerRadius E yBar xStar R0 qStar))).toReal *
          ∫ x, ‖x - xStar‖ ∂ρX :=
  norm_xStar_sub_exactOuterConsensus_le_of_radius h hIntX (outerModulus_outerRadius_le h hqStar)
    hqStar hqStar_le hα hρX_pos

end LandscapeLaplace

end QuantitativeLaplace

/-! ### Outer Consensus Perturbation Estimate and Static Proposition -/

section OuterPerturbation

/-- Explicit `β`-independent perturbation constant bounding
`‖exactOuterConsensus E yBar α ρX - outerConsensus E α β ρX ρY‖` in terms of the $L^2(\rho_X)$
inner-consensus error and the fourth-moment bound `M4`. -/
@[expose] noncomputable def outerPerturbConst (α cLow cHigh L cBar2 M4 : ℝ) : ℝ :=
  let K0 := L * (2 + 2 * cBar2) + (cHigh - cLow)
  let K1 := 2 * L
  α * Real.exp (2 * α * (cHigh - cLow)) * Real.sqrt (1 + M4) *
    (K0 + K1 * Real.sqrt (1 + M4)) +
  α * Real.exp (α * (cHigh - cLow)) *
    (K0 * Real.sqrt (1 + M4) + K1 * Real.sqrt (1 + M4))

lemma outerPerturbConst_def (α cLow cHigh L cBar2 M4 : ℝ) :
    outerPerturbConst α cLow cHigh L cBar2 M4 =
      let K0 := L * (2 + 2 * cBar2) + (cHigh - cLow)
      let K1 := 2 * L
      α * Real.exp (2 * α * (cHigh - cLow)) * Real.sqrt (1 + M4) *
        (K0 + K1 * Real.sqrt (1 + M4)) +
      α * Real.exp (α * (cHigh - cLow)) *
        (K0 * Real.sqrt (1 + M4) + K1 * Real.sqrt (1 + M4)) := rfl

/-- `outerPerturbConst` is strictly positive for positive `α, L` and nonnegative `cBar2, M4`
with `cLow ≤ cHigh`. -/
theorem outerPerturbConst_pos {α cLow cHigh L cBar2 M4 : ℝ}
    (hα : 0 < α) (hc : cLow ≤ cHigh) (hL : 0 < L) (hcBar2 : 0 ≤ cBar2) (hM4 : 0 ≤ M4) :
    0 < outerPerturbConst α cLow cHigh L cBar2 M4 := by
  rw [outerPerturbConst_def]
  have hK0 : 0 < L * (2 + 2 * cBar2) + (cHigh - cLow) := by nlinarith
  have hK1 : 0 < 2 * L := by linarith
  have hsq : 0 < Real.sqrt (1 + M4) := Real.sqrt_pos.mpr (by linarith)
  have ht1 : 0 < α * Real.exp (2 * α * (cHigh - cLow)) * Real.sqrt (1 + M4) *
      ((L * (2 + 2 * cBar2) + (cHigh - cLow)) + 2 * L * Real.sqrt (1 + M4)) := by positivity
  have ht2 : 0 < α * Real.exp (α * (cHigh - cLow)) *
      ((L * (2 + 2 * cBar2) + (cHigh - cLow)) * Real.sqrt (1 + M4) +
        2 * L * Real.sqrt (1 + M4)) := by positivity
  exact add_pos ht1 ht2

private lemma integral_mul_le_sqrt_mul_sqrt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_int : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have hexp : ∫ x, (t * f x - g x) ^ 2 ∂μ = t ^ 2 * A - 2 * t * C + B := by
      have h1 : (fun x ↦ (t * f x - g x) ^ 2) =
          fun x ↦ (t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x)) + g x ^ 2 := funext fun x ↦ by ring
      rw [h1, integral_add hsub_int hg2,
        integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  rcases hA.eq_or_lt with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hC
      have h := hquad ((B + 1) / (2 * C))
      rw [← hA0] at h
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC]
      linarith
    rw [hC0]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have h := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp] at h
    have hC2 : C ^ 2 ≤ A * B := by
      have h1 := (div_le_iff₀ hA_pos).mp (show C ^ 2 / A ≤ B by linarith); linarith
    calc C ≤ |C| := le_abs_self C
      _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma integrable_add_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    Integrable (fun x ↦ (f x + g x) ^ 2) μ := by
  have hEq : (fun x ↦ (f x + g x) ^ 2) = fun x ↦ (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 :=
    funext fun x ↦ by ring
  rw [hEq]; exact (hf2.add (hfg.const_mul 2)).add hg2

private lemma sqrt_integral_add_sq_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcs := integral_mul_le_sqrt_mul_sqrt hf2 hg2 hfg
  have hadd_int : Integrable (fun x ↦ f x ^ 2 + 2 * (f x * g x)) μ := hf2.add (hfg.const_mul 2)
  have hexp : ∫ x, (f x + g x) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) + 2 * (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
    have h1 : (fun x ↦ (f x + g x) ^ 2) = fun x ↦ (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 :=
      funext fun x ↦ by ring
    rw [h1, integral_add hadd_int hg2, integral_add hf2 (hfg.const_mul 2), integral_const_mul]
  have hle : ∫ x, (f x + g x) ^ 2 ∂μ ≤
      (Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma integral_le_sqrt_integral_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫ x, f x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  simpa using integral_mul_le_sqrt_mul_sqrt (f := fun _ ↦ (1 : ℝ)) (g := f)
    (integrable_const _) hf2 (by simpa using hf)

private lemma sqrt_integral_const_mul_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (∫ x, (c * f x) ^ 2 ∂μ) = c * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hEq : (fun x ↦ (c * f x) ^ 2) = fun x ↦ c ^ 2 * f x ^ 2 := funext fun x ↦ by ring
  rw [hEq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma abs_exp_neg_mul_sub_le {α cLow a b : ℝ}
    (hα : 0 ≤ α) (ha : cLow ≤ a) (hb : cLow ≤ b) :
    |Real.exp (-α * a) - Real.exp (-α * b)| ≤ α * Real.exp (-α * cLow) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hd : ∀ t, HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
  have hcont : Continuous (fun s ↦ Real.exp (-α * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun s ↦ Real.exp (-α * s)) hlt
    hcont.continuousOn (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
  rw [(hd c).deriv] at hmv
  have hdiff : Real.exp (-α * b) - Real.exp (-α * a) = (-α * Real.exp (-α * c)) * (b - a) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv; exact hmv.symm
  rw [abs_sub_comm, hdiff, abs_sub_comm a b, abs_mul, abs_mul, abs_neg, abs_of_nonneg hα,
    abs_of_pos (Real.exp_pos _), abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hc.1])) hα)
    (sub_nonneg.mpr hab)

private lemma integrable_norm_of_integrable_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ) :
    Integrable (fun x ↦ ‖x‖) μ := by
  have hdom : Integrable (fun x ↦ (1 : ℝ) + ‖x‖ ^ 2) μ := (integrable_const (1 : ℝ)).add h2
  refine Integrable.mono' hdom continuous_norm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]

private lemma integrable_pow_four_of_memLp {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hX4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ) :
    Integrable (fun x ↦ ‖x‖ ^ 4) μ := by
  have hsq : Integrable (fun x ↦ (‖x‖ ^ 2) ^ 2) μ := hX4.integrable_sq
  have hEq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ 2) ^ 2) = fun x ↦ ‖x‖ ^ 4 :=
    funext fun x ↦ by ring
  rwa [hEq] at hsq

private lemma integral_sq_le_one_add_of_pow_four {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hX4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 μ) {M4 : ℝ} (hM4 : ∫ x, ‖x‖ ^ 4 ∂μ ≤ M4) :
    ∫ x, ‖x‖ ^ 2 ∂μ ≤ 1 + M4 := by
  have hInt4 : Integrable (fun x ↦ ‖x‖ ^ 4) μ := integrable_pow_four_of_memLp hX4
  have h1 : ∫ x, ‖x‖ ^ 2 ∂μ ≤ ∫ x, ((1 : ℝ) + ‖x‖ ^ 4) ∂μ :=
    integral_mono (hX4.integrable one_le_two) ((integrable_const (1 : ℝ)).add hInt4) fun x ↦ by
      nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg ‖x‖]
  rw [integral_add (integrable_const (1 : ℝ)) hInt4] at h1
  have hc : ∫ _x, (1 : ℝ) ∂μ = 1 := by simp
  linarith

section LandscapePerturbation

variable {d : ℕ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {xStar yStar : EuclideanSpace ℝ (Fin d)}
  {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
  (h : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
    EInfStar etaStar)
include h

private lemma abs_E_yBar_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    |E x (yBar x) - E x y| ≤
      (L * (2 + 2 * cBar2 + 2 * ‖x‖) + (cHigh - cLow)) * ‖yBar x - y‖ := by
  have hc_nn : 0 ≤ cHigh - cLow := sub_nonneg.mpr ((h.cLow_le x y).trans (h.le_cHigh x y))
  by_cases h1 : ‖yBar x - y‖ ≤ 1
  · have hy_le : ‖y‖ ≤ cBar2 + 1 := by
      have htri : ‖y‖ ≤ ‖yBar x‖ + ‖yBar x - y‖ := by
        calc ‖y‖ = ‖yBar x - (yBar x - y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖yBar x‖ + ‖yBar x - y‖ := norm_sub_le _ _
      linarith [h.norm_yBar_le x]
    have hlip := h.lip_E x x (yBar x) y
    simp only [sub_self, norm_zero, zero_add] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [h.L_pos, h.norm_yBar_le x]) (norm_nonneg _))
  · push Not at h1
    have habs : |E x (yBar x) - E x y| ≤ cHigh - cLow :=
      abs_le.mpr ⟨by linarith [h.cLow_le x (yBar x), h.le_cHigh x y],
        by linarith [h.le_cHigh x (yBar x), h.cLow_le x y]⟩
    have hL_nn : 0 ≤ L * (2 + 2 * cBar2 + 2 * ‖x‖) := by
      nlinarith [h.L_pos, h.cBar2_pos, norm_nonneg x]
    nlinarith

private lemma norm_innerConsensus_le
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    ‖innerConsensus E β ρY x‖ ≤ Real.exp (β * (cHigh - cLow)) * ∫ y, ‖y‖ ∂ρY := by
  rw [innerConsensus_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr
      (integral_cboWeight_inner_pos h.continuous_E h.cLow_le h.le_cHigh hβ x))]
  have hinv : (∫ y, cboWeight E (-β) x y ∂ρY)⁻¹ ≤ Real.exp (-β * cLow) := by
    have h1 := inv_anti₀ (Real.exp_pos (β * cLow))
      (integral_cboWeight_inner_ge h.continuous_E h.cLow_le h.le_cHigh (ρY := ρY) hβ x)
    rwa [← Real.exp_neg, show -(β * cLow) = -β * cLow by ring] at h1
  have hnum : ‖∫ y, cboWeight E (-β) x y • y ∂ρY‖ ≤ Real.exp (β * cHigh) * ∫ y, ‖y‖ ∂ρY := by
    calc ‖∫ y, cboWeight E (-β) x y • y ∂ρY‖
        ≤ ∫ y, ‖cboWeight E (-β) x y • y‖ ∂ρY := norm_integral_le_integral_norm _
      _ ≤ ∫ y, Real.exp (β * cHigh) * ‖y‖ ∂ρY := by
          refine integral_mono
            (integrable_cboWeight_inner_smul h.continuous_E h.le_cHigh hIntY hβ x).norm
            (hIntY.const_mul _) fun y ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cboWeight_pos E (-β) x y)]
          exact mul_le_mul_of_nonneg_right (cboWeight_inner_le h.le_cHigh hβ x y) (norm_nonneg y)
      _ = Real.exp (β * cHigh) * ∫ y, ‖y‖ ∂ρY := integral_const_mul _ _
  calc (∫ y, cboWeight E (-β) x y ∂ρY)⁻¹ * ‖∫ y, cboWeight E (-β) x y • y ∂ρY‖
      ≤ Real.exp (-β * cLow) * (Real.exp (β * cHigh) * ∫ y, ‖y‖ ∂ρY) :=
        mul_le_mul hinv hnum (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (β * (cHigh - cLow)) * ∫ y, ‖y‖ ∂ρY := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma norm_yBar_sub_innerConsensus_le_const
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    ‖yBar x - innerConsensus E β ρY x‖ ≤
      cBar2 + Real.exp (β * (cHigh - cLow)) * ∫ y, ‖y‖ ∂ρY :=
  (norm_sub_le _ _).trans (add_le_add (h.norm_yBar_le x) (norm_innerConsensus_le h hIntY hβ x))

private lemma integrable_yBar_sub_innerConsensus_sq
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hIntY : Integrable (fun y ↦ ‖y‖) ρY) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun x ↦ ‖yBar x - innerConsensus E β ρY x‖ ^ 2) ρX := by
  set Mg := cBar2 + Real.exp (β * (cHigh - cLow)) * ∫ y, ‖y‖ ∂ρY
  have hMg_nn : 0 ≤ Mg :=
    (norm_nonneg _).trans (norm_yBar_sub_innerConsensus_le_const h hIntY hβ xStar)
  exact integrable_of_continuous_nonneg_le (C := Mg ^ 2)
    (((continuous_yBar_of_landscape h).sub
      (continuous_innerConsensus h.continuous_E h.cLow_le h.le_cHigh hIntY hβ)).norm.pow 2)
    (fun _ ↦ sq_nonneg _)
    (fun x ↦ sq_le_sq₀ (norm_nonneg _) hMg_nn |>.mpr
      (norm_yBar_sub_innerConsensus_le_const h hIntY hβ x))

private lemma integral_abs_outerWeight_sub_mul_le
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {α β : ℝ} (hα : 0 ≤ α)
    (hp_nn : ∀ x, 0 ≤ p x)
    (hlhs : Integrable (fun x ↦
      |cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x)| * p x) ρX)
    (hpg : Integrable (fun x ↦ p x * ‖yBar x - innerConsensus E β ρY x‖) ρX)
    (hpxg : Integrable (fun x ↦ (p x * ‖x‖) * ‖yBar x - innerConsensus E β ρY x‖) ρX) :
    ∫ x, |cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x)| * p x ∂ρX ≤
      α * Real.exp (-α * cLow) *
        ((L * (2 + 2 * cBar2) + (cHigh - cLow)) *
            (∫ x, p x * ‖yBar x - innerConsensus E β ρY x‖ ∂ρX) +
          2 * L * ∫ x, (p x * ‖x‖) * ‖yBar x - innerConsensus E β ρY x‖ ∂ρX) := by
  set K0 := L * (2 + 2 * cBar2) + (cHigh - cLow)
  set K1 := 2 * L
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖yBar x - innerConsensus E β ρY x‖
  have hrhs_int : Integrable
      (fun x ↦ α * Real.exp (-α * cLow) * (K0 * (p x * g x) + K1 * ((p x * ‖x‖) * g x))) ρX :=
    ((hpg.const_mul K0).add (hpxg.const_mul K1)).const_mul _
  have hmono : ∫ x, |cboWeight E α x (yBar x) -
        cboWeight E α x (innerConsensus E β ρY x)| * p x ∂ρX ≤
      ∫ x, α * Real.exp (-α * cLow) * (K0 * (p x * g x) + K1 * ((p x * ‖x‖) * g x)) ∂ρX := by
    refine integral_mono hlhs hrhs_int fun x ↦ ?_
    have hw_lip : |cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x)| ≤
        α * Real.exp (-α * cLow) * |E x (yBar x) - E x (innerConsensus E β ρY x)| := by
      rw [cboWeight_apply]
      exact abs_exp_neg_mul_sub_le hα (h.cLow_le x (yBar x))
        (h.cLow_le x (innerConsensus E β ρY x))
    have hpt := hw_lip.trans
      (mul_le_mul_of_nonneg_left (abs_E_yBar_sub_le h x (innerConsensus E β ρY x)) (by positivity))
    exact (mul_le_mul_of_nonneg_right hpt (hp_nn x)).trans_eq (by dsimp [K0, K1, g]; ring)
  rwa [integral_const_mul, integral_add (hpg.const_mul K0) (hpxg.const_mul K1),
    integral_const_mul, integral_const_mul] at hmono

private lemma outer_diff_bounds
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hX4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 ρX) (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {M4 α β : ℝ} (hM4 : ∫ x, ‖x‖ ^ 4 ∂ρX ≤ M4) (hα : 0 < α) (hβ : 0 ≤ β) :
    |∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX -
        ∫ x, cboWeight E α x (yBar x) ∂ρX| ≤
      α * Real.exp (-α * cLow) *
        ((L * (2 + 2 * cBar2) + (cHigh - cLow)) + 2 * L * Real.sqrt (1 + M4)) *
        Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX) ∧
    ‖∫ x, cboWeight E α x (yBar x) • x ∂ρX -
        ∫ x, cboWeight E α x (innerConsensus E β ρY x) • x ∂ρX‖ ≤
      α * Real.exp (-α * cLow) *
        ((L * (2 + 2 * cBar2) + (cHigh - cLow)) * Real.sqrt (1 + M4) +
          2 * L * Real.sqrt (1 + M4)) *
        Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX) := by
  have hIntX2 : Integrable (fun x ↦ ‖x‖ ^ 2) ρX := hX4.integrable one_le_two
  have hIntX : Integrable (fun x ↦ ‖x‖) ρX := integrable_norm_of_integrable_sq hIntX2
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖yBar x - innerConsensus E β ρY x‖
  set S := Real.sqrt (∫ x, g x ^ 2 ∂ρX)
  set K0 := L * (2 + 2 * cBar2) + (cHigh - cLow)
  set K1 := 2 * L
  have hK0_nn : 0 ≤ K0 := by
    have hc : 0 ≤ cHigh - cLow :=
      sub_nonneg.mpr ((h.cLow_le xStar yStar).trans (h.le_cHigh xStar yStar))
    dsimp [K0]; nlinarith [h.L_pos, h.cBar2_pos]
  have hK1_nn : 0 ≤ K1 := by dsimp [K1]; linarith [h.L_pos]
  have hg_cont : Continuous g :=
    ((continuous_yBar_of_landscape h).sub
      (continuous_innerConsensus h.continuous_E h.cLow_le h.le_cHigh hIntY hβ)).norm
  have hg_int : Integrable g ρX :=
    integrable_of_continuous_nonneg_le hg_cont (fun _ ↦ norm_nonneg _)
      (norm_yBar_sub_innerConsensus_le_const h hIntY hβ)
  have hg2_int : Integrable (fun x ↦ g x ^ 2) ρX := integrable_yBar_sub_innerConsensus_sq h hIntY hβ
  have hxg_int : Integrable (fun x ↦ ‖x‖ * g x) ρX :=
    integrable_mul_of_continuous_nonneg_le hIntX (fun _ ↦ norm_nonneg _) hg_cont
      (fun _ ↦ norm_nonneg _) (norm_yBar_sub_innerConsensus_le_const h hIntY hβ)
  have hx2g_int : Integrable (fun x ↦ ‖x‖ ^ 2 * g x) ρX :=
    integrable_mul_of_continuous_nonneg_le hIntX2 (fun _ ↦ sq_nonneg _) hg_cont
      (fun _ ↦ norm_nonneg _) (norm_yBar_sub_innerConsensus_le_const h hIntY hβ)
  have hX2_le : ∫ x, ‖x‖ ^ 2 ∂ρX ≤ 1 + M4 := integral_sq_le_one_add_of_pow_four hX4 hM4
  have hg1_le : ∫ x, g x ∂ρX ≤ S := integral_le_sqrt_integral_sq hg_int hg2_int
  have hxg_le : ∫ x, ‖x‖ * g x ∂ρX ≤ Real.sqrt (1 + M4) * S :=
    (integral_mul_le_sqrt_mul_sqrt hIntX2 hg2_int hxg_int).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hX2_le) (Real.sqrt_nonneg _))
  have hx2g_le : ∫ x, ‖x‖ ^ 2 * g x ∂ρX ≤ Real.sqrt (1 + M4) * S := by
    have hcs := integral_mul_le_sqrt_mul_sqrt (f := fun x ↦ ‖x‖ ^ 2) (g := g)
      hX4.integrable_sq hg2_int hx2g_int
    have hEq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ 2) ^ 2) = fun x ↦ ‖x‖ ^ 4 :=
      funext fun x ↦ by ring
    rw [hEq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _))
  constructor
  · have h1 : |∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX -
        ∫ x, cboWeight E α x (yBar x) ∂ρX| ≤
        ∫ x, |cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x)| * 1 ∂ρX := by
      rw [abs_sub_comm, ← integral_sub (integrable_cboWeight_exactOuter h hα.le)
        (integrable_cboWeight_outer h hIntY hα.le hβ)]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x))
    have h2 := integral_abs_outerWeight_sub_mul_le h (ρX := ρX) (p := fun _ ↦ (1 : ℝ)) hα.le
      (fun _ ↦ zero_le_one)
      (by simpa using ((integrable_cboWeight_exactOuter h (ρX := ρX) hα.le).sub
        (integrable_cboWeight_outer h (ρX := ρX) hIntY hα.le hβ)).abs)
      (by simpa using hg_int) (by simpa using hxg_int)
    simp only [one_mul] at h2
    have hlin : K0 * (∫ x, g x ∂ρX) + K1 * (∫ x, ‖x‖ * g x ∂ρX) ≤
        (K0 + K1 * Real.sqrt (1 + M4)) * S := by
      nlinarith [mul_le_mul_of_nonneg_left hg1_le hK0_nn, mul_le_mul_of_nonneg_left hxg_le hK1_nn]
    exact (h1.trans h2).trans
      ((mul_le_mul_of_nonneg_left hlin (mul_nonneg hα.le (Real.exp_pos _).le)).trans_eq (by ring))
  · have hN₁_int := integrable_cboWeight_exactOuter_smul h (ρX := ρX) hIntX hα.le
    have hN₂_int := integrable_cboWeight_outer_smul h (ρX := ρX) hIntX hIntY hα.le hβ
    have h1 : ‖∫ x, cboWeight E α x (yBar x) • x ∂ρX -
        ∫ x, cboWeight E α x (innerConsensus E β ρY x) • x ∂ρX‖ ≤
        ∫ x, |cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x)| * ‖x‖ ∂ρX := by
      rw [← integral_sub hN₁_int hN₂_int]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Eventually.of_forall ?_))
      intro x; dsimp only; rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hlhs : Integrable (fun x ↦
        |cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x)| * ‖x‖) ρX := by
      have hEq : (fun x ↦ ‖cboWeight E α x (yBar x) • x -
          cboWeight E α x (innerConsensus E β ρY x) • x‖) =
          fun x ↦ |cboWeight E α x (yBar x) - cboWeight E α x (innerConsensus E β ρY x)| * ‖x‖ :=
        funext fun x ↦ by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      rw [← hEq]; exact (hN₁_int.sub hN₂_int).norm
    have h2 := integral_abs_outerWeight_sub_mul_le h (ρX := ρX) (p := fun x ↦ ‖x‖) hα.le
      (fun _ ↦ norm_nonneg _) hlhs hxg_int (by simpa [sq] using hx2g_int)
    simp only [← sq] at h2
    have hlin : K0 * (∫ x, ‖x‖ * g x ∂ρX) + K1 * (∫ x, ‖x‖ ^ 2 * g x ∂ρX) ≤
        (K0 * Real.sqrt (1 + M4) + K1 * Real.sqrt (1 + M4)) * S := by
      nlinarith [mul_le_mul_of_nonneg_left hxg_le hK0_nn, mul_le_mul_of_nonneg_left hx2g_le hK1_nn]
    exact (h1.trans h2).trans
      ((mul_le_mul_of_nonneg_left hlin (mul_nonneg hα.le (Real.exp_pos _).le)).trans_eq (by ring))

/-- Perturbation bound controlling `‖exactOuterConsensus E yBar α ρX - outerConsensus E α β ρX ρY‖`
by `outerPerturbConst α cLow cHigh L cBar2 M4` times the $L^2(\rho_X)$ inner-consensus error. -/
theorem norm_exactOuterConsensus_sub_outerConsensus_le
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hX4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 ρX) (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {M4 α β : ℝ} (hM4 : ∫ x, ‖x‖ ^ 4 ∂ρX ≤ M4) (hα : 0 < α) (hβ : 0 ≤ β) :
    ‖exactOuterConsensus E yBar α ρX - outerConsensus E α β ρX ρY‖ ≤
      outerPerturbConst α cLow cHigh L cBar2 M4 *
        Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX) := by
  have hIntX2 : Integrable (fun x ↦ ‖x‖ ^ 2) ρX := hX4.integrable one_le_two
  have hIntX : Integrable (fun x ↦ ‖x‖) ρX := integrable_norm_of_integrable_sq hIntX2
  set Z₁ := ∫ x, cboWeight E α x (yBar x) ∂ρX
  set Z₂ := ∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX
  set N₁ := ∫ x, cboWeight E α x (yBar x) • x ∂ρX
  set N₂ := ∫ x, cboWeight E α x (innerConsensus E β ρY x) • x ∂ρX
  set S := Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX)
  set K0 := L * (2 + 2 * cBar2) + (cHigh - cLow)
  set K1 := 2 * L
  have hZ₁_ge : Real.exp (-α * cHigh) ≤ Z₁ := integral_cboWeight_exactOuter_ge h hα.le
  have hZ₂_ge : Real.exp (-α * cHigh) ≤ Z₂ := integral_cboWeight_outer_ge h hIntY hα.le hβ
  have hZ₁_pos : 0 < Z₁ := lt_of_lt_of_le (Real.exp_pos _) hZ₁_ge
  have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le (Real.exp_pos _) hZ₂_ge
  have hsplit : exactOuterConsensus E yBar α ρX - outerConsensus E α β ρX ρY =
      (Z₁ * Z₂)⁻¹ • ((Z₂ - Z₁) • N₁) + Z₂⁻¹ • (N₁ - N₂) := by
    rw [exactOuterConsensus_apply, outerConsensus_apply]
    change Z₁⁻¹ • N₁ - Z₂⁻¹ • N₂ = (Z₁ * Z₂)⁻¹ • ((Z₂ - Z₁) • N₁) + Z₂⁻¹ • (N₁ - N₂)
    rw [smul_smul, smul_sub,
      show (Z₁ * Z₂)⁻¹ * (Z₂ - Z₁) = Z₁⁻¹ - Z₂⁻¹ by field_simp [hZ₁_pos.ne', hZ₂_pos.ne'],
      sub_smul]; abel
  have hN₁_norm : ‖N₁‖ ≤ Real.exp (-α * cLow) * Real.sqrt (1 + M4) := by
    have h1 : ‖N₁‖ ≤ Real.exp (-α * cLow) * ∫ x, ‖x‖ ∂ρX := by
      calc ‖N₁‖ ≤ ∫ x, ‖cboWeight E α x (yBar x) • x‖ ∂ρX := norm_integral_le_integral_norm _
        _ ≤ ∫ x, Real.exp (-α * cLow) * ‖x‖ ∂ρX := by
            refine integral_mono (integrable_cboWeight_exactOuter_smul h hIntX hα.le).norm
              (hIntX.const_mul _) fun x ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cboWeight_pos E α x (yBar x))]
            exact mul_le_mul_of_nonneg_right (cboWeight_le hα.le (h.cLow_le x (yBar x)))
              (norm_nonneg x)
        _ = Real.exp (-α * cLow) * ∫ x, ‖x‖ ∂ρX := integral_const_mul _ _
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((integral_le_sqrt_integral_sq hIntX hIntX2).trans
        (Real.sqrt_le_sqrt (integral_sq_le_one_add_of_pow_four hX4 hM4))) (Real.exp_pos _).le)
  obtain ⟨hZdiff, hNdiff⟩ := outer_diff_bounds h hX4 hIntY hM4 hα hβ
  have hinvZ₂ : Z₂⁻¹ ≤ Real.exp (α * cHigh) := by
    have h1 := inv_anti₀ (Real.exp_pos (-α * cHigh)) hZ₂_ge
    rwa [← Real.exp_neg, neg_mul, neg_neg] at h1
  have hinvZ₁Z₂ : (Z₁ * Z₂)⁻¹ ≤ Real.exp (2 * α * cHigh) := by
    have hprod : Real.exp (-(2 * α * cHigh)) ≤ Z₁ * Z₂ := by
      have h1 := mul_le_mul hZ₁_ge hZ₂_ge (Real.exp_pos _).le hZ₁_pos.le
      rw [← Real.exp_add] at h1; convert h1 using 2; ring
    have h2 := inv_anti₀ (Real.exp_pos _) hprod
    rwa [← Real.exp_neg, neg_neg] at h2
  have hterm1 : ‖(Z₁ * Z₂)⁻¹ • ((Z₂ - Z₁) • N₁)‖ ≤
      α * Real.exp (2 * α * (cHigh - cLow)) * Real.sqrt (1 + M4) *
        (K0 + K1 * Real.sqrt (1 + M4)) * S := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (mul_pos hZ₁_pos hZ₂_pos))]
    have hprod := mul_le_mul hinvZ₁Z₂
      (mul_le_mul hZdiff hN₁_norm (norm_nonneg _) ((abs_nonneg _).trans hZdiff))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    have hexp : Real.exp (2 * α * cHigh) * Real.exp (-α * cLow) * Real.exp (-α * cLow) =
        Real.exp (2 * α * (cHigh - cLow)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine hprod.trans_eq (by rw [← hexp]; ring)
  have hterm2 : ‖Z₂⁻¹ • (N₁ - N₂)‖ ≤
      α * Real.exp (α * (cHigh - cLow)) *
        (K0 * Real.sqrt (1 + M4) + K1 * Real.sqrt (1 + M4)) * S := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ₂_pos)]
    have hexp : Real.exp (α * cHigh) * Real.exp (-α * cLow) = Real.exp (α * (cHigh - cLow)) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul hinvZ₂ hNdiff (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← hexp]; ring)
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  rw [outerPerturbConst_def]; dsimp only [K0, K1]; ring

/-- Static quantitative Laplace principle for the outer consensus point combining the exact
outer Laplace bound and the inner-to-outer perturbation estimate. -/
theorem norm_xStar_sub_outerConsensus_le
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hX4 : MemLp (fun x ↦ ‖x‖ ^ 2) 2 ρX) (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {M4 qStar α β : ℝ} (hM4 : ∫ x, ‖x‖ ^ 4 ∂ρX ≤ M4)
    (hqStar : 0 < qStar) (hqStar_le : qStar ≤ EInfStar / 2)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hρX_pos : 0 < (ρX (linfClosedBall xStar (outerRadius E yBar xStar R0 qStar))).toReal) :
    ‖xStar - outerConsensus E α β ρX ρY‖ ≤
      (2 * qStar) ^ nu / etaStar +
        Real.exp (-α * qStar) /
          (ρX (linfClosedBall xStar (outerRadius E yBar xStar R0 qStar))).toReal *
          ∫ x, ‖x - xStar‖ ∂ρX +
        outerPerturbConst α cLow cHigh L cBar2 M4 *
          Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX) := by
  have hIntX := integrable_norm_of_integrable_sq (hX4.integrable one_le_two)
  calc ‖xStar - outerConsensus E α β ρX ρY‖
      = ‖(xStar - exactOuterConsensus E yBar α ρX) +
          (exactOuterConsensus E yBar α ρX - outerConsensus E α β ρX ρY)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖xStar - exactOuterConsensus E yBar α ρX‖ +
          ‖exactOuterConsensus E yBar α ρX - outerConsensus E α β ρX ρY‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
        (norm_xStar_sub_exactOuterConsensus_le h hIntX hqStar hqStar_le hα hρX_pos)
        (norm_exactOuterConsensus_sub_outerConsensus_le h hX4 hIntY hM4 hα hβ)

end LandscapePerturbation

end OuterPerturbation

/-! ### Integrated $L^2$ and Pointwise Inner-Consensus Bounds -/

section IntegratedBounds

private lemma integrable_norm_sub_sq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (h2 : MemLp (fun z ↦ ‖z‖) 2 μ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖z - z₀‖ ^ 2) μ := by
  have hdom : Integrable (fun z ↦ 2 * ‖z‖ ^ 2 + 2 * ‖z₀‖ ^ 2) μ :=
    (h2.integrable_sq.const_mul 2).add (integrable_const (2 * ‖z₀‖ ^ 2))
  refine Integrable.mono' hdom
    ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le z z₀
  nlinarith [sq_nonneg (‖z‖ - ‖z₀‖), norm_nonneg (z - z₀), norm_nonneg z, norm_nonneg z₀]

section LandscapeIntegrated

variable {d : ℕ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {xStar yStar : EuclideanSpace ℝ (Fin d)}
  {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
  (h : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
    EInfStar etaStar)
include h

private lemma norm_yBar_sub_innerConsensus_le_of_unif_mass
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hY2 : MemLp (fun y ↦ ‖y‖) 2 ρY)
    {q β mY : ℝ} (hq : 0 < q) (hq_le : q ≤ EInf / 2) (hβ : 0 < β) (hmY_pos : 0 < mY)
    (hmY : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
      mY ≤ (ρY (linfClosedBall yB (innerRadius E yBar R0 q))).toReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖yBar x - innerConsensus E β ρY x‖ ≤
      (2 * q) ^ nu / eta +
        Real.exp (-β * q) / mY *
          (Real.sqrt (∫ y, ‖y - yStar‖ ^ 2 ∂ρY) + cBar1 * ‖x - xStar‖) := by
  have hIntY : Integrable (fun y ↦ ‖y‖) ρY := hY2.integrable one_le_two
  have hm_x := hmY (yBar x) (h.norm_yBar_le x)
  have hlap := norm_yBar_sub_innerConsensus_le h.toIsInnerMinMaxLandscape hIntY hq hq_le hβ
    (lt_of_lt_of_le hmY_pos hm_x)
  have hdiv : Real.exp (-β * q) /
      (ρY (linfClosedBall (yBar x) (innerRadius E yBar R0 q))).toReal ≤
      Real.exp (-β * q) / mY :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hmY_pos hm_x
  have hInt_yStar : Integrable (fun y ↦ ‖y - yStar‖) ρY := integrable_norm_sub hIntY yStar
  have hyB : ∫ y, ‖y - yBar x‖ ∂ρY ≤
      Real.sqrt (∫ y, ‖y - yStar‖ ^ 2 ∂ρY) + cBar1 * ‖x - xStar‖ := by
    have hpt : ∀ y, ‖y - yBar x‖ ≤ ‖y - yStar‖ + cBar1 * ‖x - xStar‖ := fun y ↦ by
      have hlip : ‖yStar - yBar x‖ ≤ cBar1 * ‖x - xStar‖ := by
        rw [← h.yBar_xStar, norm_sub_rev (yBar xStar)]; exact h.lip_yBar x xStar
      calc ‖y - yBar x‖ = ‖(y - yStar) + (yStar - yBar x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - yStar‖ + ‖yStar - yBar x‖ := norm_add_le _ _
        _ ≤ ‖y - yStar‖ + cBar1 * ‖x - xStar‖ := add_le_add le_rfl hlip
    have h1 : ∫ y, ‖y - yBar x‖ ∂ρY ≤ ∫ y, (‖y - yStar‖ + cBar1 * ‖x - xStar‖) ∂ρY :=
      integral_mono (integrable_norm_sub hIntY (yBar x)) (hInt_yStar.add (integrable_const _)) hpt
    rw [integral_add hInt_yStar (integrable_const _)] at h1
    have hc : ∫ _y, cBar1 * ‖x - xStar‖ ∂ρY = cBar1 * ‖x - xStar‖ := by simp
    have hcs := integral_le_sqrt_integral_sq hInt_yStar (integrable_norm_sub_sq hY2 yStar)
    linarith
  exact hlap.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right hdiv (integral_nonneg fun _ ↦ norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hyB (div_nonneg (Real.exp_pos _).le hmY_pos.le))))

/-- Integrated $L^2(\rho_X)$ bound on `‖yBar x - innerConsensus E β ρY x‖` from a uniform
positive lower bound `mY` on `ρY (linfClosedBall yB r)` over `‖yB‖ ≤ cBar2`. -/
theorem integral_sq_yBar_sub_innerConsensus_le
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hX2 : MemLp (fun x ↦ ‖x‖) 2 ρX) (hY2 : MemLp (fun y ↦ ‖y‖) 2 ρY)
    {q β mY : ℝ} (hq : 0 < q) (hq_le : q ≤ EInf / 2) (hβ : 0 < β) (hmY_pos : 0 < mY)
    (hmY : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
      mY ≤ (ρY (linfClosedBall yB (innerRadius E yBar R0 q))).toReal) :
    Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX) ≤
      (2 * q) ^ nu / eta +
        Real.exp (-β * q) / mY *
          (Real.sqrt (∫ y, ‖y - yStar‖ ^ 2 ∂ρY) +
            cBar1 * Real.sqrt (∫ x, ‖x - xStar‖ ^ 2 ∂ρX)) := by
  have hIntX : Integrable (fun x ↦ ‖x‖) ρX := hX2.integrable one_le_two
  have hIntY : Integrable (fun y ↦ ‖y‖) ρY := hY2.integrable one_le_two
  set A : ℝ :=
    (2 * q) ^ nu / eta + Real.exp (-β * q) / mY * Real.sqrt (∫ y, ‖y - yStar‖ ^ 2 ∂ρY)
  set B : ℝ := Real.exp (-β * q) / mY * cBar1
  have hA_nn : 0 ≤ A :=
    add_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) nu) h.eta_pos.le) (by positivity)
  have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg (Real.exp_pos _).le hmY_pos.le) h.cBar1_pos.le
  have hpt : ∀ x, ‖yBar x - innerConsensus E β ρY x‖ ≤ A + B * ‖x - xStar‖ := fun x ↦
    (norm_yBar_sub_innerConsensus_le_of_unif_mass h hY2 hq hq_le hβ hmY_pos hmY x).trans_eq
      (by dsimp [A, B]; ring)
  have hB2_int : Integrable (fun x ↦ (B * ‖x - xStar‖) ^ 2) ρX := by
    have hEq : (fun x ↦ (B * ‖x - xStar‖) ^ 2) = fun x ↦ B ^ 2 * ‖x - xStar‖ ^ 2 :=
      funext fun x ↦ by ring
    rw [hEq]; exact (integrable_norm_sub_sq hX2 xStar).const_mul (B ^ 2)
  have hAB_int : Integrable (fun x ↦ A * (B * ‖x - xStar‖)) ρX := by
    have hEq : (fun x ↦ A * (B * ‖x - xStar‖)) = fun x ↦ (A * B) * ‖x - xStar‖ :=
      funext fun x ↦ by ring
    rw [hEq]; exact (integrable_norm_sub hIntX xStar).const_mul (A * B)
  have hsq_int : ∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX ≤
      ∫ x, (A + B * ‖x - xStar‖) ^ 2 ∂ρX :=
    integral_mono (integrable_yBar_sub_innerConsensus_sq h hIntY hβ.le)
      (integrable_add_sq (integrable_const (A ^ 2)) hB2_int hAB_int) fun x ↦
      sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (hpt x)
  calc Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX)
      ≤ Real.sqrt (∫ x, (A + B * ‖x - xStar‖) ^ 2 ∂ρX) := Real.sqrt_le_sqrt hsq_int
    _ ≤ Real.sqrt (∫ _x, A ^ 2 ∂ρX) + Real.sqrt (∫ x, (B * ‖x - xStar‖) ^ 2 ∂ρX) :=
        sqrt_integral_add_sq_le (integrable_const (A ^ 2)) hB2_int hAB_int
    _ = A + B * Real.sqrt (∫ x, ‖x - xStar‖ ^ 2 ∂ρX) := by
        rw [sqrt_integral_const_mul_sq hB_nn]; simp [Real.sqrt_sq hA_nn]
    _ = (2 * q) ^ nu / eta +
          Real.exp (-β * q) / mY *
            (Real.sqrt (∫ y, ‖y - yStar‖ ^ 2 ∂ρY) +
              cBar1 * Real.sqrt (∫ x, ‖x - xStar‖ ^ 2 ∂ρX)) := by dsimp [A, B]; ring

/-- $L^2(\rho_X)$ triangle inequality bounding `‖yStar - innerConsensus E β ρY x‖` in terms of
`‖x - xStar‖` and `‖yBar x - innerConsensus E β ρY x‖`. -/
theorem integral_sq_yStar_sub_innerConsensus_le
    {ρX ρY : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρX] [IsProbabilityMeasure ρY]
    (hX2 : MemLp (fun x ↦ ‖x‖) 2 ρX) (hIntY : Integrable (fun y ↦ ‖y‖) ρY)
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.sqrt (∫ x, ‖yStar - innerConsensus E β ρY x‖ ^ 2 ∂ρX) ≤
      cBar1 * Real.sqrt (∫ x, ‖x - xStar‖ ^ 2 ∂ρX) +
        Real.sqrt (∫ x, ‖yBar x - innerConsensus E β ρY x‖ ^ 2 ∂ρX) := by
  have hIntX : Integrable (fun x ↦ ‖x‖) ρX := hX2.integrable one_le_two
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖yBar x - innerConsensus E β ρY x‖
  have hg2_int : Integrable (fun x ↦ g x ^ 2) ρX := integrable_yBar_sub_innerConsensus_sq h hIntY hβ
  have hf2_int : Integrable (fun x ↦ (cBar1 * ‖x - xStar‖) ^ 2) ρX := by
    have hEq : (fun x ↦ (cBar1 * ‖x - xStar‖) ^ 2) = fun x ↦ cBar1 ^ 2 * ‖x - xStar‖ ^ 2 :=
      funext fun x ↦ by ring
    rw [hEq]; exact (integrable_norm_sub_sq hX2 xStar).const_mul (cBar1 ^ 2)
  have hfg_int : Integrable (fun x ↦ (cBar1 * ‖x - xStar‖) * g x) ρX :=
    integrable_mul_of_continuous_nonneg_le ((integrable_norm_sub hIntX xStar).const_mul cBar1)
      (fun _ ↦ mul_nonneg h.cBar1_pos.le (norm_nonneg _))
      (((continuous_yBar_of_landscape h).sub
        (continuous_innerConsensus h.continuous_E h.cLow_le h.le_cHigh hIntY hβ)).norm)
      (fun _ ↦ norm_nonneg _) (norm_yBar_sub_innerConsensus_le_const h hIntY hβ)
  have hrhs_int : Integrable (fun x ↦ (cBar1 * ‖x - xStar‖ + g x) ^ 2) ρX :=
    integrable_add_sq hf2_int hg2_int hfg_int
  have hpt : ∀ x, ‖yStar - innerConsensus E β ρY x‖ ≤ cBar1 * ‖x - xStar‖ + g x := fun x ↦ by
    have hlip : ‖yStar - yBar x‖ ≤ cBar1 * ‖x - xStar‖ := by
      rw [← h.yBar_xStar, norm_sub_rev (yBar xStar)]; exact h.lip_yBar x xStar
    calc ‖yStar - innerConsensus E β ρY x‖
        = ‖(yStar - yBar x) + (yBar x - innerConsensus E β ρY x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖yStar - yBar x‖ + g x := norm_add_le _ _
      _ ≤ cBar1 * ‖x - xStar‖ + g x := add_le_add hlip le_rfl
  have hlhs_int : Integrable (fun x ↦ ‖yStar - innerConsensus E β ρY x‖ ^ 2) ρX :=
    Integrable.mono' hrhs_int
      ((continuous_const.sub
        (continuous_innerConsensus h.continuous_E h.cLow_le h.le_cHigh hIntY hβ)).norm.pow
        2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq₀ (norm_nonneg _)
          (add_nonneg (mul_nonneg h.cBar1_pos.le (norm_nonneg _)) (norm_nonneg _)) |>.mpr (hpt x))
  have hsq_le : ∫ x, ‖yStar - innerConsensus E β ρY x‖ ^ 2 ∂ρX ≤
      ∫ x, (cBar1 * ‖x - xStar‖ + g x) ^ 2 ∂ρX :=
    integral_mono hlhs_int hrhs_int fun x ↦
      sq_le_sq₀ (norm_nonneg _)
        (add_nonneg (mul_nonneg h.cBar1_pos.le (norm_nonneg _)) (norm_nonneg _)) |>.mpr (hpt x)
  calc Real.sqrt (∫ x, ‖yStar - innerConsensus E β ρY x‖ ^ 2 ∂ρX)
      ≤ Real.sqrt (∫ x, (cBar1 * ‖x - xStar‖ + g x) ^ 2 ∂ρX) := Real.sqrt_le_sqrt hsq_le
    _ ≤ Real.sqrt (∫ x, (cBar1 * ‖x - xStar‖) ^ 2 ∂ρX) + Real.sqrt (∫ x, g x ^ 2 ∂ρX) :=
        sqrt_integral_add_sq_le hf2_int hg2_int hfg_int
    _ = cBar1 * Real.sqrt (∫ x, ‖x - xStar‖ ^ 2 ∂ρX) + Real.sqrt (∫ x, g x ^ 2 ∂ρX) := by
        rw [sqrt_integral_const_mul_sq h.cBar1_pos.le]

/-- Pointwise bound on `‖yStar - innerConsensus E β ρY x‖` uniformly over
`x ∈ linfClosedBall xStar R0`. -/
theorem norm_yStar_sub_innerConsensus_le_on_ball
    {ρY : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρY]
    (hY2 : MemLp (fun y ↦ ‖y‖) 2 ρY)
    {q β mY : ℝ} (hq : 0 < q) (hq_le : q ≤ EInf / 2) (hβ : 0 < β) (hmY_pos : 0 < mY)
    (hmY : ∀ yB : EuclideanSpace ℝ (Fin d), ‖yB‖ ≤ cBar2 →
      mY ≤ (ρY (linfClosedBall yB (innerRadius E yBar R0 q))).toReal) :
    ∀ x ∈ linfClosedBall xStar R0,
      ‖yStar - innerConsensus E β ρY x‖ ≤
        cBar1 * Real.sqrt d * R0 + (2 * q) ^ nu / eta +
          Real.exp (-β * q) / mY *
            (Real.sqrt (∫ y, ‖y - yStar‖ ^ 2 ∂ρY) + cBar1 * Real.sqrt d * R0) := by
  intro x hx
  have hx_norm := norm_sub_le_of_mem_linfClosedBall h.R0_pos.le hx
  have hmul : cBar1 * ‖x - xStar‖ ≤ cBar1 * Real.sqrt d * R0 :=
    (mul_le_mul_of_nonneg_left hx_norm h.cBar1_pos.le).trans_eq (by ring)
  have hlip : ‖yStar - yBar x‖ ≤ cBar1 * Real.sqrt d * R0 := by
    rw [← h.yBar_xStar, norm_sub_rev (yBar xStar)]; exact (h.lip_yBar x xStar).trans hmul
  have h2 := (norm_yBar_sub_innerConsensus_le_of_unif_mass h hY2 hq hq_le hβ hmY_pos hmY x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul)
      (div_nonneg (Real.exp_pos _).le hmY_pos.le)))
  have htri : ‖yStar - innerConsensus E β ρY x‖ ≤
      ‖yStar - yBar x‖ + ‖yBar x - innerConsensus E β ρY x‖ := by
    rw [← sub_add_sub_cancel yStar (yBar x)]; exact norm_add_le _ _
  linarith

end LandscapeIntegrated

end IntegratedBounds

end Papers.arxiv_2407_17373
