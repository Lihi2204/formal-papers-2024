module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_03409.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Limit Cycles, Radial Equilibria, and Global Forward Flow of the Bistable Oscillator

This module formalizes the radial equilibria, limit cycles $\mathcal{C}_1, \mathcal{C}_2$,
periodic circular orbits, and global forward well-posedness of the planar bistable oscillator from
Sections II and III-A of Yuzhen Qin, Ahmed El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and
Marcel van Gerven, *"Analytical Characterization of Epileptic Dynamics in a Bistable System"*
(`arXiv:2404.03409v1`):

1. **Bifurcation parameters $\gamma_\mu$, $\gamma_0$ and limit cycles $\mathcal{C}_1,
   \mathcal{C}_2$** (`bistableGamma`, `bistableGammaZero`, `outerLimitCycle`,
   `innerLimitCycle`): squared radii $a \pm \gamma_0$, root factorization of `radialGain`, and
   exact classification of nonnegative equilibria of the radial ODE across all four parameter
   regimes of $\sigma$.
2. **Explicit circular periodic orbits** (`limitCycleOrbit`, `periodic_limitCycleOrbit`,
   `hasDerivAt_limitCycleOrbit_outer`, `hasDerivAt_limitCycleOrbit_inner`): exact solutions on
   $\mathcal{C}_1$ and $\mathcal{C}_2$ with period $2\pi / \omega$.
3. **Barrier invariance and global forward flow** (`le_of_hasDerivWithinAt_nonpos_above_barrier`,
   `ge_of_hasDerivWithinAt_nonneg_below_barrier`, `bistableFlow`,
   `isGlobalForwardODESol_bistableFlow`, `eqOn_bistableFlow_of_isGlobalForwardODESol`):
   $C^1$ regularity, local Lipschitz continuity, compact Lyapunov trapping, and unique global
   forward existence on $[0, \infty)$ for all $a, b > 0$.

## Main declarations (in `Papers.arxiv_2404_03409`)

* `bistableGamma`, `bistableGammaZero`, `outerLimitCycle`, `innerLimitCycle`,
  `radialGain_eq_mul_roots`, `radialGain_sub_bistableGamma`
* `radialRHS_eq_zero_iff_of_lt_neg_sq`, `radialRHS_eq_zero_iff_of_eq_neg_sq`,
  `radialRHS_eq_zero_iff_of_bistable`, `radialRHS_eq_zero_iff_of_nonneg`
* `limitCycleOrbit`, `periodic_limitCycleOrbit`, `hasDerivAt_limitCycleOrbit_outer`,
  `hasDerivAt_limitCycleOrbit_inner`
* `le_of_hasDerivWithinAt_nonpos_above_barrier`, `ge_of_hasDerivWithinAt_nonneg_below_barrier`,
  `contDiff_bistableVectorField`, `locallyLipschitz_bistableVectorField`,
  `exists_isGlobalForwardODESol_bistableVectorField`, `bistableFlow`,
  `isGlobalForwardODESol_bistableFlow`, `eqOn_bistableFlow_of_isGlobalForwardODESol`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section II, Radial equilibria and limit cycles $\mathcal{C}_1, \mathcal{C}_2$ (lines 142–151,
  164): `bistableGamma`, `bistableGammaZero`, `outerLimitCycle`, `innerLimitCycle`,
  `radialRHS_eq_zero_iff_of_bistable`, `limitCycleOrbit`, `periodic_limitCycleOrbit`.
* Section III-A, Global solution map $\phi(t, z)$ (line 177): `bistableFlow`,
  `isGlobalForwardODESol_bistableFlow`, `eqOn_bistableFlow_of_isGlobalForwardODESol`.
* Section III-B, Radial gain evaluation $f(a - \gamma_\mu) = \mu \sigma$ (line 306):
  `radialGain_sub_bistableGamma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Parameters $\gamma_\mu$, $\gamma_0$, Limit Cycles, and Radial Equilibria -/

/-- Parameter $\gamma_\mu := \sqrt{a^2 + (1 - \mu)\sigma / b}$ governing the sub-separatrix ball
radii $a - \gamma_\mu$. -/
noncomputable def bistableGamma (a b σ μ : ℝ) : ℝ := √(a ^ 2 + (1 - μ) * σ / b)

/-- Parameter $\gamma_0 := \sqrt{a^2 + \sigma / b}$ defining the squared radii $a \pm \gamma_0$ of
the outer and inner limit cycles $\mathcal{C}_1$ and $\mathcal{C}_2$. -/
noncomputable def bistableGammaZero (a b σ : ℝ) : ℝ := √(a ^ 2 + σ / b)

/-- Defining equality for `bistableGamma`. -/
theorem bistableGamma_def (a b σ μ : ℝ) :
    bistableGamma a b σ μ = √(a ^ 2 + (1 - μ) * σ / b) := rfl

/-- Defining equality for `bistableGammaZero`. -/
theorem bistableGammaZero_def (a b σ : ℝ) :
    bistableGammaZero a b σ = √(a ^ 2 + σ / b) := rfl

@[simp]
theorem bistableGamma_zero (a b σ : ℝ) :
    bistableGamma a b σ 0 = bistableGammaZero a b σ := by
  simp [bistableGamma, bistableGammaZero]

@[simp]
theorem bistableGamma_one_eq_abs (a b σ : ℝ) : bistableGamma a b σ 1 = |a| := by
  simp [bistableGamma, Real.sqrt_sq_eq_abs]

theorem bistableGamma_one {a : ℝ} (ha : 0 ≤ a) (b σ : ℝ) : bistableGamma a b σ 1 = a := by
  rw [bistableGamma_one_eq_abs, abs_of_nonneg ha]

theorem bistableGammaZero_nonneg (a b σ : ℝ) : 0 ≤ bistableGammaZero a b σ :=
  Real.sqrt_nonneg _

theorem bistableGamma_nonneg (a b σ μ : ℝ) : 0 ≤ bistableGamma a b σ μ :=
  Real.sqrt_nonneg _

/-- The outer limit cycle $\mathcal{C}_1 := \{z \in \mathbb{R}^2 : \|z\|^2 = a + \gamma_0\}$. -/
def outerLimitCycle (a b σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ‖z‖ ^ 2 = a + bistableGammaZero a b σ}

/-- The inner limit cycle (separatrix)
$\mathcal{C}_2 := \{z \in \mathbb{R}^2 : \|z\|^2 = a - \gamma_0\}$. -/
def innerLimitCycle (a b σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ‖z‖ ^ 2 = a - bistableGammaZero a b σ}

/-- Defining equality for `outerLimitCycle`. -/
theorem outerLimitCycle_def (a b σ : ℝ) :
    outerLimitCycle a b σ = {z | ‖z‖ ^ 2 = a + bistableGammaZero a b σ} := rfl

/-- Defining equality for `innerLimitCycle`. -/
theorem innerLimitCycle_def (a b σ : ℝ) :
    innerLimitCycle a b σ = {z | ‖z‖ ^ 2 = a - bistableGammaZero a b σ} := rfl

@[simp, grind =]
theorem mem_outerLimitCycle_iff {a b σ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ outerLimitCycle a b σ ↔ ‖z‖ ^ 2 = a + bistableGammaZero a b σ := Iff.rfl

@[simp, grind =]
theorem mem_innerLimitCycle_iff {a b σ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ innerLimitCycle a b σ ↔ ‖z‖ ^ 2 = a - bistableGammaZero a b σ := Iff.rfl

/-- When `b > 0` and `-a ^ 2 * b ≤ σ`, `bistableGammaZero a b σ ^ 2 = a ^ 2 + σ / b`. -/
theorem bistableGammaZero_sq {a b σ : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) :
    bistableGammaZero a b σ ^ 2 = a ^ 2 + σ / b := by
  refine Real.sq_sqrt ?_
  have hdiv : -a ^ 2 ≤ σ / b := by
    rw [le_div_iff₀ hb]
    linarith
  linarith

/-- When `b > 0` and `-a ^ 2 * b ≤ (1 - μ) * σ`,
`bistableGamma a b σ μ ^ 2 = a ^ 2 + (1 - μ) * σ / b`. -/
theorem bistableGamma_sq {a b σ μ : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b ≤ (1 - μ) * σ) :
    bistableGamma a b σ μ ^ 2 = a ^ 2 + (1 - μ) * σ / b := by
  refine Real.sq_sqrt ?_
  have hdiv : -a ^ 2 ≤ (1 - μ) * σ / b := by
    rw [le_div_iff₀ hb]
    linarith
  linarith

/-- At the saddle-node threshold `σ = -a ^ 2 * b` (`b > 0`), `bistableGammaZero` vanishes. -/
theorem bistableGammaZero_neg_sq_mul {a b : ℝ} (hb : 0 < b) :
    bistableGammaZero a b (-a ^ 2 * b) = 0 := by
  unfold bistableGammaZero
  rw [mul_div_cancel_right₀ _ hb.ne', add_neg_cancel, Real.sqrt_zero]

/-- In the regime `b > 0` and `-a ^ 2 * b < σ`, `0 < bistableGammaZero a b σ`. -/
theorem bistableGammaZero_pos {a b σ : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b < σ) :
    0 < bistableGammaZero a b σ := by
  unfold bistableGammaZero
  refine Real.sqrt_pos.mpr ?_
  have hdiv : -a ^ 2 < σ / b := by
    rw [lt_div_iff₀ hb]
    linarith
  linarith

/-- When `a > 0`, `b > 0`, and `σ < 0`, `bistableGammaZero a b σ < a`. -/
theorem bistableGammaZero_lt_a {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ < 0) :
    bistableGammaZero a b σ < a := by
  unfold bistableGammaZero
  rcases le_or_gt 0 (a ^ 2 + σ / b) with hnn | hneg
  · calc √(a ^ 2 + σ / b) < √(a ^ 2) :=
          Real.sqrt_lt_sqrt hnn (by linarith [div_neg_of_neg_of_pos hσ hb])
      _ = a := Real.sqrt_sq ha.le
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]
    exact ha

/-- When `a ≥ 0`, `b > 0`, and `σ ≤ 0`, `bistableGammaZero a b σ ≤ a`. -/
theorem bistableGammaZero_le_a {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : σ ≤ 0) :
    bistableGammaZero a b σ ≤ a := by
  unfold bistableGammaZero
  calc √(a ^ 2 + σ / b) ≤ √(a ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [div_nonpos_of_nonpos_of_nonneg hσ hb.le])
    _ = a := Real.sqrt_sq ha

/-- When `a > 0`, `b > 0`, and `σ < 0`, `0 < a - bistableGammaZero a b σ`. -/
theorem sub_bistableGammaZero_pos {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ < 0) :
    0 < a - bistableGammaZero a b σ :=
  sub_pos.mpr (bistableGammaZero_lt_a ha hb hσ)

/-- When `a ≥ 0`, `b > 0`, and `σ ≤ 0`, `0 ≤ a - bistableGammaZero a b σ`. -/
theorem sub_bistableGammaZero_nonneg {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : σ ≤ 0) :
    0 ≤ a - bistableGammaZero a b σ :=
  sub_nonneg.mpr (bistableGammaZero_le_a ha hb hσ)

/-- When `a > 0`, `0 < a + bistableGammaZero a b σ`. -/
theorem add_bistableGammaZero_pos {a : ℝ} (ha : 0 < a) (b σ : ℝ) :
    0 < a + bistableGammaZero a b σ :=
  add_pos_of_pos_of_nonneg ha (bistableGammaZero_nonneg a b σ)

/-- When `b > 0` and `-a ^ 2 * b < (1 - μ) * σ`, `0 < bistableGamma a b σ μ`. -/
theorem bistableGamma_pos {a b σ μ : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b < (1 - μ) * σ) :
    0 < bistableGamma a b σ μ := by
  unfold bistableGamma
  refine Real.sqrt_pos.mpr ?_
  have hdiv : -a ^ 2 < (1 - μ) * σ / b := by
    rw [lt_div_iff₀ hb]
    linarith
  linarith

/-- When `a > 0`, `b > 0`, `σ < 0`, and `μ < 1`, `bistableGamma a b σ μ < a`. -/
theorem bistableGamma_lt_a {a b σ μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ < 0) (hμ : μ < 1) :
    bistableGamma a b σ μ < a := by
  unfold bistableGamma
  have hmul_neg : (1 - μ) * σ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hμ) hσ
  rcases le_or_gt 0 (a ^ 2 + (1 - μ) * σ / b) with hnn | hneg
  · calc √(a ^ 2 + (1 - μ) * σ / b) < √(a ^ 2) :=
          Real.sqrt_lt_sqrt hnn (by linarith [div_neg_of_neg_of_pos hmul_neg hb])
      _ = a := Real.sqrt_sq ha.le
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]
    exact ha

/-- When `a > 0`, `b > 0`, `σ < 0`, and `μ < 1`, `0 < a - bistableGamma a b σ μ`. -/
theorem sub_bistableGamma_pos {a b σ μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ < 0) (hμ : μ < 1) :
    0 < a - bistableGamma a b σ μ :=
  sub_pos.mpr (bistableGamma_lt_a ha hb hσ hμ)

/-- Root factorization of `radialGain`: when `b > 0` and `-a ^ 2 * b ≤ σ`,
$$f(\eta) = -b (\eta - (a - \gamma_0)) (\eta - (a + \gamma_0)).$$ -/
theorem radialGain_eq_mul_roots {a b σ η : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) :
    radialGain a b σ η =
      -b * (η - (a - bistableGammaZero a b σ)) * (η - (a + bistableGammaZero a b σ)) := by
  have hsq := bistableGammaZero_sq hb hσ
  have hb0 : b ≠ 0 := hb.ne'
  calc radialGain a b σ η
      = σ + a ^ 2 * b - b * (η - a) ^ 2 := radialGain_eq_complete_sq a b σ η
    _ = b * (a ^ 2 + σ / b) - b * (η - a) ^ 2 := by
        field_simp [hb0]
        ring
    _ = b * bistableGammaZero a b σ ^ 2 - b * (η - a) ^ 2 := by rw [hsq]
    _ = -b * (η - (a - bistableGammaZero a b σ)) * (η - (a + bistableGammaZero a b σ)) := by ring

/-- At the outer limit-cycle squared radius $\eta = a + \gamma_0$ (`b > 0`, `-a ^ 2 * b ≤ σ`),
`radialGain a b σ (a + bistableGammaZero a b σ) = 0`. -/
theorem radialGain_add_bistableGammaZero {a b σ : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) :
    radialGain a b σ (a + bistableGammaZero a b σ) = 0 := by
  rw [radialGain_eq_mul_roots hb hσ, sub_self, mul_zero]

/-- At the inner limit-cycle squared radius $\eta = a - \gamma_0$ (`b > 0`, `-a ^ 2 * b ≤ σ`),
`radialGain a b σ (a - bistableGammaZero a b σ) = 0`. -/
theorem radialGain_sub_bistableGammaZero {a b σ : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) :
    radialGain a b σ (a - bistableGammaZero a b σ) = 0 := by
  rw [radialGain_eq_mul_roots hb hσ, sub_self, mul_zero, zero_mul]

/-- At $\eta = a - \gamma_\mu$ (`b > 0`, `-a ^ 2 * b ≤ (1 - μ) * σ`), the radial gain evaluates to
$f(a - \gamma_\mu) = \mu \sigma$. -/
theorem radialGain_sub_bistableGamma {a b σ μ : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ (1 - μ) * σ) :
    radialGain a b σ (a - bistableGamma a b σ μ) = μ * σ := by
  have hsq := bistableGamma_sq hb hσ
  have hb0 : b ≠ 0 := hb.ne'
  calc radialGain a b σ (a - bistableGamma a b σ μ)
      = σ + a ^ 2 * b - b * (a - bistableGamma a b σ μ - a) ^ 2 :=
        radialGain_eq_complete_sq a b σ (a - bistableGamma a b σ μ)
    _ = σ + a ^ 2 * b - b * bistableGamma a b σ μ ^ 2 := by ring
    _ = σ + a ^ 2 * b - b * (a ^ 2 + (1 - μ) * σ / b) := by rw [hsq]
    _ = μ * σ := by
        field_simp [hb0]
        ring

/-- When `b > 0` and `-a ^ 2 * b ≤ σ`, `radialGain a b σ η = 0` if and only if
`η = a - bistableGammaZero a b σ` or `η = a + bistableGammaZero a b σ`. -/
theorem radialGain_eq_zero_iff {a b σ η : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) :
    radialGain a b σ η = 0 ↔
      η = a - bistableGammaZero a b σ ∨ η = a + bistableGammaZero a b σ := by
  rw [radialGain_eq_mul_roots hb hσ, mul_eq_zero, mul_eq_zero]
  have hnb : -b ≠ 0 := neg_ne_zero.mpr hb.ne'
  simp [hnb, sub_eq_zero]

/-- In the subcritical regime `σ < -a ^ 2 * b` (`b > 0`), `radialGain a b σ η < 0` for all `η`. -/
theorem radialGain_neg_of_lt_neg_sq {a b σ : ℝ} (hb : 0 < b) (hσ : σ < -a ^ 2 * b) (η : ℝ) :
    radialGain a b σ η < 0 := by
  rw [radialGain_eq_complete_sq]
  have hnonneg : 0 ≤ b * (η - a) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  linarith

/-- **Radial equilibrium classification in the subcritical regime `σ < -a ^ 2 * b`** (`b > 0`):
`r = 0` is the unique radial equilibrium. -/
theorem radialRHS_eq_zero_iff_of_lt_neg_sq {a b σ r : ℝ} (hb : 0 < b) (hσ : σ < -a ^ 2 * b) :
    radialRHS a b σ r = 0 ↔ r = 0 := by
  rw [radialRHS_eq_mul_radialGain, mul_eq_zero]
  exact or_iff_left (radialGain_neg_of_lt_neg_sq hb hσ (r ^ 2)).ne

/-- **Radial equilibrium classification at `σ = -a ^ 2 * b`** (`a ≥ 0`, `b > 0`): the nonnegative
radial equilibria are `r = 0` and `r = √(a + bistableGammaZero a b σ)`. -/
theorem radialRHS_eq_zero_iff_of_eq_neg_sq {a b σ r : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hσ : σ = -a ^ 2 * b) (hr : 0 ≤ r) :
    radialRHS a b σ r = 0 ↔ r = 0 ∨ r = √(a + bistableGammaZero a b σ) := by
  subst hσ
  rw [radialRHS_eq_mul_radialGain, mul_eq_zero,
    radialGain_eq_zero_iff hb le_rfl, bistableGammaZero_neg_sq_mul hb, sub_zero, add_zero, or_self]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.sq_sqrt ha]⟩
  rw [← Real.sqrt_sq hr, h]

/-- **Radial equilibrium classification in the bistable regime `-a ^ 2 * b < σ < 0`**
(`a > 0`, `b > 0`): the nonnegative radial equilibria are `r = 0`,
`r = √(a - bistableGammaZero a b σ)`, and `r = √(a + bistableGammaZero a b σ)`. -/
theorem radialRHS_eq_zero_iff_of_bistable {a b σ r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hr : 0 ≤ r) :
    radialRHS a b σ r = 0 ↔
      r = 0 ∨ r = √(a - bistableGammaZero a b σ) ∨ r = √(a + bistableGammaZero a b σ) := by
  rw [radialRHS_eq_mul_radialGain, mul_eq_zero, radialGain_eq_zero_iff hb hσ_low.le]
  have hsub_pos := sub_bistableGammaZero_pos ha hb hσ_high
  have hadd_pos := add_bistableGammaZero_pos ha b σ
  refine or_congr_right (or_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · rw [← Real.sqrt_sq hr, h]
  · rw [h, Real.sq_sqrt hsub_pos.le]
  · rw [← Real.sqrt_sq hr, h]
  · rw [h, Real.sq_sqrt hadd_pos.le]

/-- **Radial equilibrium classification in the supercritical regime `0 ≤ σ`** (`a ≥ 0`, `b > 0`):
the nonnegative radial equilibria are `r = 0` and `r = √(a + bistableGammaZero a b σ)`. -/
theorem radialRHS_eq_zero_iff_of_nonneg {a b σ r : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 ≤ σ) (hr : 0 ≤ r) :
    radialRHS a b σ r = 0 ↔ r = 0 ∨ r = √(a + bistableGammaZero a b σ) := by
  have hσ_low : -a ^ 2 * b ≤ σ := by
    have : 0 ≤ a ^ 2 * b := mul_nonneg (sq_nonneg a) hb.le
    linarith
  have hadd_nonneg : 0 ≤ a + bistableGammaZero a b σ :=
    add_nonneg ha (bistableGammaZero_nonneg a b σ)
  have ha_le : a ≤ bistableGammaZero a b σ := by
    unfold bistableGammaZero
    calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ √(a ^ 2 + σ / b) := Real.sqrt_le_sqrt (by linarith [div_nonneg hσ hb.le])
  rw [radialRHS_eq_mul_radialGain, mul_eq_zero, radialGain_eq_zero_iff hb hσ_low]
  constructor
  · rintro (rfl | h | h)
    · exact Or.inl rfl
    · have hr0 : r = 0 := by
        nlinarith [sq_nonneg r]
      exact Or.inl hr0
    · refine Or.inr ?_
      rw [← Real.sqrt_sq hr, h]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Real.sq_sqrt hadd_nonneg))

/-! ## 2. Periodic Circular Orbits -/

/-- Explicit circular limit-cycle trajectory
$t \mapsto \mathrm{col}(r \cos(\omega t + \theta_0), r \sin(\omega t + \theta_0))$ of radius `r`,
angular frequency `ω`, and initial phase `θ₀`. -/
noncomputable def limitCycleOrbit (ω r θ₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarToCartesian r (ω * t + θ₀)

/-- Defining equality for `limitCycleOrbit`. -/
theorem limitCycleOrbit_def (ω r θ₀ t : ℝ) :
    limitCycleOrbit ω r θ₀ t = polarToCartesian r (ω * t + θ₀) := rfl

@[simp]
theorem limitCycleOrbit_zero (ω r θ₀ : ℝ) :
    limitCycleOrbit ω r θ₀ 0 = polarToCartesian r θ₀ := by
  simp [limitCycleOrbit]

@[simp]
theorem norm_limitCycleOrbit_sq (ω r θ₀ t : ℝ) :
    ‖limitCycleOrbit ω r θ₀ t‖ ^ 2 = r ^ 2 :=
  norm_polarToCartesian_sq r (ω * t + θ₀)

/-- For any nonzero frequency `ω ≠ 0`, `limitCycleOrbit ω r θ₀` is periodic with period
`2 * Real.pi / ω`. -/
theorem periodic_limitCycleOrbit {ω : ℝ} (hω : ω ≠ 0) (r θ₀ : ℝ) :
    Function.Periodic (limitCycleOrbit ω r θ₀) (2 * Real.pi / ω) := by
  intro t
  have hphase : ω * (t + 2 * Real.pi / ω) + θ₀ = (ω * t + θ₀) + 2 * Real.pi := by
    field_simp [hω]
    ring
  simp only [limitCycleOrbit_def, polarToCartesian_def, hphase,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Whenever `r` is a radial equilibrium (`radialRHS a b σ r = 0`), `limitCycleOrbit ω r θ₀` is an
exact solution of the planar bistable ODE `bistableVectorField ω a b σ` for all `t : ℝ`. -/
theorem hasDerivAt_limitCycleOrbit_of_radialRHS_eq_zero {ω a b σ r : ℝ}
    (hr : radialRHS a b σ r = 0) (θ₀ t : ℝ) :
    HasDerivAt (limitCycleOrbit ω r θ₀)
      (bistableVectorField ω a b σ (limitCycleOrbit ω r θ₀ t)) t := by
  have hr_deriv : HasDerivAt (fun _ : ℝ ↦ r) (radialRHS a b σ r) t := by
    rw [hr]
    exact hasDerivAt_const t r
  have hθ_deriv : HasDerivAt (fun s : ℝ ↦ ω * s + θ₀) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const θ₀
  exact hasDerivAt_polarToCartesian_of_radial_ode hr_deriv hθ_deriv

/-- For `a ≥ 0`, every point on the outer circular orbit of radius
`√(a + bistableGammaZero a b σ)` lies on `outerLimitCycle a b σ`. -/
theorem limitCycleOrbit_outer_mem_outerLimitCycle {a : ℝ} (ha : 0 ≤ a) (ω b σ θ₀ t : ℝ) :
    limitCycleOrbit ω √(a + bistableGammaZero a b σ) θ₀ t ∈ outerLimitCycle a b σ := by
  rw [mem_outerLimitCycle_iff, norm_limitCycleOrbit_sq]
  exact Real.sq_sqrt (add_nonneg ha (bistableGammaZero_nonneg a b σ))

/-- For `a ≥ 0`, `b > 0`, and `-a ^ 2 * b ≤ σ`, the circular orbit of radius
`√(a + bistableGammaZero a b σ)` satisfies the bistable ODE at every `t : ℝ`. -/
theorem hasDerivAt_limitCycleOrbit_outer {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ) (ω θ₀ t : ℝ) :
    HasDerivAt (limitCycleOrbit ω √(a + bistableGammaZero a b σ) θ₀)
      (bistableVectorField ω a b σ
        (limitCycleOrbit ω √(a + bistableGammaZero a b σ) θ₀ t)) t := by
  refine hasDerivAt_limitCycleOrbit_of_radialRHS_eq_zero ?_ θ₀ t
  rw [radialRHS_eq_mul_radialGain,
    Real.sq_sqrt (add_nonneg ha (bistableGammaZero_nonneg a b σ)),
    radialGain_add_bistableGammaZero hb hσ, mul_zero]

/-- For `a ≥ 0`, `b > 0`, and `σ ≤ 0`, every point on the inner circular orbit of radius
`√(a - bistableGammaZero a b σ)` lies on `innerLimitCycle a b σ`. -/
theorem limitCycleOrbit_inner_mem_innerLimitCycle {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hσ : σ ≤ 0) (ω θ₀ t : ℝ) :
    limitCycleOrbit ω √(a - bistableGammaZero a b σ) θ₀ t ∈ innerLimitCycle a b σ := by
  rw [mem_innerLimitCycle_iff, norm_limitCycleOrbit_sq]
  exact Real.sq_sqrt (sub_bistableGammaZero_nonneg ha hb hσ)

/-- For `a ≥ 0`, `b > 0`, and `-a ^ 2 * b ≤ σ ≤ 0`, the circular orbit of radius
`√(a - bistableGammaZero a b σ)` satisfies the bistable ODE at every `t : ℝ`. -/
theorem hasDerivAt_limitCycleOrbit_inner {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hσ_low : -a ^ 2 * b ≤ σ) (hσ_high : σ ≤ 0) (ω θ₀ t : ℝ) :
    HasDerivAt (limitCycleOrbit ω √(a - bistableGammaZero a b σ) θ₀)
      (bistableVectorField ω a b σ
        (limitCycleOrbit ω √(a - bistableGammaZero a b σ) θ₀ t)) t := by
  refine hasDerivAt_limitCycleOrbit_of_radialRHS_eq_zero ?_ θ₀ t
  rw [radialRHS_eq_mul_radialGain,
    Real.sq_sqrt (sub_bistableGammaZero_nonneg ha hb hσ_high),
    radialGain_sub_bistableGammaZero hb hσ_low, mul_zero]

/-! ## 3. Barrier Invariance and Global Forward Flow `bistableFlow` on `[0, ∞)` -/

/-- The planar bistable vector field `bistableVectorField ω a b σ` is $C^1$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_bistableVectorField (ω a b σ : ℝ) :
    ContDiff ℝ 1 (bistableVectorField ω a b σ) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : ContDiff ℝ 1 p0 := p0.contDiff
  have hp1 : ContDiff ℝ 1 p1 := p1.contDiff
  have hnsq : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ p0 z ^ 2 + p1 z ^ 2) :=
    (hp0.pow 2).add (hp1.pow 2)
  have hgain : ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        σ + 2 * a * b * (p0 z ^ 2 + p1 z ^ 2) - b * (p0 z ^ 2 + p1 z ^ 2) ^ 2) :=
    (contDiff_const.add (contDiff_const.mul hnsq)).sub (contDiff_const.mul (hnsq.pow 2))
  have hx : ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        -ω * p1 z +
          p0 z * (σ + 2 * a * b * (p0 z ^ 2 + p1 z ^ 2) - b * (p0 z ^ 2 + p1 z ^ 2) ^ 2)) :=
    (contDiff_const.mul hp1).add (hp0.mul hgain)
  have hy : ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ω * p0 z +
          p1 z * (σ + 2 * a * b * (p0 z ^ 2 + p1 z ^ 2) - b * (p0 z ^ 2 + p1 z ^ 2) ^ 2)) :=
    (contDiff_const.mul hp0).add (hp1.mul hgain)
  have heq : bistableVectorField ω a b σ =
      fun z ↦
        (-ω * p1 z +
            p0 z * (σ + 2 * a * b * (p0 z ^ 2 + p1 z ^ 2) - b * (p0 z ^ 2 + p1 z ^ 2) ^ 2)) •
          planarCol 1 0 +
        (ω * p0 z +
            p1 z * (σ + 2 * a * b * (p0 z ^ 2 + p1 z ^ 2) - b * (p0 z ^ 2 + p1 z ^ 2) ^ 2)) •
          planarCol 0 1 := by
    ext z i
    rw [bistableVectorField_def, ← planarCol_eq_smul_add_smul]
    rfl
  rw [heq]
  exact (hx.smul contDiff_const).add (hy.smul contDiff_const)

/-- The planar bistable vector field `bistableVectorField ω a b σ` is locally Lipschitz on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitz_bistableVectorField (ω a b σ : ℝ) :
    LocallyLipschitz (bistableVectorField ω a b σ) :=
  (contDiff_bistableVectorField ω a b σ).locallyLipschitz

/-- The planar bistable vector field `bistableVectorField ω a b σ` is locally Lipschitz on any
subset `Ω`. -/
theorem locallyLipschitzOn_bistableVectorField (ω a b σ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    LocallyLipschitzOn Ω (bistableVectorField ω a b σ) :=
  (locallyLipschitz_bistableVectorField ω a b σ).locallyLipschitzOn

/-- **Upper-barrier forward invariance on `[0, T]`**: if `V : ℝ → ℝ` is continuous on `[0, T]`,
starts at `V 0 ≤ B`, and has right-hand derivative `V' s ≤ 0` whenever `B ≤ V s` on `[0, T)`, then
`V t ≤ B` for all `t ∈ [0, T]`. -/
theorem le_of_hasDerivWithinAt_nonpos_above_barrier {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T))
    (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 ≤ B) (hdec : ∀ s ∈ Ico 0 T, B ≤ V s → V' s ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : V t ≤ B := by
  by_contra hnot
  rw [not_le] at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | V s ≤ B}
  have hVt : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hS_closed : IsClosed S := hVt.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, hV0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_lt : t₀ < t :=
    lt_of_le_of_ne ht₀_mem.1.2 (fun h ↦ hnot.not_ge (h ▸ ht₀_mem.2))
  have hgt : ∀ s ∈ Ioc t₀ t, B < V s := fun s hs ↦ by
    by_contra hle
    exact hs.1.not_ge
      (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hge : ∀ s ∈ Ico t₀ t, B ≤ V s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with heq | hlt
    · rw [← heq]
      by_contra hlt_B
      rw [not_le] at hlt_B
      have hcont : ContinuousWithinAt V (Icc t₀ t) t₀ :=
        (hVt t₀ ht₀_mem.1).mono (Icc_subset_Icc ht₀_mem.1.1 le_rfl)
      obtain ⟨δ, hδ, hVδ⟩ :=
        Metric.continuousWithinAt_iff.mp hcont (B - V t₀) (sub_pos.mpr hlt_B)
      let u : ℝ := min t (t₀ + δ / 2)
      have hu_gt : t₀ < u := lt_min ht₀_lt (by linarith)
      have hu_le : u ≤ t := min_le_left t (t₀ + δ / 2)
      have hu_dist : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
        linarith [min_le_right t (t₀ + δ / 2)]
      have hVu := hVδ ⟨hu_gt.le, hu_le⟩ hu_dist
      rw [Real.dist_eq] at hVu
      have hVu_lt : V u < B := by linarith [(abs_lt.mp hVu).2]
      exact (hgt u ⟨hu_gt, hu_le⟩).not_gt hVu_lt
    · exact (hgt s ⟨hlt, hs.2.le⟩).le
  have hle_end := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hVt.mono (Icc_subset_Icc ht₀_mem.1.1 le_rfl))
    (fun s hs ↦ hVd s ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans_le ht.2⟩)
    (fun s hs ↦ by
      simpa using hdec s ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans_le ht.2⟩ (hge s hs))
    ⟨ht₀_lt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle_end
  linarith [ht₀_mem.2]

/-- **Lower-barrier forward invariance on `[0, T]`**: if `V : ℝ → ℝ` is continuous on `[0, T]`,
starts at `B ≤ V 0`, and has right-hand derivative `0 ≤ V' s` whenever `V s ≤ B` on `[0, T)`, then
`B ≤ V t` for all `t ∈ [0, T]`. -/
theorem ge_of_hasDerivWithinAt_nonneg_below_barrier {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T))
    (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : B ≤ V 0) (hinc : ∀ s ∈ Ico 0 T, V s ≤ B → 0 ≤ V' s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : B ≤ V t := by
  have hle := le_of_hasDerivWithinAt_nonpos_above_barrier (V := fun s ↦ -V s)
    (V' := fun s ↦ -V' s) (B := -B) hV.neg (fun s hs ↦ (hVd s hs).neg)
    (neg_le_neg hV0) (fun s hs hBs ↦ neg_nonpos.mpr (hinc s hs (neg_le_neg_iff.mp hBs))) ht
  exact neg_le_neg_iff.mp hle

private lemma radialGain_nonpos_of_ge_bound {a b σ η : ℝ} (hb : 0 < b)
    (hη : a + √(a ^ 2 + |σ| / b) ≤ η) : radialGain a b σ η ≤ 0 := by
  rw [radialGain_eq_complete_sq]
  have hrad_nn : 0 ≤ a ^ 2 + |σ| / b :=
    add_nonneg (sq_nonneg a) (div_nonneg (abs_nonneg σ) hb.le)
  have hsub : √(a ^ 2 + |σ| / b) ≤ η - a := by linarith
  have hsq : a ^ 2 + |σ| / b ≤ (η - a) ^ 2 := by
    calc a ^ 2 + |σ| / b = √(a ^ 2 + |σ| / b) ^ 2 := (Real.sq_sqrt hrad_nn).symm
      _ ≤ (η - a) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg ((Real.sqrt_nonneg _).trans hsub)]
          exact hsub)
  have hmul : b * (a ^ 2 + |σ| / b) ≤ b * (η - a) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hb.le
  have hbmul : b * (a ^ 2 + |σ| / b) = a ^ 2 * b + |σ| := by
    have hb0 : b ≠ 0 := hb.ne'
    field_simp [hb0]
  linarith [le_abs_self σ]

/-- **Global forward existence and uniqueness for the bistable oscillator**: when `a > 0` and
`b > 0`, for every initial state `z₀ : EuclideanSpace ℝ (Fin 2)`, there exists a unique global
forward ODE solution on `[0, ∞)` starting at `z₀`. -/
theorem exists_isGlobalForwardODESol_bistableVectorField {a b : ℝ} (ω σ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ z ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ y →
        EqOn y z (Ici 0) := by
  let B : ℝ := max (‖z₀‖ ^ 2) (a + √(a ^ 2 + |σ| / b))
  have hB_pos : 0 < B :=
    lt_max_of_lt_right (add_pos_of_pos_of_nonneg ha (Real.sqrt_nonneg _))
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 √B
  have hK_comp : IsCompact K := isCompact_closedBall 0 √B
  have hz₀_mem : z₀ ∈ K := by
    rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg z₀)]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  have htrap : ∀ T ≥ 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsLocalForwardODESol (bistableVectorField ω a b σ) univ z₀ T z →
      ∀ t ∈ Icc 0 T, z t ∈ K := by
    intro T _ z hz t ht
    have hV_cont : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Icc 0 T) :=
      (continuous_norm.pow 2).comp_continuousOn hz.continuousOn
    have hVd : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (fun u ↦ ‖z u‖ ^ 2)
          (2 * ‖z s‖ ^ 2 * radialGain a b σ (‖z s‖ ^ 2)) (Ici s) s :=
      fun s hs ↦ hasDerivWithinAt_norm_sq_of_bistable_ode (hz.hasDerivWithinAt_Ici hs)
    have hV0 : ‖z 0‖ ^ 2 ≤ B := by
      rw [hz.apply_zero]
      exact le_max_left _ _
    have hdec : ∀ s ∈ Ico 0 T, B ≤ ‖z s‖ ^ 2 →
        2 * ‖z s‖ ^ 2 * radialGain a b σ (‖z s‖ ^ 2) ≤ 0 := fun s _ hBs ↦
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (radialGain_nonpos_of_ge_bound hb ((le_max_right _ _).trans hBs))
    have hle : ‖z t‖ ^ 2 ≤ B :=
      le_of_hasDerivWithinAt_nonpos_above_barrier hV_cont hVd hV0 hdec ht
    rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg (z t))]
    exact Real.sqrt_le_sqrt hle
  obtain ⟨z, hz, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_bistableVectorField ω a b σ univ)
    hK_comp (subset_univ K) hz₀_mem htrap
  exact ⟨z, hz, huniq⟩

/-- Canonical global forward trajectory `t ↦ bistableFlow ω a b σ t z₀` of the planar bistable
system starting at `z₀`. When `0 < a` and `0 < b`, this is the unique global forward ODE solution
on `[0, ∞)`; otherwise it defaults to the constant curve `z₀`. -/
noncomputable def bistableFlow (ω a b σ : ℝ) (t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if h : 0 < a ∧ 0 < b then
    (exists_isGlobalForwardODESol_bistableVectorField ω σ h.1 h.2 z₀).choose t
  else z₀

/-- When `0 < a` and `0 < b`, `t ↦ bistableFlow ω a b σ t z₀` is a global forward ODE solution of
`bistableVectorField ω a b σ` on `[0, ∞)` starting at `z₀`. -/
theorem isGlobalForwardODESol_bistableFlow {a b : ℝ} (ω σ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀
      (fun t ↦ bistableFlow ω a b σ t z₀) := by
  have h : 0 < a ∧ 0 < b := ⟨ha, hb⟩
  have heq : (fun t ↦ bistableFlow ω a b σ t z₀) =
      (exists_isGlobalForwardODESol_bistableVectorField ω σ ha hb z₀).choose := by
    ext t
    simp [bistableFlow, h]
  rw [heq]
  exact (exists_isGlobalForwardODESol_bistableVectorField ω σ ha hb z₀).choose_spec.1

/-- At time `t = 0`, `bistableFlow ω a b σ 0 z₀ = z₀`. -/
@[simp]
theorem bistableFlow_zero (ω a b σ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    bistableFlow ω a b σ 0 z₀ = z₀ := by
  by_cases h : 0 < a ∧ 0 < b
  · exact (isGlobalForwardODESol_bistableFlow ω σ h.1 h.2 z₀).apply_zero
  · simp [bistableFlow, h]

/-- Continuity of `t ↦ bistableFlow ω a b σ t z₀` on `[0, ∞)` when `0 < a` and `0 < b`. -/
theorem continuousOn_bistableFlow {a b : ℝ} (ω σ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun t ↦ bistableFlow ω a b σ t z₀) (Ici 0) :=
  (isGlobalForwardODESol_bistableFlow ω σ ha hb z₀).continuousOn

/-- Forward derivative of `t ↦ bistableFlow ω a b σ t z₀` within `[0, ∞)` at any `t ≥ 0` when
`0 < a` and `0 < b`. -/
theorem hasDerivWithinAt_bistableFlow {a b : ℝ} (ω σ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ bistableFlow ω a b σ s z₀)
      (bistableVectorField ω a b σ (bistableFlow ω a b σ t z₀)) (Ici 0) t :=
  (isGlobalForwardODESol_bistableFlow ω σ ha hb z₀).hasDerivWithinAt ht

/-- Right-hand derivative of `t ↦ bistableFlow ω a b σ t z₀` within `[t, ∞)` at any `t ≥ 0` when
`0 < a` and `0 < b`. -/
theorem hasDerivWithinAt_Ici_bistableFlow {a b : ℝ} (ω σ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ bistableFlow ω a b σ s z₀)
      (bistableVectorField ω a b σ (bistableFlow ω a b σ t z₀)) (Ici t) t :=
  (isGlobalForwardODESol_bistableFlow ω σ ha hb z₀).hasDerivWithinAt_Ici ht

/-- Two-sided derivative of `t ↦ bistableFlow ω a b σ t z₀` at any strictly positive time `t > 0`
when `0 < a` and `0 < b`. -/
theorem hasDerivAt_bistableFlow_of_pos {a b : ℝ} (ω σ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ bistableFlow ω a b σ s z₀)
      (bistableVectorField ω a b σ (bistableFlow ω a b σ t z₀)) t :=
  (isGlobalForwardODESol_bistableFlow ω σ ha hb z₀).hasDerivAt ht

/-- **Global uniqueness for `bistableFlow`**: when `0 < a` and `0 < b`, any global forward ODE
solution `z` of `bistableVectorField ω a b σ` on `[0, ∞)` starting at `z₀` coincides with
`t ↦ bistableFlow ω a b σ t z₀` on `[0, ∞)`. -/
theorem eqOn_bistableFlow_of_isGlobalForwardODESol {a b ω σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ z) :
    EqOn z (fun t ↦ bistableFlow ω a b σ t z₀) (Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_bistableVectorField ω a b σ univ)
    hz (isGlobalForwardODESol_bistableFlow ω σ ha hb z₀)

end Papers.arxiv_2404_03409
