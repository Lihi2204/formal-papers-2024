module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2412_09077.Algorithms

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2412_09077.Auxiliary

/-!
# Continuous-Time Lyapunov Function, Time Derivative, and Measurability

This module formalizes real global minimizer sets and values (`realMinimizerSet`, `realMinValue`),
the continuous-time Lyapunov function $\mathcal{E}(t)$ (`continuousLyapunov`), its exact time
derivative and convexity upper bound along solutions of the symplectic phase-space ODE, and
automatic Borel measurability of the dissipation integrands for `arXiv:2412.09077v1` (Section 2).

## Main declarations

* `Papers.arxiv_2412_09077.realMinimizerSet`, `Papers.arxiv_2412_09077.realMinValue`:
  global minimizer set and minimum value of a real-valued function.
* `Papers.arxiv_2412_09077.continuousLyapunov`,
  `Papers.arxiv_2412_09077.continuousLyapunov_zero`,
  `Papers.arxiv_2412_09077.continuousLyapunov_nonneg`,
  `Papers.arxiv_2412_09077.le_continuousLyapunov`,
  `Papers.arxiv_2412_09077.half_normL_sub_sq_le_continuousLyapunov`,
  `Papers.arxiv_2412_09077.continuousOn_continuousLyapunov`: continuous Lyapunov function and
  basic bounds.
* `Papers.arxiv_2412_09077.hasDerivAt_continuousLyapunov`,
  `Papers.arxiv_2412_09077.deriv_continuousLyapunov_eq`,
  `Papers.arxiv_2412_09077.deriv_continuousLyapunov_le`: time derivative along symplectic ODE
  trajectories.
* `Papers.arxiv_2412_09077.aestronglyMeasurable_sub_deriv_mul_inner_grad`,
  `Papers.arxiv_2412_09077.aestronglyMeasurable_mul_normL_posDefInv_grad_sq`: Borel
  measurability on `(0, ∞)` of the dissipation integrands.

## Source correspondence

* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 218–253,
  `\eqref{eq:lyapunovcontinuous}`):
  `Papers.arxiv_2412_09077.realMinimizerSet`, `Papers.arxiv_2412_09077.realMinValue`,
  `Papers.arxiv_2412_09077.continuousLyapunov`,
  `Papers.arxiv_2412_09077.hasDerivAt_continuousLyapunov`,
  `Papers.arxiv_2412_09077.deriv_continuousLyapunov_eq`,
  `Papers.arxiv_2412_09077.deriv_continuousLyapunov_le`,
  `Papers.arxiv_2412_09077.aestronglyMeasurable_sub_deriv_mul_inner_grad`,
  `Papers.arxiv_2412_09077.aestronglyMeasurable_mul_normL_posDefInv_grad_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2412_09077

section RealMinimizers

variable {E : Type*}

/-- The global minimizer set `Ω = {x | IsMinOn f univ x}` of a real-valued function `f : E → ℝ`. -/
def realMinimizerSet (f : E → ℝ) : Set E := {x : E | IsMinOn f univ x}

/-- Definitional formula for `Papers.arxiv_2412_09077.realMinimizerSet`. -/
theorem realMinimizerSet_def (f : E → ℝ) :
    realMinimizerSet f = {x : E | IsMinOn f univ x} := (rfl)

@[simp, grind =]
theorem mem_realMinimizerSet_iff {f : E → ℝ} {x : E} :
    x ∈ realMinimizerSet f ↔ ∀ y : E, f x ≤ f y := by
  simp [realMinimizerSet_def, isMinOn_univ_iff]

@[simp]
theorem minimizerSet_coe_eq_realMinimizerSet (f : E → ℝ) :
    minimizerSet (fun x ↦ (f x : EReal)) = realMinimizerSet f := by
  ext x
  simp

/-- The global minimum value `f^* = ⨅ x : E, f x` of a real-valued function `f : E → ℝ`. -/
def realMinValue (f : E → ℝ) : ℝ := ⨅ x : E, f x

/-- Definitional formula for `Papers.arxiv_2412_09077.realMinValue`. -/
theorem realMinValue_def (f : E → ℝ) : realMinValue f = ⨅ x : E, f x := (rfl)

/-- At any global minimizer `xStar ∈ realMinimizerSet f`, `realMinValue f = f xStar`. -/
theorem realMinValue_eq_apply {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ realMinimizerSet f) :
    realMinValue f = f xStar := by
  have : Nonempty E := ⟨xStar⟩
  have hbdd : BddBelow (Set.range f) :=
    ⟨f xStar, by rintro _ ⟨y, rfl⟩; exact mem_realMinimizerSet_iff.1 hxStar y⟩
  exact le_antisymm (ciInf_le hbdd xStar) (le_ciInf (mem_realMinimizerSet_iff.1 hxStar))

/-- Lower bound `realMinValue f ≤ f x` whenever `realMinimizerSet f` is nonempty. -/
theorem realMinValue_le {f : E → ℝ} (hΩ : (realMinimizerSet f).Nonempty) (x : E) :
    realMinValue f ≤ f x := by
  obtain ⟨xStar, hxStar⟩ := hΩ
  rw [realMinValue_eq_apply hxStar]
  exact mem_realMinimizerSet_iff.1 hxStar x

/-- Nonnegativity of the real optimality gap `f x - realMinValue f` when `realMinimizerSet f` is
nonempty. -/
theorem sub_realMinValue_nonneg {f : E → ℝ} (hΩ : (realMinimizerSet f).Nonempty) (x : E) :
    0 ≤ f x - realMinValue f :=
  sub_nonneg.2 (realMinValue_le hΩ x)

/-- Equality between `minValue` of the `EReal`-coerced objective and `realMinValue` when a
minimizer exists. -/
theorem minValue_coe_eq_realMinValue {f : E → ℝ} (hΩ : (realMinimizerSet f).Nonempty) :
    minValue (fun x ↦ (f x : EReal)) = realMinValue f := by
  obtain ⟨xStar, hxStar⟩ := hΩ
  have hx' : xStar ∈ minimizerSet (fun x ↦ (f x : EReal)) := by simpa using hxStar
  rw [← minimizer_toReal_eq_minValue hx', EReal.toReal_coe, realMinValue_eq_apply hxStar]

end RealMinimizers

section ContinuousLyapunovBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous-time Lyapunov function
`E(t) = A t * (f (X t) - f xStar) + (1 / 2) * normL L (Z t - xStar) ^ 2`. -/
def continuousLyapunov (L : H →L[ℝ] H) (f : H → ℝ) (A : ℝ → ℝ) (X Z : ℝ → H)
    (xStar : H) (t : ℝ) : ℝ :=
  A t * (f (X t) - f xStar) + (1 / 2 : ℝ) * normL L (Z t - xStar) ^ 2

/-- Definitional formula for `Papers.arxiv_2412_09077.continuousLyapunov`. -/
theorem continuousLyapunov_def (L : H →L[ℝ] H) (f : H → ℝ) (A : ℝ → ℝ) (X Z : ℝ → H)
    (xStar : H) (t : ℝ) :
    continuousLyapunov L f A X Z xStar t =
      A t * (f (X t) - f xStar) + (1 / 2 : ℝ) * normL L (Z t - xStar) ^ 2 := (rfl)

/-- Value of `continuousLyapunov` at `t = 0` under `X 0 = x₀` and `Z 0 = x₀`. -/
theorem continuousLyapunov_zero (L : H →L[ℝ] H) (f : H → ℝ) (A : ℝ → ℝ) {X Z : ℝ → H} {x₀ : H}
    (hX0 : X 0 = x₀) (hZ0 : Z 0 = x₀) (xStar : H) :
    continuousLyapunov L f A X Z xStar 0 =
      A 0 * (f x₀ - f xStar) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 := by
  rw [continuousLyapunov_def, hX0, hZ0]

/-- Nonnegativity of `continuousLyapunov` when `0 ≤ A t` and `xStar` globally minimizes `f`. -/
theorem continuousLyapunov_nonneg (L : H →L[ℝ] H) {f : H → ℝ} {A : ℝ → ℝ} (X Z : ℝ → H)
    {xStar : H} {t : ℝ} (hA : 0 ≤ A t) (hxStar : IsMinOn f univ xStar) :
    0 ≤ continuousLyapunov L f A X Z xStar t := by
  rw [continuousLyapunov_def]
  have hfx : 0 ≤ f (X t) - f xStar := sub_nonneg.2 (isMinOn_univ_iff.1 hxStar (X t))
  exact add_nonneg (mul_nonneg hA hfx) (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Potential-term upper bound `A t * (f (X t) - f xStar) ≤ continuousLyapunov ...`. -/
theorem le_continuousLyapunov (L : H →L[ℝ] H) (f : H → ℝ) (A : ℝ → ℝ) (X Z : ℝ → H)
    (xStar : H) (t : ℝ) :
    A t * (f (X t) - f xStar) ≤ continuousLyapunov L f A X Z xStar t := by
  rw [continuousLyapunov_def]
  linarith [sq_nonneg (normL L (Z t - xStar))]

/-- Mixed-term upper bound `(1 / 2) * normL L (Z t - xStar) ^ 2 ≤ continuousLyapunov ...` when
`0 ≤ A t` and `xStar` globally minimizes `f`. -/
theorem half_normL_sub_sq_le_continuousLyapunov (L : H →L[ℝ] H) {f : H → ℝ} {A : ℝ → ℝ}
    (X Z : ℝ → H) {xStar : H} {t : ℝ} (hA : 0 ≤ A t) (hxStar : IsMinOn f univ xStar) :
    (1 / 2 : ℝ) * normL L (Z t - xStar) ^ 2 ≤ continuousLyapunov L f A X Z xStar t := by
  rw [continuousLyapunov_def]
  have hfx : 0 ≤ f (X t) - f xStar := sub_nonneg.2 (isMinOn_univ_iff.1 hxStar (X t))
  linarith [mul_nonneg hA hfx]

/-- Continuity of `continuousLyapunov` on `[0, ∞)` when `L.IsPositive`, `f` is continuous, and
`A`, `X`, `Z` are continuous on `[0, ∞)`. -/
theorem continuousOn_continuousLyapunov {L : H →L[ℝ] H} (hL : L.IsPositive) {f : H → ℝ}
    {A : ℝ → ℝ} {X Z : ℝ → H} (xStar : H) (hf : Continuous f) (hA : ContinuousOn A (Ici 0))
    (hX : ContinuousOn X (Ici 0)) (hZ : ContinuousOn Z (Ici 0)) :
    ContinuousOn (continuousLyapunov L f A X Z xStar) (Ici 0) := by
  have hnorm_eq : ∀ t : ℝ,
      continuousLyapunov L f A X Z xStar t =
        A t * (f (X t) - f xStar) + (1 / 2 : ℝ) * ⟪L (Z t - xStar), Z t - xStar⟫_ℝ := fun t ↦ by
    rw [continuousLyapunov_def, normL_sq hL]
  refine ContinuousOn.congr ?_ (fun t _ ↦ hnorm_eq t)
  have h1 : ContinuousOn (fun t ↦ A t * (f (X t) - f xStar)) (Ici 0) :=
    hA.mul ((hf.comp_continuousOn hX).sub continuousOn_const)
  have hZsub : ContinuousOn (fun t ↦ Z t - xStar) (Ici 0) := hZ.sub continuousOn_const
  have h2 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ⟪L (Z t - xStar), Z t - xStar⟫_ℝ) (Ici 0) :=
    continuousOn_const.mul ((L.continuous.comp_continuousOn hZsub).inner hZsub)
  exact h1.add h2

end ContinuousLyapunovBasic

section ContinuousLyapunovDerivAndMeas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact derivative of `continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar` along a
symplectic ODE solution at any `t > 0`. -/
theorem hasDerivAt_continuousLyapunov {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (hf_diff : Differentiable ℝ f)
    (xStar : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar)
      (deriv (fun s ↦ a s * b s) t * (f (X t) - f xStar) -
        a t * ⟪gradient f (X t), X t - xStar⟫_ℝ -
        a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2) t := by
  have hX : HasDerivAt X (deriv X t) t := hsol.hasDerivAt_X ht
  have hZ : HasDerivAt Z (deriv Z t) t := hsol.hasDerivAt_Z ht
  have hA : HasDerivAt (fun s ↦ a s * b s) (deriv (fun s ↦ a s * b s) t) t :=
    hsol.hasDerivAt_mul_ab ht
  have hfX_fd : HasFDerivAt f (innerSL ℝ (gradient f (X t))) (X t) :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff (X t)).hasGradientAt
  have hfX : HasDerivAt (fun s ↦ f (X s) - f xStar) ⟪gradient f (X t), deriv X t⟫_ℝ t := by
    simpa [innerSL_apply_apply] using (hfX_fd.comp_hasDerivAt t hX).sub_const (f xStar)
  have hpot : HasDerivAt (fun s ↦ (a s * b s) * (f (X s) - f xStar))
      (deriv (fun s ↦ a s * b s) t * (f (X t) - f xStar) +
        (a t * b t) * ⟪gradient f (X t), deriv X t⟫_ℝ) t := hA.mul hfX
  have hmix : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * normL L (Z s - xStar) ^ 2)
      (innerL L (deriv Z t) (Z t - xStar)) t :=
    hasDerivAt_half_normL_sub_sq hL.isPositive xStar hZ
  have hmix_val : innerL L (deriv Z t) (Z t - xStar) =
      -(a t * b t) * ⟪gradient f (X t), deriv X t⟫_ℝ -
        a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 -
        a t * ⟪gradient f (X t), X t - xStar⟫_ℝ := by
    rw [hsol.deriv_Z_eq_of_pos ht, innerL_smul_left, innerL_posDefInv_left, hsol.Z_eq_of_pos ht]
    have hinv_sq : ⟪gradient f (X t), posDefInv L hL (gradient f (X t))⟫_ℝ =
        normL (posDefInv L hL) (gradient f (X t)) ^ 2 := by
      rw [real_inner_comm, normL_sq (isPosDefOp_posDefInv hL).isPositive]
    have hsplit : b t • deriv X t + c t • posDefInv L hL (gradient f (X t)) + X t - xStar =
        b t • deriv X t + c t • posDefInv L hL (gradient f (X t)) + (X t - xStar) := by abel
    rw [hsplit, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hinv_sq]
    ring
  have hsum := hpot.add hmix
  rw [hmix_val] at hsum
  convert hsum using 1
  · ext s
    simp only [continuousLyapunov_def, Pi.add_apply]
  · ring

/-- Derivative identity for `continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar` at `t > 0`. -/
theorem deriv_continuousLyapunov_eq {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (hf_diff : Differentiable ℝ f)
    (xStar : H) {t : ℝ} (ht : 0 < t) :
    deriv (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) t =
      deriv (fun s ↦ a s * b s) t * (f (X t) - f xStar) -
        a t * ⟪gradient f (X t), X t - xStar⟫_ℝ -
        a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 :=
  (hasDerivAt_continuousLyapunov hsol hf_diff xStar ht).deriv

/-- Convexity upper bound on `deriv (continuousLyapunov ...)` at `t > 0` when
`0 ≤ deriv (fun s ↦ a s * b s) t`. -/
theorem deriv_continuousLyapunov_le {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z)
    (hA_nonneg : ∀ s > 0, 0 ≤ deriv (fun u ↦ a u * b u) s)
    (xStar : H) {t : ℝ} (ht : 0 < t) :
    deriv (continuousLyapunov L f (fun s ↦ a s * b s) X Z xStar) t ≤
      -((a t - deriv (fun s ↦ a s * b s) t) * ⟪gradient f (X t), X t - xStar⟫_ℝ +
        a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2) := by
  rw [deriv_continuousLyapunov_eq hsol hf_diff xStar ht]
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hf_diff x).hasGradientAt)).1 hf_conv (X t) (mem_univ _) xStar (mem_univ _)
  have hgap : f (X t) - f xStar ≤ ⟪gradient f (X t), X t - xStar⟫_ℝ := by
    rw [show xStar - X t = -(X t - xStar) by abel, inner_neg_right] at htan
    linarith
  have hmul := mul_le_mul_of_nonneg_left hgap (hA_nonneg t ht)
  linarith

private lemma continuous_gradient_of_contDiff {f : H → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma aestronglyMeasurable_a_mul_inner_grad {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (hf_diff : ContDiff ℝ 1 f)
    {v : ℝ → H} (hv : AEStronglyMeasurable v (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (fun t ↦ a t * ⟪gradient f (X t), v t⟫_ℝ)
      (volume.restrict (Ioi 0)) := by
  have hg_cont : ContinuousOn (fun t ↦ gradient f (X t)) (Ioi 0) :=
    (continuous_gradient_of_contDiff hf_diff).comp_continuousOn
      (hsol.continuousOn_X.mono Ioi_subset_Ici_self)
  have hg_meas : AEStronglyMeasurable (fun t ↦ gradient f (X t)) (volume.restrict (Ioi 0)) :=
    hg_cont.aestronglyMeasurable measurableSet_Ioi
  have hdz_meas : AEStronglyMeasurable (deriv Z) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_deriv Z _
  have hnum_meas : AEStronglyMeasurable (fun t ↦ -⟪deriv Z t, gradient f (X t)⟫_ℝ)
      (volume.restrict (Ioi 0)) :=
    (continuous_inner.comp_aestronglyMeasurable (hdz_meas.prodMk hg_meas)).neg
  have hden_cont : ContinuousOn (fun t ↦ normL (posDefInv L hL) (gradient f (X t)) ^ 2)
      (Ioi 0) := by
    refine ContinuousOn.congr ?_ (fun t _ ↦
      normL_sq (isPosDefOp_posDefInv hL).isPositive (gradient f (X t)))
    exact ((posDefInv L hL).continuous.comp_continuousOn hg_cont).inner hg_cont
  have hden_meas : AEStronglyMeasurable
      (fun t ↦ normL (posDefInv L hL) (gradient f (X t)) ^ 2) (volume.restrict (Ioi 0)) :=
    hden_cont.aestronglyMeasurable measurableSet_Ioi
  have hdiv_meas : AEStronglyMeasurable
      (fun t ↦ -⟪deriv Z t, gradient f (X t)⟫_ℝ /
        normL (posDefInv L hL) (gradient f (X t)) ^ 2)
      (volume.restrict (Ioi 0)) :=
    (hnum_meas.aemeasurable.div hden_meas.aemeasurable).aestronglyMeasurable
  have hv_inner : AEStronglyMeasurable (fun t ↦ ⟪gradient f (X t), v t⟫_ℝ)
      (volume.restrict (Ioi 0)) :=
    continuous_inner.comp_aestronglyMeasurable (hg_meas.prodMk hv)
  refine (hdiv_meas.mul hv_inner).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  dsimp only [Pi.mul_apply]
  by_cases hgt : gradient f (X t) = 0
  · simp [hgt]
  · have hpos : 0 < normL (posDefInv L hL) (gradient f (X t)) ^ 2 :=
      sq_pos_of_pos ((normL_pos_iff (isPosDefOp_posDefInv hL) _).2 hgt)
    have hdz : -⟪deriv Z t, gradient f (X t)⟫_ℝ =
        a t * normL (posDefInv L hL) (gradient f (X t)) ^ 2 := by
      rw [hsol.deriv_Z_eq_of_pos ht, neg_smul, inner_neg_left, neg_neg, real_inner_smul_left,
        normL_sq (isPosDefOp_posDefInv hL).isPositive]
    rw [hdz, mul_div_cancel_right₀ _ hpos.ne']

/-- Automatic Borel measurability on `(0, ∞)` of `t ↦ (a t - A' t) * ⟪∇f(X t), X t - xStar⟫`
along any symplectic ODE solution for `C¹` objective `f`. -/
theorem aestronglyMeasurable_sub_deriv_mul_inner_grad {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (hf_diff : ContDiff ℝ 1 f)
    (xStar : H) :
    AEStronglyMeasurable
      (fun t ↦ (a t - deriv (fun s ↦ a s * b s) t) * ⟪gradient f (X t), X t - xStar⟫_ℝ)
      (volume.restrict (Ioi 0)) := by
  have hv_cont : ContinuousOn (fun t ↦ X t - xStar) (Ioi 0) :=
    (hsol.continuousOn_X.mono Ioi_subset_Ici_self).sub continuousOn_const
  have hv_meas : AEStronglyMeasurable (fun t ↦ X t - xStar) (volume.restrict (Ioi 0)) :=
    hv_cont.aestronglyMeasurable measurableSet_Ioi
  have h1 := aestronglyMeasurable_a_mul_inner_grad hsol hf_diff hv_meas
  have hg_cont : ContinuousOn (fun t ↦ gradient f (X t)) (Ioi 0) :=
    (continuous_gradient_of_contDiff hf_diff).comp_continuousOn
      (hsol.continuousOn_X.mono Ioi_subset_Ici_self)
  have hinner_meas : AEStronglyMeasurable (fun t ↦ ⟪gradient f (X t), X t - xStar⟫_ℝ)
      (volume.restrict (Ioi 0)) :=
    (hg_cont.inner hv_cont).aestronglyMeasurable measurableSet_Ioi
  have hdA_meas : AEStronglyMeasurable (deriv (fun s ↦ a s * b s)) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_deriv _ _
  have h2 := hdA_meas.mul hinner_meas
  refine (h1.sub h2).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Automatic Borel measurability on `(0, ∞)` of `t ↦ a t * c t * ‖∇f(X t)‖_{L⁻¹}²` along any
symplectic ODE solution for `C¹` objective `f`. -/
theorem aestronglyMeasurable_mul_normL_posDefInv_grad_sq {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}
    (hsol : IsSymplecticODESol L hL f a b c x₀ X Z) (hf_diff : ContDiff ℝ 1 f) :
    AEStronglyMeasurable
      (fun t ↦ a t * c t * normL (posDefInv L hL) (gradient f (X t)) ^ 2)
      (volume.restrict (Ioi 0)) := by
  have hX_meas : AEStronglyMeasurable X (volume.restrict (Ioi 0)) :=
    (hsol.continuousOn_X.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have h1 := aestronglyMeasurable_a_mul_inner_grad hsol hf_diff hX_meas
  have hdE_meas : AEStronglyMeasurable
      (deriv (continuousLyapunov L f (fun s ↦ a s * b s) X Z 0)) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_deriv _ _
  have hdA_meas : AEStronglyMeasurable (deriv (fun s ↦ a s * b s)) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_deriv _ _
  have hfX_cont : ContinuousOn (fun t ↦ f (X t) - f 0) (Ioi 0) :=
    (hf_diff.continuous.comp_continuousOn
      (hsol.continuousOn_X.mono Ioi_subset_Ici_self)).sub continuousOn_const
  have hfX_meas : AEStronglyMeasurable (fun t ↦ f (X t) - f 0) (volume.restrict (Ioi 0)) :=
    hfX_cont.aestronglyMeasurable measurableSet_Ioi
  have hcomb : AEStronglyMeasurable
      (fun t ↦ -(deriv (continuousLyapunov L f (fun s ↦ a s * b s) X Z 0) t -
        deriv (fun s ↦ a s * b s) t * (f (X t) - f 0) + a t * ⟪gradient f (X t), X t⟫_ℝ))
      (volume.restrict (Ioi 0)) := ((hdE_meas.sub (hdA_meas.mul hfX_meas)).add h1).neg
  refine hcomb.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [deriv_continuousLyapunov_eq hsol hf_diff.differentiable_one 0 ht, sub_zero]
  ring

end ContinuousLyapunovDerivAndMeas

end Papers.arxiv_2412_09077
