module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.BregmanTransport
public import Papers.arxiv_2406_08938.VariationalDuality
public import Papers.arxiv_2406_08938.WassersteinCalculus
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.PosDef

/-!
# Applications of Mirror and Preconditioned Gradient Descent in Wasserstein Space

Formalization of Section 5 (`main.tex:374–405`) and Appendix G (`appendix/applications.tex:1–105`,
`131–133`, `142`, and `233–256`) of `arXiv:2406.08938`:

* **Sum relative convexity** (`main.tex:383`, `appendix/applications.tex:142`): additivity and
  `max (D_G, D_H) ≤ D_{G+H}` (`gateauxBregmanDiv_ge_max_of_convexOn`), `1`-relative convexity of
  `G + H` wrt each summand (`isRelConvexOn_add_left`, `isRelConvexOn_add_right`), and curve-level
  Wasserstein counterparts (`isRelConvexAlongCurve_add_left`, `isRelConvexAlongCurve_add_right`).
* **Ring interaction energy** (`main.tex:391–395`, `appendix/applications.tex:66–78`):
  `ringInteractionKernel z = (1 / 4) * ‖z‖ ^ 4 - (1 / 2) * ‖z‖ ^ 2`, its derivative, gradient,
  Hessian operator `ringInteractionHessian`, quadratic form, operator-norm bound `3 * ‖z‖ ^ 2 + 1`,
  `1`- and `4`-relative smoothness wrt `Optimization.quarticKernel` and `L²(μ)` lifting,
  `(3 * R ^ 2)`-relative smoothness on `Metric.closedBall 0 R`, and the `(12 * M)`-bound for maps
  satisfying `‖T x‖ ^ 2 ≤ M` and `‖S x‖ ^ 2 ≤ M`.
* **Ill-conditioned / `S⁻¹`-preconditioned kernels** (`main.tex:391–393`,
  `appendix/applications.tex:81–98, 131–133`): `quadFormInv`, `precondRingKernel`,
  `precondQuadKernel`, `precondQuarticKernel`, linear reduction via `CFC.sqrt S⁻¹`, relative
  smoothness bounds, `S⁻¹`-cancellation equivalence `precondQuadKernel_mirror_step_iff`,
  `fenchelConjReal_precondQuadKernel`, and `md_precondQuadKernel_eq_pgd_step`.
* **Simplex mirror map and softmax inverse** (`appendix/applications.tex:233–256`): `openSimplex d`,
  `simplexNegEntropy`, `simplexMirrorMap`, `simplexSoftmax`, convexity, openness, exact gradient,
  strict convexity, inverse identities, `simplexMirrorEquiv`, and `simplexMirrorStep`.

## Formalization notes

* `appendix/applications.tex:74–77`: substitutes the support bound `‖x‖ ^ 2 ≤ M` directly for
  `‖z‖ ^ 2` on pairwise differences `z = T x - T x'`, omitting the factor `4` from
  `‖x - x'‖ ^ 2 ≤ 4 * M`; thus `3 * R ^ 2` holds on `{z | ‖z‖ ≤ R}` while the sharp bound for maps
  with `‖T x‖ ^ 2 ≤ M` and `‖S x‖ ^ 2 ≤ M` is `12 * M` (counterexample to `3 * M` in `Errata`).
* `appendix/applications.tex:85`: writes `-` instead of `+` in `K_4^Σ`; `precondQuarticKernel` uses
  `+` matching `main.tex:392`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti Topology
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_08938

/-! ### 1. Sum Relative Convexity -/

section SumRelativeConvexity

section HilbertSum

variable {H_sp : Type*} [NormedAddCommGroup H_sp] [InnerProductSpace ℝ H_sp] [CompleteSpace H_sp]

/-- Additivity and `max (D_G, D_H) ≤ D_{G+H}` for convex Gâteaux-differentiable `G, H`
(`main.tex:383`, `appendix/applications.tex:142`). -/
theorem gateauxBregmanDiv_ge_max_of_convexOn {G H : H_sp → ℝ}
    (hG_conv : ConvexOn ℝ Set.univ G) (hH_conv : ConvexOn ℝ Set.univ H)
    (hG_diff : ∀ x : H_sp, GateauxDifferentiableAt ℝ G x)
    (hH_diff : ∀ x : H_sp, GateauxDifferentiableAt ℝ H x) (T S : H_sp) :
    gateauxBregmanDiv (fun x ↦ G x + H x) T S =
        gateauxBregmanDiv G T S + gateauxBregmanDiv H T S ∧
      max (gateauxBregmanDiv G T S) (gateauxBregmanDiv H T S) ≤
        gateauxBregmanDiv (fun x ↦ G x + H x) T S := by
  have hadd := gateauxBregmanDiv_add (hG_diff S) (hH_diff S) T
  have hG_nn := (convexOn_iff_gateauxBregmanDiv_nonneg hG_diff).1 hG_conv T S
  have hH_nn := (convexOn_iff_gateauxBregmanDiv_nonneg hH_diff).1 hH_conv T S
  exact ⟨hadd, max_le_iff.2 ⟨by linarith, by linarith⟩⟩

/-- `G + H` is `1`-convex relative to `G` when `H` is convex (`main.tex:383`). -/
theorem isRelConvexOn_add_left {G H : H_sp → ℝ} (hH_conv : ConvexOn ℝ Set.univ H)
    (hG_diff : ∀ x : H_sp, GateauxDifferentiableAt ℝ G x)
    (hH_diff : ∀ x : H_sp, GateauxDifferentiableAt ℝ H x) :
    IsRelConvexOn Set.univ 1 G (fun x ↦ G x + H x) := fun T _ S _ ↦ by
  have hH_nn := (convexOn_iff_gateauxBregmanDiv_nonneg hH_diff).1 hH_conv T S
  rw [gateauxBregmanDiv_add (hG_diff S) (hH_diff S) T]; linarith

/-- `G + H` is `1`-convex relative to `H` when `G` is convex (`main.tex:383`,
`appendix/applications.tex:142`). -/
theorem isRelConvexOn_add_right {G H : H_sp → ℝ} (hG_conv : ConvexOn ℝ Set.univ G)
    (hG_diff : ∀ x : H_sp, GateauxDifferentiableAt ℝ G x)
    (hH_diff : ∀ x : H_sp, GateauxDifferentiableAt ℝ H x) :
    IsRelConvexOn Set.univ 1 H (fun x ↦ G x + H x) := fun T _ S _ ↦ by
  have hG_nn := (convexOn_iff_gateauxBregmanDiv_nonneg hG_diff).1 hG_conv T S
  rw [gateauxBregmanDiv_add (hG_diff S) (hH_diff S) T]; linarith

end HilbertSum

section WassersteinCurveSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Along `t ↦ ((1 - t) • S + t • T)_# μ`, `G + H` is `1`-convex relative to `G` when `H` is convex
along that curve (`main.tex:383`). -/
theorem isRelConvexAlongCurve_add_left {G H : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {gG gH : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) :
      ProbabilityMeasure E) : Measure E)}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasTangentWassersteinGradAt (fun ν ↦ (G ν : EReal))
      (pushforwardMeasure μ ((1 - t) • S + t • T)) (gG t))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, HasTangentWassersteinGradAt (fun ν ↦ (H ν : EReal))
      (pushforwardMeasure μ ((1 - t) • S + t • T)) (gH t))
    (hH_conv : IsConvexAlongCurve H μ S T) :
    IsRelConvexAlongCurve 1 (fun ν ↦ G ν + H ν) G μ S T := by
  have hGH : ∀ t ∈ Icc (0 : ℝ) 1,
      HasTangentWassersteinGradAt (fun ν ↦ ((G ν + H ν : ℝ) : EReal))
        (pushforwardMeasure μ ((1 - t) • S + t • T)) (gG t - (-1 : ℝ) • gH t) := fun t ht ↦ by
    simpa only [neg_mul, one_mul, sub_neg_eq_add] using
      HasTangentWassersteinGradAt.sub_mul (-1 : ℝ) (hG t ht) (hH t ht)
  rw [isRelConvexAlongCurve_iff_convexAlongCurve_sub hGH hG]
  simpa only [one_mul, add_sub_cancel_left] using hH_conv

/-- Along `t ↦ ((1 - t) • S + t • T)_# μ`, `G + H` is `1`-convex relative to `H` when `G` is convex
along that curve (`main.tex:383`, `appendix/applications.tex:142`). -/
theorem isRelConvexAlongCurve_add_right {G H : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {gG gH : (t : ℝ) → Lp E 2 ((pushforwardMeasure μ ((1 - t) • S + t • T) :
      ProbabilityMeasure E) : Measure E)}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasTangentWassersteinGradAt (fun ν ↦ (G ν : EReal))
      (pushforwardMeasure μ ((1 - t) • S + t • T)) (gG t))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, HasTangentWassersteinGradAt (fun ν ↦ (H ν : EReal))
      (pushforwardMeasure μ ((1 - t) • S + t • T)) (gH t))
    (hG_conv : IsConvexAlongCurve G μ S T) :
    IsRelConvexAlongCurve 1 (fun ν ↦ G ν + H ν) H μ S T := by
  simpa only [add_comm (H _) (G _)] using isRelConvexAlongCurve_add_left hH hG hG_conv

end WassersteinCurveSum

end SumRelativeConvexity

/-! ### 2. Ring Interaction Energy vs. Quartic and Quadratic Kernels -/

section RingInteractionEnergy

section KernelCalculus

variable {E : Type*} [NormedAddCommGroup E]

/-- Dirac-ring interaction kernel `W(z) = (1 / 4) * ‖z‖ ^ 4 - (1 / 2) * ‖z‖ ^ 2`
(`main.tex:391`, `appendix/applications.tex:66`). -/
def ringInteractionKernel (z : E) : ℝ :=
  (1 / 4 : ℝ) * ‖z‖ ^ 4 - (1 / 2 : ℝ) * ‖z‖ ^ 2

/-- Definitional formula for `ringInteractionKernel`. -/
theorem ringInteractionKernel_def (z : E) :
    ringInteractionKernel z = (1 / 4 : ℝ) * ‖z‖ ^ 4 - (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl

@[simp, grind =]
theorem ringInteractionKernel_zero : ringInteractionKernel (0 : E) = 0 := by
  simp [ringInteractionKernel_def]

@[simp, grind =]
theorem ringInteractionKernel_neg (z : E) :
    ringInteractionKernel (-z) = ringInteractionKernel z := by
  simp [ringInteractionKernel_def]

/-- Algebraic decomposition `ringInteractionKernel z = Optimization.quarticKernel z - ‖z‖ ^ 2`. -/
theorem ringInteractionKernel_eq_quarticKernel_sub_norm_sq (z : E) :
    ringInteractionKernel z = Optimization.quarticKernel z - ‖z‖ ^ 2 := by
  rw [ringInteractionKernel_def, Optimization.quarticKernel_def]; ring

variable [InnerProductSpace ℝ E]

private lemma hasFDerivAt_norm_sq_two (z : E) :
    HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (innerSL ℝ ((2 : ℝ) • z)) z := by
  convert (hasFDerivAt_half_norm_sq z).const_mul (2 : ℝ) using 1
  · ext w; ring
  · ext v; simp

/-- Fréchet derivative of `ringInteractionKernel`: `innerSL ℝ ((‖z‖ ^ 2 - 1) • z)`. -/
theorem hasFDerivAt_ringInteractionKernel (z : E) :
    HasFDerivAt ringInteractionKernel (innerSL ℝ ((‖z‖ ^ 2 - 1) • z)) z := by
  rw [funext ringInteractionKernel_eq_quarticKernel_sub_norm_sq]
  refine ((Optimization.hasFDerivAt_quarticKernel z).fun_sub
    (hasFDerivAt_norm_sq_two z)).congr_fderiv ?_
  ext v
  simp only [Optimization.quarticKernelGrad_def, sub_apply, innerSL_apply_apply,
    real_inner_smul_left]
  ring

/-- Gradient of `ringInteractionKernel`: `∇ W(z) = (‖z‖ ^ 2 - 1) • z`. -/
theorem hasGradientAt_ringInteractionKernel [CompleteSpace E] (z : E) :
    HasGradientAt ringInteractionKernel ((‖z‖ ^ 2 - 1) • z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_ringInteractionKernel z)

/-- Hessian operator `H_W(z) v = (2 * ⟪z, v⟫_ℝ) • z + (‖z‖ ^ 2 - 1) • v`
(`appendix/applications.tex:68`). -/
def ringInteractionHessian (z : E) : E →L[ℝ] E :=
  ((2 : ℝ) • innerSL ℝ z).smulRight z + (‖z‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ E

/-- Definitional formula for `ringInteractionHessian`. -/
theorem ringInteractionHessian_def (z : E) :
    ringInteractionHessian z =
      ((2 : ℝ) • innerSL ℝ z).smulRight z + (‖z‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ E := rfl

@[simp]
theorem ringInteractionHessian_apply (z v : E) :
    ringInteractionHessian z v = (2 * ⟪z, v⟫_ℝ) • z + (‖z‖ ^ 2 - 1) • v := by
  simp [ringInteractionHessian_def]

/-- `ringInteractionHessian z` is the Fréchet derivative of `w ↦ (‖w‖ ^ 2 - 1) • w` at `z`. -/
theorem hasFDerivAt_grad_ringInteractionKernel (z : E) :
    HasFDerivAt (fun w : E ↦ (‖w‖ ^ 2 - 1) • w) (ringInteractionHessian z) z := by
  have h1 : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ z) z :=
    ((hasFDerivAt_norm_sq_two z).sub_const (1 : ℝ)).congr_fderiv (by ext v; simp)
  exact (h1.fun_smul (hasFDerivAt_id z)).congr_fderiv (by ext v; simp [add_comm])

/-- Hessian quadratic form `⟪H_W(z) v, v⟫ = 2 * ⟪z, v⟫ ^ 2 + (‖z‖ ^ 2 - 1) * ‖v‖ ^ 2`
(`appendix/applications.tex:76`). -/
theorem inner_ringInteractionHessian_self (z v : E) :
    ⟪ringInteractionHessian z v, v⟫_ℝ = 2 * ⟪z, v⟫_ℝ ^ 2 + (‖z‖ ^ 2 - 1) * ‖v‖ ^ 2 := by
  rw [ringInteractionHessian_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]; ring

/-- Operator-norm bound `‖H_W(z)‖ ≤ 3 * ‖z‖ ^ 2 + 1` (`appendix/applications.tex:69–71`). -/
theorem norm_ringInteractionHessian_le (z : E) :
    ‖ringInteractionHessian z‖ ≤ 3 * ‖z‖ ^ 2 + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ringInteractionHessian_apply]
  have hcs : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
  have habs : |‖z‖ ^ 2 - 1| ≤ ‖z‖ ^ 2 + 1 := abs_le.2 ⟨by nlinarith [sq_nonneg ‖z‖], by linarith⟩
  calc ‖(2 * ⟪z, v⟫_ℝ) • z + (‖z‖ ^ 2 - 1) • v‖
      ≤ ‖(2 * ⟪z, v⟫_ℝ) • z‖ + ‖(‖z‖ ^ 2 - 1) • v‖ := norm_add_le _ _
    _ = 2 * |⟪z, v⟫_ℝ| * ‖z‖ + |‖z‖ ^ 2 - 1| * ‖v‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ 2 * (‖z‖ * ‖v‖) * ‖z‖ + (‖z‖ ^ 2 + 1) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs zero_le_two)
          (norm_nonneg z)) (mul_le_mul_of_nonneg_right habs (norm_nonneg v))
    _ = (3 * ‖z‖ ^ 2 + 1) * ‖v‖ := by ring

/-- Pointwise Hessian quadratic-form bound (`appendix/applications.tex:76`) when `‖z‖ ^ 2 ≤ B`. -/
theorem inner_ringInteractionHessian_le_of_norm_sq_le {z : E} {B : ℝ} (hz : ‖z‖ ^ 2 ≤ B) (v : E) :
    2 * ⟪z, v⟫_ℝ ^ 2 + (‖z‖ ^ 2 - 1) * ‖v‖ ^ 2 ≤ 3 * ‖z‖ ^ 2 * ‖v‖ ^ 2 - ‖v‖ ^ 2 ∧
      3 * ‖z‖ ^ 2 * ‖v‖ ^ 2 - ‖v‖ ^ 2 ≤ 3 * B * ‖v‖ ^ 2 := by
  have hcs_sq : ⟪z, v⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := sq_le_sq.2 ((abs_real_inner_le_norm z v).trans_eq
      (abs_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg v))).symm)
    linarith [show (‖z‖ * ‖v‖) ^ 2 = ‖z‖ ^ 2 * ‖v‖ ^ 2 by ring]
  exact ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.2 hz) (sq_nonneg ‖v‖), sq_nonneg ‖v‖]⟩

end KernelCalculus

section KernelRelativeSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sharp `1`-relative smoothness of `ringInteractionKernel` wrt `Optimization.quarticKernel`. -/
theorem isRelSmoothOn_ringInteractionKernel_quarticKernel_one :
    IsRelSmoothOn (Set.univ : Set E) 1 Optimization.quarticKernel ringInteractionKernel := by
  have hq : ∀ z : E, GateauxDifferentiableAt ℝ Optimization.quarticKernel z := fun z ↦
    (Optimization.hasFDerivAt_quarticKernel z).hasGateauxDerivAt.gateauxDifferentiableAt
  have hw : ∀ z : E, GateauxDifferentiableAt ℝ ringInteractionKernel z := fun z ↦
    (hasFDerivAt_ringInteractionKernel z).hasGateauxDerivAt.gateauxDifferentiableAt
  rw [relSmooth_iff_convexOn hq hw, show (fun z : E ↦ (1 : ℝ) * Optimization.quarticKernel z -
      ringInteractionKernel z) = fun z : E ↦ ‖z‖ ^ 2 by
    ext z; rw [ringInteractionKernel_eq_quarticKernel_sub_norm_sq]; ring,
    convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hasFDerivAt_norm_sq_two z).hasFDerivWithinAt)]
  intro x _ y _
  rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left, ← smul_sub,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  positivity

/-- `4`-relative smoothness of `ringInteractionKernel` wrt `Optimization.quarticKernel`
(`main.tex:391`, `appendix/applications.tex:72`). -/
theorem isRelSmoothOn_ringInteractionKernel_quarticKernel_four :
    IsRelSmoothOn (Set.univ : Set E) 4 Optimization.quarticKernel ringInteractionKernel := by
  intro x hx y hy
  have hq : ∀ z : E, GateauxDifferentiableAt ℝ Optimization.quarticKernel z := fun z ↦
    (Optimization.hasFDerivAt_quarticKernel z).hasGateauxDerivAt.gateauxDifferentiableAt
  have hconv : ConvexOn ℝ (Set.univ : Set E) Optimization.quarticKernel :=
    strongConvexOn_zero.mp (Optimization.strongConvexOn_quarticKernel.mono zero_le_one)
  linarith [isRelSmoothOn_ringInteractionKernel_quarticKernel_one x hx y hy,
    (convexOn_iff_gateauxBregmanDiv_nonneg hq).1 hconv x y]

/-- `(3 * R ^ 2)`-relative smoothness of `ringInteractionKernel` wrt `(1 / 2) * ‖·‖ ^ 2` on
`Metric.closedBall (0 : E) R` (`appendix/applications.tex:74–77`). -/
theorem isRelSmoothOn_ringInteractionKernel_half_norm_sq_closedBall (R : ℝ) :
    IsRelSmoothOn (Metric.closedBall (0 : E) R) (3 * R ^ 2)
      (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ringInteractionKernel := by
  set B := Metric.closedBall (0 : E) R
  let ψ : E → ℝ := fun z ↦ (3 * R ^ 2) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) - ringInteractionKernel z
  let ψ' : E → E →L[ℝ] ℝ := fun z ↦ innerSL ℝ ((3 * R ^ 2) • z - (‖z‖ ^ 2 - 1) • z)
  have hψ' : ∀ z ∈ B, HasFDerivWithinAt ψ (ψ' z) B z := fun z _ ↦
    ((((hasFDerivAt_half_norm_sq z).const_mul (3 * R ^ 2)).fun_sub
      (hasFDerivAt_ringInteractionKernel z)).congr_fderiv (by ext v; simp [ψ'])).hasFDerivWithinAt
  have hconv : ConvexOn ℝ B ψ := by
    rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt (convex_closedBall 0 R) hψ']
    intro x hx y hy
    set v : E := x - y
    let g : ℝ → ℝ := fun t ↦ ⟪v, (3 * R ^ 2) • (y + t • v) -
      (‖y + t • v‖ ^ 2 - 1) • (y + t • v)⟫_ℝ
    have hg : ∀ t : ℝ, HasDerivAt g
        (3 * R ^ 2 * ‖v‖ ^ 2 - ⟪ringInteractionHessian (y + t • v) v, v⟫_ℝ) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      have hgrad := (hasFDerivAt_grad_ringInteractionKernel (y + t • v)).comp_hasDerivAt t hline
      have h1 := (hline.const_smul (3 * R ^ 2)).fun_sub hgrad
      exact ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by
        rw [innerSL_apply_apply, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm v])
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg t).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        have hmem : y + t • v ∈ B := by
          rw [show y + t • v = (1 - t) • y + t • x by simp only [v]; module]
          exact (convex_closedBall (0 : E) R) hy hx (sub_nonneg.2 ht'.2) ht'.1 (sub_add_cancel 1 t)
        have hleR : ‖y + t • v‖ ≤ R := by simpa [B, Metric.mem_closedBall] using hmem
        have hb := inner_ringInteractionHessian_le_of_norm_sq_le
          (pow_le_pow_left₀ (norm_nonneg _) hleR 2) v
        rw [inner_ringInteractionHessian_self]; linarith [hb.1, hb.2])
    have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    change g 0 ≤ g 1 at h01
    dsimp only [g, ψ'] at h01 ⊢
    simp only [zero_smul, add_zero, one_smul, v, add_sub_cancel, sub_apply,
      innerSL_apply_apply] at h01 ⊢
    rw [real_inner_comm (x - y), real_inner_comm (x - y)]; linarith
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_closedBall 0 R) hψ').1 hconv
  intro x hx y hy
  have hle := htan x hx y hy
  dsimp only [ψ, ψ'] at hle
  rw [gateauxBregmanDiv_eq_bregmanDivergence
      (hasFDerivAt_ringInteractionKernel y).differentiableAt,
    (hasFDerivAt_ringInteractionKernel y).bregmanDivergence_eq,
    gateauxBregmanDiv_eq_bregmanDivergence (hasFDerivAt_half_norm_sq y).differentiableAt,
    (hasFDerivAt_half_norm_sq y).bregmanDivergence_eq]
  simp only [innerSL_apply_apply, inner_sub_left, real_inner_smul_left] at hle ⊢
  linarith

end KernelRelativeSmoothness

section L2InteractionLifting

/-- On any measure `μ` supported on `s : Finset E` (`μ sᶜ = 0`), every `R : Lp E 2 μ` belongs to
`MemLp R ⊤ μ` (empirical particle measures, `appendix/applications.tex:5`). -/
theorem memLp_top_of_measure_compl_finset_eq_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {s : Finset E}
    (hs : μ (↑s : Set E)ᶜ = 0) (R : Lp E 2 μ) : MemLp R ⊤ μ := by
  refine memLp_top_of_bound (Lp.aestronglyMeasurable R) (∑ x ∈ s, ‖R x‖) ?_
  have hae : ∀ᵐ x ∂μ, x ∈ (↑s : Set E) := by rw [eventually_iff, mem_ae_iff]; exact hs
  filter_upwards [hae] with x hx
  exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (R y)) (Finset.mem_coe.1 hx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

private def radialQuartic (c₄ c₂ : ℝ) (z : E) : ℝ := c₄ * ‖z‖ ^ 4 + c₂ * ‖z‖ ^ 2

omit [CompleteSpace E] [MeasurableSpace E] in
private lemma hasFDerivAt_radialQuartic (c₄ c₂ : ℝ) (z : E) :
    HasFDerivAt (radialQuartic c₄ c₂) (innerSL ℝ ((4 * c₄ * ‖z‖ ^ 2 + 2 * c₂) • z)) z := by
  have heq : (radialQuartic c₄ c₂ : E → ℝ) =
      fun w ↦ (4 * c₄) * Optimization.quarticKernel w + (c₂ - 2 * c₄) * ‖w‖ ^ 2 := by
    ext w; rw [radialQuartic, Optimization.quarticKernel_def]; ring
  rw [heq]
  refine (((Optimization.hasFDerivAt_quarticKernel z).const_mul (4 * c₄)).fun_add
    ((hasFDerivAt_norm_sq_two z).const_mul (c₂ - 2 * c₄))).congr_fderiv ?_
  ext v; simp only [Optimization.quarticKernelGrad_def, add_apply, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]; ring

omit [MeasurableSpace E] in
private lemma gradient_radialQuartic (c₄ c₂ : ℝ) (z : E) :
    gradient (radialQuartic c₄ c₂) z = (4 * c₄ * ‖z‖ ^ 2 + 2 * c₂) • z :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_radialQuartic c₄ c₂ z)).gradient

omit [MeasurableSpace E] in
private lemma norm_gradient_radialQuartic_le (c₄ c₂ : ℝ) {z : E} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖gradient (radialQuartic c₄ c₂) z‖ ≤ (4 * |c₄| * R ^ 2 + 2 * |c₂|) * R := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  rw [gradient_radialQuartic, norm_smul, Real.norm_eq_abs]
  have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have ha : |4 * c₄ * ‖z‖ ^ 2 + 2 * c₂| ≤ 4 * |c₄| * R ^ 2 + 2 * |c₂| :=
    (abs_add_le _ _).trans (by
      simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_pow, abs_norm]
      exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) le_rfl)
  exact mul_le_mul ha hz (norm_nonneg z) (by positivity)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma ae_norm_le_of_memLp_top {μ : Measure E} {R : Lp E 2 μ} (hR : MemLp R ⊤ μ) :
    ∃ B ≥ 0, ∀ᵐ x ∂μ, ‖R x‖ ≤ B := by
  refine ⟨(eLpNormEssSup R μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have htop : eLpNormEssSup R μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hR.aestronglyMeasurable]; exact hR.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := R) (μ := μ)] with x hx
  have h := ENNReal.toReal_mono htop hx
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma ae_prod_norm_sub_le {μ : Measure E} {f : E → E} {B : ℝ}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) : ∀ᵐ p : E × E ∂(μ.prod μ), ‖f p.1 - f p.2‖ ≤ 2 * B := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hf,
    Measure.quasiMeasurePreserving_snd.tendsto_ae hf] with p hp1 hp2
  have h1 : ‖f p.1‖ ≤ B := hp1
  have h2 : ‖f p.2‖ ≤ B := hp2
  exact (norm_sub_le _ _).trans (by linarith)

omit [CompleteSpace E] [MeasurableSpace E] in
private lemma integrable_of_gram_continuous {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {u v : α → E} (hu : AEStronglyMeasurable u ν)
    (hv : AEStronglyMeasurable v ν) {Ru Rv : ℝ} (hRu : 0 ≤ Ru)
    (hbu : ∀ᵐ p ∂ν, ‖u p‖ ≤ Ru) (hbv : ∀ᵐ p ∂ν, ‖v p‖ ≤ Rv)
    {g : (ℝ × ℝ) × ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun p ↦ g ((‖u p‖, ‖v p‖), ⟪u p, v p⟫_ℝ)) ν := by
  let Φ : α → (ℝ × ℝ) × ℝ := fun p ↦ ((‖u p‖, ‖v p‖), ⟪u p, v p⟫_ℝ)
  have hΦ : AEStronglyMeasurable Φ ν := (hu.norm.prodMk hv.norm).prodMk (hu.inner hv)
  set B := max (max Ru Rv) (Ru * Rv)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (ℝ × ℝ) × ℝ) B).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound (hg.comp_aestronglyMeasurable hΦ) C ?_
  filter_upwards [hbu, hbv] with p hpu hpv
  refine hC (Φ p) ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcs : |⟪u p, v p⟫_ℝ| ≤ Ru * Rv :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hpu hpv (norm_nonneg _) hRu)
  simp only [Φ, Prod.norm_mk, Real.norm_eq_abs, abs_norm]
  exact max_le (max_le ((hpu.trans (le_max_left _ _)).trans (le_max_left _ _))
    ((hpv.trans (le_max_right _ _)).trans (le_max_left _ _))) (hcs.trans (le_max_right _ _))

private lemma symm_fubini_inner {μ : Measure E} [IsProbabilityMeasure μ] {G : E → E}
    (hodd : ∀ z : E, G (-z) = -G z) {S V : Lp E 2 μ}
    (hslice : ∀ x : E, Integrable (fun y ↦ G (S x - S y)) μ)
    (hprod_v : Integrable (fun p : E × E ↦ ⟪G (S p.1 - S p.2), V p.1⟫_ℝ) (μ.prod μ))
    (hgrad_mem : MemLp (fun x ↦ ∫ y, G (S x - S y) ∂μ) 2 μ) :
    Integrable (fun p : E × E ↦ ⟪G (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ) (μ.prod μ) ∧
      ⟪hgrad_mem.toLp (fun x ↦ ∫ y, G (S x - S y) ∂μ), V⟫_ℝ =
        (1 / 2 : ℝ) * ∫ p : E × E, ⟪G (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ ∂(μ.prod μ) := by
  let sw : E × E ≃ᵐ E × E := MeasurableEquiv.prodComm
  have hmp : MeasurePreserving sw (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hhae : (fun p : E × E ↦ -⟪G (S p.1 - S p.2), V p.2⟫_ℝ) =
      fun p : E × E ↦ ⟪G (S (sw p).1 - S (sw p).2), V (sw p).1⟫_ℝ := funext fun p ↦ by
    simp only [sw, MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, show S p.2 - S p.1 = -(S p.1 - S p.2) by abel, hodd,
      inner_neg_left]
  have h2int : Integrable (fun p : E × E ↦ -⟪G (S p.1 - S p.2), V p.2⟫_ℝ) (μ.prod μ) := by
    rw [hhae]; exact hmp.integrable_comp_of_integrable hprod_v
  have hpt : (fun p : E × E ↦ ⟪G (S p.1 - S p.2), V p.1⟫_ℝ + -⟪G (S p.1 - S p.2), V p.2⟫_ℝ) =
      fun p : E × E ↦ ⟪G (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ := funext fun p ↦ by
    rw [← sub_eq_add_neg, ← inner_sub_right]
  refine ⟨hpt ▸ hprod_v.add h2int, ?_⟩
  have h1 : ⟪hgrad_mem.toLp (fun x ↦ ∫ y, G (S x - S y) ∂μ), V⟫_ℝ =
      ∫ p : E × E, ⟪G (S p.1 - S p.2), V p.1⟫_ℝ ∂(μ.prod μ) := by
    rw [L2.inner_def, integral_prod _ hprod_v]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_mem.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
    simpa only [innerSL_apply_apply, real_inner_comm (V x)] using
      ((innerSL ℝ (V x)).integral_comp_comm (hslice x)).symm
  have hswap : ∫ p : E × E, -⟪G (S p.1 - S p.2), V p.2⟫_ℝ ∂(μ.prod μ) =
      ∫ p : E × E, ⟪G (S p.1 - S p.2), V p.1⟫_ℝ ∂(μ.prod μ) := by
    rw [hhae]; exact hmp.integral_comp' (fun p : E × E ↦ ⟪G (S p.1 - S p.2), V p.1⟫_ℝ)
  have hadd := integral_add hprod_v h2int
  change ∫ p : E × E, (⟪G (S p.1 - S p.2), V p.1⟫_ℝ + -⟪G (S p.1 - S p.2), V p.2⟫_ℝ)
    ∂(μ.prod μ) = _ at hadd
  rw [hpt, hswap, ← h1] at hadd; linarith

private lemma half_norm_sq_interaction_calculus {μ : Measure E} [IsProbabilityMeasure μ] :
    let K : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    (∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ K (R p.1 - R p.2)) (μ.prod μ)) ∧
    (∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient K (R x - R y)) μ) ∧
    (∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ)) ∧
    (∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2))
        (μ.prod μ)) ∧
    (∀ S : Lp E 2 μ, ∃ g : MemLp (fun x ↦ ∫ y, gradient K (S x - S y) ∂μ) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, K (Q p.1 - Q p.2) ∂(μ.prod μ)) S = g.toLp _) := by
  intro K
  have hgradK : ∀ z : E, gradient K z = z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_half_norm_sq z)).gradient
  have hdiff2 : ∀ R : Lp E 2 μ, MemLp (fun p : E × E ↦ R p.1 - R p.2) 2 (μ.prod μ) :=
    fun R ↦ ((Lp.memLp R).comp_fst μ).sub ((Lp.memLp R).comp_snd μ)
  have hsq : ∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ ‖R p.1 - R p.2‖ ^ 2) (μ.prod μ) :=
    fun R ↦ (memLp_two_iff_integrable_sq_norm (hdiff2 R).aestronglyMeasurable).1 (hdiff2 R)
  have hKi : ∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ K (R p.1 - R p.2)) (μ.prod μ) :=
    fun R ↦ (hsq R).const_mul (1 / 2 : ℝ)
  have hKs : ∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient K (R x - R y)) μ :=
    fun R x ↦ by
      simp_rw [hgradK]; exact (integrable_const (R x)).sub ((Lp.memLp R).integrable one_le_two)
  have hKp_v : ∀ S V : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), V p.1⟫_ℝ) (μ.prod μ) := fun S V ↦ by
    simp_rw [hgradK]
    have hs := hdiff2 S; have hv := (Lp.memLp V).comp_fst μ
    refine (((memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).1 hs).add
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv)).mono'
      (hs.aestronglyMeasurable.inner hv.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [abs_real_inner_le_norm (S p.1 - S p.2) (V p.1),
      sq_nonneg (‖S p.1 - S p.2‖ - ‖V p.1‖)]
  have hKp : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ) :=
    fun T S ↦ ((hKp_v S T).sub (hKp_v S S)).congr (.of_forall fun p ↦ by simp [inner_sub_right])
  have hKb : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2))
        (μ.prod μ) := fun T S ↦ by
    have hae : (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2)) =ᵐ[μ.prod μ]
        fun p : E × E ↦ (1 / 2 : ℝ) * ‖(T - S : Lp E 2 μ) p.1 - (T - S : Lp E 2 μ) p.2‖ ^ 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_sub T S),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_sub T S)] with p hp1 hp2
      simp only [Function.comp_apply, Pi.sub_apply] at hp1 hp2
      rw [gateauxBregmanDiv_eq_bregmanDivergence (hasFDerivAt_half_norm_sq _).differentiableAt,
        bregmanDivergence_half_norm_sq, hp1, hp2]
      congr 3; abel
    exact ((hsq (T - S)).const_mul (1 / 2 : ℝ)).congr hae.symm
  refine ⟨hKi, hKs, hKp, hKb, fun S ↦ ?_⟩
  have hgm : MemLp (fun x ↦ ∫ y, gradient K (S x - S y) ∂μ) 2 μ := by
    rw [show (fun x ↦ ∫ y, gradient K (S x - S y) ∂μ) = fun x ↦ S x - ∫ y, S y ∂μ from
      funext fun x ↦ by
        simp_rw [hgradK]
        rw [integral_sub (integrable_const (S x)) ((Lp.memLp S).integrable one_le_two),
          integral_const, probReal_univ, one_smul]]
    exact (Lp.memLp S).sub (memLp_const _)
  refine ⟨hgm, gateauxGrad_eq_of_hasGateauxDerivAt fun V ↦ ?_⟩
  obtain ⟨hdiff_int, hinner_eq⟩ := symm_fubini_inner (fun z ↦ by simp [hgradK])
    (hKs S) (hKp_v S V) hgm
  have hpoly : ∀ t : ℝ,
      (1 / 2 : ℝ) * ∫ p : E × E, K ((S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2)
        ∂(μ.prod μ) =
      (1 / 2 : ℝ) * ∫ p : E × E, K (S p.1 - S p.2) ∂(μ.prod μ) +
      t * ((1 / 2 : ℝ) * ∫ p : E × E, ⟪gradient K (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ
        ∂(μ.prod μ)) +
      t ^ 2 * ((1 / 2 : ℝ) * ∫ p : E × E, K (V p.1 - V p.2) ∂(μ.prod μ)) := fun t ↦ by
    have hae : (fun p : E × E ↦ K ((S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2)) =ᵐ[
        μ.prod μ] fun p : E × E ↦ (K (S p.1 - S p.2) +
          t * ⟪gradient K (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ) + t ^ 2 * K (V p.1 - V p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add S (t • V)),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add S (t • V)),
        Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul t V),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul t V)] with p ha1 ha2 hs1 hs2
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply] at ha1 ha2 hs1 hs2
      have hsub : (S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2 =
          (S p.1 - S p.2) + t • (V p.1 - V p.2) := by rw [ha1, ha2, hs1, hs2]; module
      dsimp only [K]; rw [hsub, hgradK, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hi0 := hKi S; have hi1 := hdiff_int.const_mul t; have hi2 := (hKi V).const_mul (t ^ 2)
    have ha1 := integral_add (hi0.add hi1) hi2; have ha0 := integral_add hi0 hi1
    dsimp only [Pi.add_apply] at ha1 ha0
    rw [integral_congr_ae hae, ha1, ha0, integral_const_mul t, integral_const_mul (t ^ 2)]; ring
  change HasDerivAt (fun t : ℝ ↦
    (1 / 2 : ℝ) * ∫ p : E × E, K ((S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2)
      ∂(μ.prod μ)) (innerSL ℝ (hgm.toLp _) V) 0
  rw [funext hpoly, innerSL_apply_apply, hinner_eq]
  set C₀ := (1 / 2 : ℝ) * ∫ p : E × E, K (S p.1 - S p.2) ∂(μ.prod μ)
  set C₁ := (1 / 2 : ℝ) * ∫ p : E × E, ⟪gradient K (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ ∂(μ.prod μ)
  set C₂ := (1 / 2 : ℝ) * ∫ p : E × E, K (V p.1 - V p.2) ∂(μ.prod μ)
  exact ((((hasDerivAt_id (0 : ℝ)).mul_const C₁).const_add C₀).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const C₂)).congr_deriv (by simp)

private lemma radialQuartic_interaction_calculus_of_memLp_top {μ : Measure E}
    [IsProbabilityMeasure μ] (c₄ c₂ : ℝ) (hbdd : ∀ R : Lp E 2 μ, MemLp R ⊤ μ) :
    let K := radialQuartic c₄ c₂
    (∀ R : Lp E 2 μ, Integrable (fun p : E × E ↦ K (R p.1 - R p.2)) (μ.prod μ)) ∧
    (∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient K (R x - R y)) μ) ∧
    (∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ)) ∧
    (∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2))
        (μ.prod μ)) ∧
    (∀ S : Lp E 2 μ, ∃ g : MemLp (fun x ↦ ∫ y, gradient K (S x - S y) ∂μ) 2 μ,
      gateauxGrad (fun Q : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, K (Q p.1 - Q p.2) ∂(μ.prod μ)) S = g.toLp _) := by
  intro K
  have hK_diff : Differentiable ℝ K := fun z ↦ (hasFDerivAt_radialQuartic c₄ c₂ z).differentiableAt
  have hgrad_cont : Continuous (gradient K) := by
    rw [funext (gradient_radialQuartic c₄ c₂)]; fun_prop
  have hdiff_aesm (R : Lp E 2 μ) : AEStronglyMeasurable (fun p : E × E ↦ R p.1 - R p.2)
      (μ.prod μ) := (((Lp.memLp R).comp_fst μ).sub ((Lp.memLp R).comp_snd μ)).aestronglyMeasurable
  have hKi (R : Lp E 2 μ) : Integrable (fun p : E × E ↦ K (R p.1 - R p.2)) (μ.prod μ) := by
    obtain ⟨B, _, hB⟩ := ae_norm_le_of_memLp_top (hbdd R)
    exact integrable_of_gram_continuous (hdiff_aesm R) (hdiff_aesm R) (by positivity)
      (ae_prod_norm_sub_le hB) (ae_prod_norm_sub_le hB)
      (g := fun x ↦ c₄ * x.1.1 ^ 4 + c₂ * x.1.1 ^ 2) (by fun_prop)
  have hKs : ∀ (R : Lp E 2 μ) (x : E), Integrable (fun y ↦ gradient K (R x - R y)) μ :=
    fun R x ↦ by
      obtain ⟨B, _, hB⟩ := ae_norm_le_of_memLp_top (hbdd R)
      refine Integrable.of_bound (hgrad_cont.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const (b := R x)).sub (Lp.aestronglyMeasurable R)))
        ((4 * |c₄| * (‖R x‖ + B) ^ 2 + 2 * |c₂|) * (‖R x‖ + B)) ?_
      filter_upwards [hB] with y hy
      exact norm_gradient_radialQuartic_le c₄ c₂ ((norm_sub_le _ _).trans (by linarith))
  have hKp_v : ∀ S V : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), V p.1⟫_ℝ) (μ.prod μ) := fun S V ↦ by
    obtain ⟨BS, _, hBS⟩ := ae_norm_le_of_memLp_top (hbdd S)
    obtain ⟨BV, _, hBV⟩ := ae_norm_le_of_memLp_top (hbdd V)
    refine Integrable.of_bound ((hgrad_cont.comp_aestronglyMeasurable (hdiff_aesm S)).inner
      ((Lp.memLp V).comp_fst μ).aestronglyMeasurable)
      ((4 * |c₄| * (2 * BS) ^ 2 + 2 * |c₂|) * (2 * BS) * BV) ?_
    filter_upwards [ae_prod_norm_sub_le hBS, Measure.quasiMeasurePreserving_fst.tendsto_ae hBV]
      with p hs hv
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (norm_gradient_radialQuartic_le c₄ c₂ hs) hv (norm_nonneg _) (by positivity))
  have hKp : ∀ T S : Lp E 2 μ,
      Integrable (fun p : E × E ↦ ⟪gradient K (S p.1 - S p.2), T p.1 - S p.1⟫_ℝ) (μ.prod μ) :=
    fun T S ↦ ((hKp_v S T).sub (hKp_v S S)).congr (.of_forall fun p ↦ by simp [inner_sub_right])
  have hodd : ∀ z : E, gradient K (-z) = -gradient K z := fun z ↦ by
    rw [gradient_radialQuartic, gradient_radialQuartic, norm_neg, smul_neg]
  have hgm_fn : ∀ S : Lp E 2 μ, MemLp (fun x ↦ ∫ y, gradient K (S x - S y) ∂μ) 2 μ := fun S ↦ by
    obtain ⟨B, _, hB⟩ := ae_norm_le_of_memLp_top (hbdd S)
    set M₀ := (4 * |c₄| * (2 * B) ^ 2 + 2 * |c₂|) * (2 * B)
    have hprod_g : Integrable (fun p : E × E ↦ gradient K (S p.1 - S p.2)) (μ.prod μ) :=
      Integrable.of_bound (hgrad_cont.comp_aestronglyMeasurable (hdiff_aesm S)) M₀
        ((ae_prod_norm_sub_le hB).mono fun _ hp ↦ norm_gradient_radialQuartic_le c₄ c₂ hp)
    refine MemLp.of_bound hprod_g.aestronglyMeasurable.integral_prod_right' M₀ ?_
    filter_upwards [hB] with x _
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hKs S x).norm
      (integrable_const M₀) (hB.mono fun _ hy ↦ norm_gradient_radialQuartic_le c₄ c₂
      ((norm_sub_le _ _).trans (by linarith)))).trans_eq (by simp [probReal_univ]))
  have hKb : ∀ T S : Lp E 2 μ, Integrable
      (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2)) (μ.prod μ) := by
    intro T S; obtain ⟨hd, _⟩ := symm_fubini_inner hodd (hKs S) (hKp_v S (T - S)) (hgm_fn S)
    have hae : (fun p : E × E ↦ gateauxBregmanDiv K (T p.1 - T p.2) (S p.1 - S p.2)) =ᵐ[μ.prod μ]
        fun p : E × E ↦ K (T p.1 - T p.2) - K (S p.1 - S p.2) -
          ⟪gradient K (S p.1 - S p.2), (T - S : Lp E 2 μ) p.1 - (T - S : Lp E 2 μ) p.2⟫_ℝ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_sub T S),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_sub T S)] with p hp1 hp2
      simp only [Function.comp_apply, Pi.sub_apply] at hp1 hp2
      rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient (hK_diff _), hp1, hp2]; congr 2; abel
    exact (((hKi T).sub (hKi S)).sub hd).congr hae.symm
  refine ⟨hKi, hKs, hKp, hKb, fun S ↦ ⟨hgm_fn S, gateauxGrad_eq_of_hasGateauxDerivAt fun V ↦ ?_⟩⟩
  obtain ⟨hdiff_int, hinner_eq⟩ := symm_fubini_inner hodd (hKs S) (hKp_v S V) (hgm_fn S)
  obtain ⟨BS, _, hBS⟩ := ae_norm_le_of_memLp_top (hbdd S)
  obtain ⟨BV, _, hBV⟩ := ae_norm_le_of_memLp_top (hbdd V)
  let q₂ : E × E → ℝ := fun p ↦ c₄ * (2 * ‖S p.1 - S p.2‖ ^ 2 * ‖V p.1 - V p.2‖ ^ 2 +
    4 * ⟪S p.1 - S p.2, V p.1 - V p.2⟫_ℝ ^ 2) + c₂ * ‖V p.1 - V p.2‖ ^ 2
  let q₃ : E × E → ℝ := fun p ↦ 4 * c₄ * ‖V p.1 - V p.2‖ ^ 2 * ⟪S p.1 - S p.2, V p.1 - V p.2⟫_ℝ
  let q₄ : E × E → ℝ := fun p ↦ c₄ * ‖V p.1 - V p.2‖ ^ 4
  have hq₂_int : Integrable q₂ (μ.prod μ) := integrable_of_gram_continuous (hdiff_aesm S)
    (hdiff_aesm V) (by positivity) (ae_prod_norm_sub_le hBS) (ae_prod_norm_sub_le hBV)
    (g := fun x ↦ c₄ * (2 * x.1.1 ^ 2 * x.1.2 ^ 2 + 4 * x.2 ^ 2) + c₂ * x.1.2 ^ 2) (by fun_prop)
  have hq₃_int : Integrable q₃ (μ.prod μ) := integrable_of_gram_continuous (hdiff_aesm S)
    (hdiff_aesm V) (by positivity) (ae_prod_norm_sub_le hBS) (ae_prod_norm_sub_le hBV)
    (g := fun x ↦ 4 * c₄ * x.1.2 ^ 2 * x.2) (by fun_prop)
  have hq₄_int : Integrable q₄ (μ.prod μ) := integrable_of_gram_continuous (hdiff_aesm S)
    (hdiff_aesm V) (by positivity) (ae_prod_norm_sub_le hBS) (ae_prod_norm_sub_le hBV)
    (g := fun x ↦ c₄ * x.1.2 ^ 4) (by fun_prop)
  have hpoly (t : ℝ) : (1 / 2 : ℝ) * ∫ p : E × E,
      K ((S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2) ∂(μ.prod μ) =
      (1 / 2 : ℝ) * ∫ p : E × E, K (S p.1 - S p.2) ∂(μ.prod μ) + t * ((1 / 2 : ℝ) *
        ∫ p : E × E, ⟪gradient K (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ ∂(μ.prod μ)) +
      t ^ 2 * ((1 / 2 : ℝ) * ∫ p : E × E, q₂ p ∂(μ.prod μ)) + t ^ 3 * ((1 / 2 : ℝ) *
        ∫ p : E × E, q₃ p ∂(μ.prod μ)) + t ^ 4 * ((1 / 2 : ℝ) *
          ∫ p : E × E, q₄ p ∂(μ.prod μ)) := by
    have hae : (fun p : E × E ↦ K ((S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2)) =ᵐ[
        μ.prod μ] fun p : E × E ↦ (((K (S p.1 - S p.2) + t * ⟪gradient K (S p.1 - S p.2),
          V p.1 - V p.2⟫_ℝ) + t ^ 2 * q₂ p) + t ^ 3 * q₃ p) + t ^ 4 * q₄ p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add S (t • V)),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add S (t • V)),
        Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul t V),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul t V)] with p ha1 ha2 hs1 hs2
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply] at ha1 ha2 hs1 hs2
      rw [show (S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2 =
        (S p.1 - S p.2) + t • (V p.1 - V p.2) by rw [ha1, ha2, hs1, hs2]; module]
      dsimp only [K, radialQuartic, q₂, q₃, q₄]; rw [gradient_radialQuartic, real_inner_smul_left]
      have hnsq : ‖(S p.1 - S p.2) + t • (V p.1 - V p.2)‖ ^ 2 = ‖S p.1 - S p.2‖ ^ 2 +
          2 * t * ⟪S p.1 - S p.2, V p.1 - V p.2⟫_ℝ + t ^ 2 * ‖V p.1 - V p.2‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [show ‖(S p.1 - S p.2) + t • (V p.1 - V p.2)‖ ^ 4 =
          (‖(S p.1 - S p.2) + t • (V p.1 - V p.2)‖ ^ 2) ^ 2 by ring, hnsq,
        show ‖S p.1 - S p.2‖ ^ 4 = (‖S p.1 - S p.2‖ ^ 2) ^ 2 by ring,
        show ‖V p.1 - V p.2‖ ^ 4 = (‖V p.1 - V p.2‖ ^ 2) ^ 2 by ring]; ring
    have ha3 := integral_add (((hKi S).add (hdiff_int.const_mul t)).add
      (hq₂_int.const_mul (t ^ 2)) |>.add (hq₃_int.const_mul (t ^ 3))) (hq₄_int.const_mul (t ^ 4))
    have ha2 := integral_add ((hKi S).add (hdiff_int.const_mul t) |>.add
      (hq₂_int.const_mul (t ^ 2))) (hq₃_int.const_mul (t ^ 3))
    have ha1 := integral_add ((hKi S).add (hdiff_int.const_mul t)) (hq₂_int.const_mul (t ^ 2))
    have ha0 := integral_add (hKi S) (hdiff_int.const_mul t)
    dsimp only [Pi.add_apply] at ha3 ha2 ha1 ha0
    rw [integral_congr_ae hae, ha3, ha2, ha1, ha0, integral_const_mul t,
      integral_const_mul (t ^ 2), integral_const_mul (t ^ 3), integral_const_mul (t ^ 4)]; ring
  change HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ p : E × E,
    K ((S + t • V : Lp E 2 μ) p.1 - (S + t • V : Lp E 2 μ) p.2) ∂(μ.prod μ))
    (innerSL ℝ ((hgm_fn S).toLp _) V) 0
  rw [funext hpoly, innerSL_apply_apply, hinner_eq]
  exact ((((((hasDerivAt_id (0 : ℝ)).mul_const ((1 / 2 : ℝ) * ∫ p : E × E,
      ⟪gradient K (S p.1 - S p.2), V p.1 - V p.2⟫_ℝ ∂(μ.prod μ))).const_add ((1 / 2 : ℝ) *
      ∫ p : E × E, K (S p.1 - S p.2) ∂(μ.prod μ))).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const ((1 / 2 : ℝ) * ∫ p : E × E, q₂ p ∂(μ.prod μ)))
    ).fun_add (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const ((1 / 2 : ℝ) * ∫ p : E × E, q₃ p
      ∂(μ.prod μ)))).fun_add (((hasDerivAt_id (0 : ℝ)).pow 4).mul_const ((1 / 2 : ℝ) *
    ∫ p : E × E, q₄ p ∂(μ.prod μ)))).congr_deriv (by simp)

/-- Lifting `1`-relative smoothness of `ringInteractionKernel` wrt `Optimization.quarticKernel` to
`L²(μ)` via `isRelSmoothOn_integral_interaction`. -/
theorem isRelSmoothOn_integral_ringInteraction_quarticKernel_one
    {μ : Measure E} [IsProbabilityMeasure μ] (hbdd : ∀ R : Lp E 2 μ, MemLp R ⊤ μ) :
    IsRelSmoothOn Set.univ 1
      (fun R : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, Optimization.quarticKernel (R p.1 - R p.2) ∂(μ.prod μ))
      (fun R : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, ringInteractionKernel (R p.1 - R p.2) ∂(μ.prod μ)) := by
  have hW_eq : (ringInteractionKernel : E → ℝ) = radialQuartic (1 / 4) (-1 / 2) :=
    funext fun z ↦ by rw [ringInteractionKernel_def, radialQuartic]; ring
  have hK_eq : (Optimization.quarticKernel : E → ℝ) = radialQuartic (1 / 4) (1 / 2) :=
    funext fun z ↦ by rw [Optimization.quarticKernel_def, radialQuartic]
  obtain ⟨hWi, hWs, hWp, hWb, hWg⟩ := radialQuartic_interaction_calculus_of_memLp_top
    (1 / 4) (-1 / 2) hbdd
  obtain ⟨hKi, hKs, hKp, hKb, hKg⟩ := radialQuartic_interaction_calculus_of_memLp_top
    (1 / 4) (1 / 2) hbdd
  rw [← hW_eq] at hWi hWs hWp hWb hWg; rw [← hK_eq] at hKi hKs hKp hKb hKg
  exact isRelSmoothOn_integral_interaction ringInteractionKernel_neg Optimization.quarticKernel_neg
    (fun z ↦ (hasFDerivAt_ringInteractionKernel z).differentiableAt)
    (fun z ↦ (Optimization.hasFDerivAt_quarticKernel z).differentiableAt)
    (fun x y ↦ isRelSmoothOn_ringInteractionKernel_quarticKernel_one x (mem_univ x) y (mem_univ y))
    hWi hKi hWs hKs hWp hKp hWb hKb hWg hKg

/-- Lifting `4`-relative smoothness of `ringInteractionKernel` wrt `Optimization.quarticKernel` to
`L²(μ)` (`main.tex:391`, `appendix/applications.tex:72`). -/
theorem isRelSmoothOn_integral_ringInteraction_quarticKernel_four
    {μ : Measure E} [IsProbabilityMeasure μ] (hbdd : ∀ R : Lp E 2 μ, MemLp R ⊤ μ) :
    IsRelSmoothOn Set.univ 4
      (fun R : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, Optimization.quarticKernel (R p.1 - R p.2) ∂(μ.prod μ))
      (fun R : Lp E 2 μ ↦
        (1 / 2 : ℝ) * ∫ p : E × E, ringInteractionKernel (R p.1 - R p.2) ∂(μ.prod μ)) := by
  intro T hx S hy
  have hK_eq : (Optimization.quarticKernel : E → ℝ) = radialQuartic (1 / 4) (1 / 2) :=
    funext fun z ↦ by rw [Optimization.quarticKernel_def, radialQuartic]
  obtain ⟨hKi, hKs, hKp, _, hKg⟩ := radialQuartic_interaction_calculus_of_memLp_top
    (1 / 4) (1 / 2) hbdd
  rw [← hK_eq] at hKi hKs hKp hKg; obtain ⟨gK, hgK⟩ := hKg S
  have hq : ∀ z : E, GateauxDifferentiableAt ℝ Optimization.quarticKernel z := fun z ↦
    (Optimization.hasFDerivAt_quarticKernel z).hasGateauxDerivAt.gateauxDifferentiableAt
  have hconv : ConvexOn ℝ (Set.univ : Set E) Optimization.quarticKernel :=
    strongConvexOn_zero.mp (Optimization.strongConvexOn_quarticKernel.mono zero_le_one)
  have hnn : 0 ≤ gateauxBregmanDiv (fun R : Lp E 2 μ ↦
      (1 / 2 : ℝ) * ∫ p : E × E, Optimization.quarticKernel (R p.1 - R p.2) ∂(μ.prod μ)) T S := by
    rw [gateauxBregmanDiv_integral_interaction Optimization.quarticKernel_neg
      (fun z ↦ (Optimization.hasFDerivAt_quarticKernel z).differentiableAt) T S
      (hKi T) (hKi S) (hKs S) (hKp T S) gK hgK]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun p ↦ (convexOn_iff_gateauxBregmanDiv_nonneg hq).1 hconv _ _)
  linarith [isRelSmoothOn_integral_ringInteraction_quarticKernel_one hbdd T hx S hy]

/-- On any probability space `(E, μ)`, for `T, S : Lp E 2 μ` with `‖T x‖ ^ 2 ≤ M` and
`‖S x‖ ^ 2 ≤ M` a.e. (`0 ≤ M`), the double-integral interaction Bregman divergence of
`ringInteractionKernel` is bounded by `(12 * M)` times that of `(1 / 2) * ‖·‖ ^ 2`. -/
theorem integral_gateauxBregmanDiv_ringInteraction_le_twelve_mul_half_norm_sq
    {μ : Measure E} [IsProbabilityMeasure μ] {T S : Lp E 2 μ} {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ᵐ x ∂μ, ‖T x‖ ^ 2 ≤ M) (hS : ∀ᵐ x ∂μ, ‖S x‖ ^ 2 ≤ M) :
    (1 / 2 : ℝ) * ∫ p : E × E,
        gateauxBregmanDiv ringInteractionKernel (T p.1 - T p.2) (S p.1 - S p.2) ∂(μ.prod μ) ≤
      (12 * M) * gateauxBregmanDiv
        (fun R : Lp E 2 μ ↦
          (1 / 2 : ℝ) * ∫ p : E × E, (1 / 2 : ℝ) * ‖R p.1 - R p.2‖ ^ 2 ∂(μ.prod μ)) T S := by
  obtain ⟨hK2i, hK2s, hK2p, hK2b, hK2g⟩ := half_norm_sq_interaction_calculus (E := E) (μ := μ)
  obtain ⟨gK2, hgK2⟩ := hK2g S
  rw [gateauxBregmanDiv_integral_interaction (fun z ↦ by simp)
    (fun z ↦ (hasFDerivAt_half_norm_sq z).differentiableAt) T S (hK2i T) (hK2i S) (hK2s S)
    (hK2p T S) gK2 hgK2, ← mul_assoc, mul_comm (12 * M) (1 / 2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← integral_const_mul]
  have hdiffT : AEStronglyMeasurable (fun p : E × E ↦ T p.1 - T p.2) (μ.prod μ) :=
    (((Lp.memLp T).comp_fst μ).sub ((Lp.memLp T).comp_snd μ)).aestronglyMeasurable
  have hdiffS : AEStronglyMeasurable (fun p : E × E ↦ S p.1 - S p.2) (μ.prod μ) :=
    (((Lp.memLp S).comp_fst μ).sub ((Lp.memLp S).comp_snd μ)).aestronglyMeasurable
  have hT_sqrt : ∀ᵐ x ∂μ, ‖T x‖ ≤ Real.sqrt M := hT.mono fun _ hx ↦ Real.le_sqrt_of_sq_le hx
  have hS_sqrt : ∀ᵐ x ∂μ, ‖S x‖ ≤ Real.sqrt M := hS.mono fun _ hx ↦ Real.le_sqrt_of_sq_le hx
  set R := 2 * Real.sqrt M
  have hWb_int : Integrable (fun p : E × E ↦
      gateauxBregmanDiv ringInteractionKernel (T p.1 - T p.2) (S p.1 - S p.2)) (μ.prod μ) := by
    refine (integrable_of_gram_continuous hdiffT hdiffS (by positivity)
      (ae_prod_norm_sub_le hT_sqrt) (ae_prod_norm_sub_le hS_sqrt)
      (g := fun x ↦ ((1 / 4 : ℝ) * x.1.1 ^ 4 - (1 / 2 : ℝ) * x.1.1 ^ 2) -
        ((1 / 4 : ℝ) * x.1.2 ^ 4 - (1 / 2 : ℝ) * x.1.2 ^ 2) -
        (x.1.2 ^ 2 - 1) * (x.2 - x.1.2 ^ 2)) (by fun_prop)).congr (.of_forall fun p ↦ ?_)
    dsimp only; rw [gateauxBregmanDiv_def,
      gateauxGrad_eq_gradient (hasFDerivAt_ringInteractionKernel _).differentiableAt,
      (hasGradientAt_ringInteractionKernel _).gradient, ringInteractionKernel_def,
      ringInteractionKernel_def, real_inner_smul_left,
      inner_sub_right (S p.1 - S p.2) (T p.1 - T p.2) (S p.1 - S p.2),
      real_inner_self_eq_norm_sq, real_inner_comm (S p.1 - S p.2)]
  refine integral_mono_ae hWb_int ((hK2b T S).const_mul (12 * M)) ?_
  filter_upwards [ae_prod_norm_sub_le hT_sqrt, ae_prod_norm_sub_le hS_sqrt] with p hnT hnS
  have hsm := isRelSmoothOn_ringInteractionKernel_half_norm_sq_closedBall R (T p.1 - T p.2)
    (by rwa [Metric.mem_closedBall, dist_zero_right]) (S p.1 - S p.2)
    (by rwa [Metric.mem_closedBall, dist_zero_right])
  rwa [show 3 * R ^ 2 = 12 * M by dsimp only [R]; rw [mul_pow, Real.sq_sqrt hM]; ring] at hsm

/-- Repaired `(12 * M)`-smoothness bound on the `L²(μ)` interaction Bregman divergence of
`ringInteractionKernel` wrt `(1 / 2) * ‖·‖ ^ 2` for maps `T, S` bounded in square by `M`
(`appendix/applications.tex:74–77`). -/
theorem gateauxBregmanDiv_ringInteraction_le_twelve_mul_half_norm_sq
    {μ : Measure E} [IsProbabilityMeasure μ] (hbdd : ∀ R : Lp E 2 μ, MemLp R ⊤ μ)
    {T S : Lp E 2 μ} {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ᵐ x ∂μ, ‖T x‖ ^ 2 ≤ M) (hS : ∀ᵐ x ∂μ, ‖S x‖ ^ 2 ≤ M) :
    gateauxBregmanDiv
        (fun R : Lp E 2 μ ↦
          (1 / 2 : ℝ) * ∫ p : E × E, ringInteractionKernel (R p.1 - R p.2) ∂(μ.prod μ)) T S ≤
      (12 * M) * gateauxBregmanDiv
        (fun R : Lp E 2 μ ↦
          (1 / 2 : ℝ) * ∫ p : E × E, (1 / 2 : ℝ) * ‖R p.1 - R p.2‖ ^ 2 ∂(μ.prod μ)) T S := by
  have hW_eq : (ringInteractionKernel : E → ℝ) = radialQuartic (1 / 4) (-1 / 2) :=
    funext fun z ↦ by rw [ringInteractionKernel_def, radialQuartic]; ring
  obtain ⟨hWi, hWs, hWp, _, hWg⟩ := radialQuartic_interaction_calculus_of_memLp_top
    (1 / 4) (-1 / 2) hbdd
  rw [← hW_eq] at hWi hWs hWp hWg; obtain ⟨gW, hgW⟩ := hWg S
  rw [gateauxBregmanDiv_integral_interaction ringInteractionKernel_neg
    (fun z ↦ (hasFDerivAt_ringInteractionKernel z).differentiableAt) T S (hWi T) (hWi S)
    (hWs S) (hWp T S) gW hgW]
  exact integral_gateauxBregmanDiv_ringInteraction_le_twelve_mul_half_norm_sq hM hT hS

end L2InteractionLifting

end RingInteractionEnergy

/-! ### 3. Preconditioned Ill-Conditioned Interaction Kernels -/

section PreconditionedInteractionKernels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Preconditioned quadratic norm square `z^T S⁻¹ z` (`main.tex:391`, `applications.tex:83`). -/
def quadFormInv (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ := ⟪z, S⁻¹.toEuclideanLin z⟫_ℝ

/-- Definitional formula for `quadFormInv`. -/
theorem quadFormInv_def (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    quadFormInv S z = ⟪z, S⁻¹.toEuclideanLin z⟫_ℝ := rfl

@[simp, grind =] theorem quadFormInv_zero (S : Matrix ι ι ℝ) :
    quadFormInv S 0 = 0 := by simp [quadFormInv_def]

@[simp, grind =] theorem quadFormInv_neg (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    quadFormInv S (-z) = quadFormInv S z := by simp [quadFormInv_def]

/-- Ellipsoid interaction kernel `W^S(z) = (1 / 4) * (z^T S⁻¹ z) ^ 2 - (1 / 2) * (z^T S⁻¹ z)`
(`main.tex:391`, `appendix/applications.tex:83`). -/
def precondRingKernel (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 4 : ℝ) * (quadFormInv S z) ^ 2 - (1 / 2 : ℝ) * quadFormInv S z

/-- Definitional formula for `precondRingKernel`. -/
theorem precondRingKernel_def (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    precondRingKernel S z =
      (1 / 4 : ℝ) * (quadFormInv S z) ^ 2 - (1 / 2 : ℝ) * quadFormInv S z := rfl

@[simp, grind =] theorem precondRingKernel_zero (S : Matrix ι ι ℝ) :
    precondRingKernel S 0 = 0 := by simp [precondRingKernel_def]

@[simp, grind =] theorem precondRingKernel_neg (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    precondRingKernel S (-z) = precondRingKernel S z := by simp [precondRingKernel_def]

/-- Preconditioned quadratic kernel `K_2^S(z) = (1 / 2) * (z^T S⁻¹ z)` (`main.tex:392`). -/
def precondQuadKernel (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * quadFormInv S z

/-- Definitional formula for `precondQuadKernel`. -/
theorem precondQuadKernel_def (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    precondQuadKernel S z = (1 / 2 : ℝ) * quadFormInv S z := rfl

@[simp, grind =] theorem precondQuadKernel_zero (S : Matrix ι ι ℝ) :
    precondQuadKernel S 0 = 0 := by simp [precondQuadKernel_def]

@[simp, grind =] theorem precondQuadKernel_neg (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    precondQuadKernel S (-z) = precondQuadKernel S z := by simp [precondQuadKernel_def]

/-- Preconditioned quartic kernel `K_4^S(z) = (1 / 4) * (z^T S⁻¹ z) ^ 2 + (1 / 2) * (z^T S⁻¹ z)`
(`main.tex:392`). -/
def precondQuarticKernel (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 4 : ℝ) * (quadFormInv S z) ^ 2 + (1 / 2 : ℝ) * quadFormInv S z

/-- Definitional formula for `precondQuarticKernel`. -/
theorem precondQuarticKernel_def (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    precondQuarticKernel S z =
      (1 / 4 : ℝ) * (quadFormInv S z) ^ 2 + (1 / 2 : ℝ) * quadFormInv S z := rfl

@[simp, grind =] theorem precondQuarticKernel_zero (S : Matrix ι ι ℝ) :
    precondQuarticKernel S 0 = 0 := by simp [precondQuarticKernel_def]

@[simp, grind =] theorem precondQuarticKernel_neg (S : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    precondQuarticKernel S (-z) = precondQuarticKernel S z := by simp [precondQuarticKernel_def]

private lemma inner_toEuclideanLin_left_right (A B : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin y⟫_ℝ = ⟪x, (Aᵀ * B).toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change (B *ᵥ y.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = ((Aᵀ * B) *ᵥ y.ofLp) ⬝ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

private lemma transpose_mul_sqrt_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S⁻¹)ᵀ * CFC.sqrt S⁻¹ = S⁻¹ := by
  classical
  have hh : (CFC.sqrt S⁻¹).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S⁻¹)).isHermitian
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hh.eq]
  exact CFC.sqrt_mul_sqrt_self S⁻¹ hS.inv.posSemidef.nonneg

/-- Change-of-variables identity `quadFormInv S z = ‖(CFC.sqrt S⁻¹).toEuclideanLin z‖ ^ 2`. -/
theorem quadFormInv_eq_norm_sqrt_inv_sq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ ι) :
    quadFormInv S z = ‖(CFC.sqrt S⁻¹).toEuclideanLin z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left_right,
    transpose_mul_sqrt_inv hS, quadFormInv_def]

/-- `(CFC.sqrt S⁻¹).toEuclideanLin` is a linear bijection when `hS : S.PosDef`. -/
theorem bijective_toEuclideanLin_sqrt_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Function.Bijective (CFC.sqrt S⁻¹).toEuclideanLin := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit
  have hinj : Function.Injective (CFC.sqrt S⁻¹).toEuclideanLin := fun x y hxy ↦ by
    have hz0 : (CFC.sqrt S⁻¹).toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hinv0 : S⁻¹.toEuclideanLin (x - y) = 0 := by
      rw [← transpose_mul_sqrt_inv hS]; ext i
      simp only [Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec]
      change ((CFC.sqrt S⁻¹)ᵀ *ᵥ ((CFC.sqrt S⁻¹).toEuclideanLin (x - y)).ofLp) i = 0
      rw [hz0]; simp
    apply sub_eq_zero.1; ext i
    have hmul : (S.toEuclideanLin (S⁻¹.toEuclideanLin (x - y))) i = (x - y) i := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hdet]
    rw [← hmul, hinv0, map_zero]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Composition formulas reducing `precondRingKernel S`, `precondQuadKernel S`, and
`precondQuarticKernel S` via `(CFC.sqrt S⁻¹).toEuclideanLin`. -/
theorem precondKernels_eq_comp_sqrt_inv {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ ι) :
    precondRingKernel S z = ringInteractionKernel ((CFC.sqrt S⁻¹).toEuclideanLin z) ∧
    precondQuadKernel S z = (1 / 2 : ℝ) * ‖(CFC.sqrt S⁻¹).toEuclideanLin z‖ ^ 2 ∧
    precondQuarticKernel S z = Optimization.quarticKernel ((CFC.sqrt S⁻¹).toEuclideanLin z) := by
  have hq := quadFormInv_eq_norm_sqrt_inv_sq hS z
  exact ⟨by rw [precondRingKernel_def, ringInteractionKernel_def, hq]; ring,
    by rw [precondQuadKernel_def, hq],
    by rw [precondQuarticKernel_def, Optimization.quarticKernel_def, hq]; ring⟩

private lemma gateauxBregmanDiv_comp_clm {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {φ : H₂ → ℝ} (L : H₁ →L[ℝ] H₂)
    {x y : H₁} (hφ : DifferentiableAt ℝ φ (L y)) :
    gateauxBregmanDiv (fun z ↦ φ (L z)) x y = gateauxBregmanDiv φ (L x) (L y) := by
  have hcomp : HasFDerivAt (fun z ↦ φ (L z)) ((fderiv ℝ φ (L y)).comp L) y :=
    hφ.hasFDerivAt.comp y L.hasFDerivAt
  rw [gateauxBregmanDiv_eq_bregmanDivergence hcomp.differentiableAt, hcomp.bregmanDivergence_eq,
    gateauxBregmanDiv_eq_bregmanDivergence hφ, hφ.hasFDerivAt.bregmanDivergence_eq,
    ContinuousLinearMap.comp_apply, map_sub]

private lemma gateauxBregmanDiv_precond_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x y : EuclideanSpace ℝ ι) :
    let L := (CFC.sqrt S⁻¹).toEuclideanLin
    gateauxBregmanDiv (precondRingKernel S) x y =
      gateauxBregmanDiv ringInteractionKernel (L x) (L y) ∧
    gateauxBregmanDiv (precondQuadKernel S) x y =
      gateauxBregmanDiv (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (L x) (L y) ∧
    gateauxBregmanDiv (precondQuarticKernel S) x y =
      gateauxBregmanDiv Optimization.quarticKernel (L x) (L y) := by
  let Lc := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S⁻¹)
  have hco : ∀ z, Lc z = (CFC.sqrt S⁻¹).toEuclideanLin z := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [show precondRingKernel S = fun z ↦ ringInteractionKernel (Lc z) from funext fun z ↦ by
      rw [hco]; exact (precondKernels_eq_comp_sqrt_inv hS z).1, gateauxBregmanDiv_comp_clm Lc
      (hasFDerivAt_ringInteractionKernel (Lc y)).differentiableAt]; rfl
  · rw [show precondQuadKernel S = fun z ↦ (1 / 2 : ℝ) * ‖Lc z‖ ^ 2 from funext fun z ↦ by
      rw [hco]; exact (precondKernels_eq_comp_sqrt_inv hS z).2.1,
      gateauxBregmanDiv_comp_clm Lc (hasFDerivAt_half_norm_sq (Lc y)).differentiableAt]; rfl
  · rw [show precondQuarticKernel S = fun z ↦ Optimization.quarticKernel (Lc z) from
      funext fun z ↦ by rw [hco]; exact (precondKernels_eq_comp_sqrt_inv hS z).2.2,
      gateauxBregmanDiv_comp_clm Lc
        (Optimization.hasFDerivAt_quarticKernel (Lc y)).differentiableAt]; rfl

/-- `precondQuarticKernel S` is convex on `Set.univ` for `hS : S.PosDef`. -/
theorem convexOn_precondQuarticKernel {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ConvexOn ℝ Set.univ (precondQuarticKernel S) := by
  rw [show precondQuarticKernel S = Optimization.quarticKernel ∘ (CFC.sqrt S⁻¹).toEuclideanLin from
    funext fun z ↦ (precondKernels_eq_comp_sqrt_inv hS z).2.2]
  exact (strongConvexOn_zero.mp (Optimization.strongConvexOn_quarticKernel.mono
    zero_le_one)).comp_linearMap (CFC.sqrt S⁻¹).toEuclideanLin

/-- Sharp `1`-relative smoothness of `precondRingKernel S` wrt `precondQuarticKernel S`. -/
theorem isRelSmoothOn_precondRingKernel_precondQuarticKernel_one {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    IsRelSmoothOn Set.univ 1 (precondQuarticKernel S) (precondRingKernel S) := fun x _ y _ ↦ by
  rw [(gateauxBregmanDiv_precond_eq hS x y).1, (gateauxBregmanDiv_precond_eq hS x y).2.2]
  exact isRelSmoothOn_ringInteractionKernel_quarticKernel_one _ (mem_univ _) _ (mem_univ _)

/-- `4`-relative smoothness of `precondRingKernel S` wrt `precondQuarticKernel S`
(`main.tex:391–392`). -/
theorem isRelSmoothOn_precondRingKernel_precondQuarticKernel {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsRelSmoothOn Set.univ 4 (precondQuarticKernel S) (precondRingKernel S) := fun x _ y _ ↦ by
  rw [(gateauxBregmanDiv_precond_eq hS x y).1, (gateauxBregmanDiv_precond_eq hS x y).2.2]
  exact isRelSmoothOn_ringInteractionKernel_quarticKernel_four _ (mem_univ _) _ (mem_univ _)

/-- `(3 * M)`-relative smoothness of `precondRingKernel S` wrt `precondQuadKernel S` on
`{z | quadFormInv S z ≤ M}` (`0 ≤ M`, `appendix/applications.tex:95–98`). -/
theorem isRelSmoothOn_precondRingKernel_precondQuadKernel {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {M : ℝ} (hM : 0 ≤ M) :
    IsRelSmoothOn {z | quadFormInv S z ≤ M} (3 * M)
      (precondQuadKernel S) (precondRingKernel S) := fun x hx y hy ↦ by
  rw [(gateauxBregmanDiv_precond_eq hS x y).1, (gateauxBregmanDiv_precond_eq hS x y).2.1]
  have hmem : ∀ z, quadFormInv S z ≤ M →
      (CFC.sqrt S⁻¹).toEuclideanLin z ∈ Metric.closedBall 0 (Real.sqrt M) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le (by rwa [← quadFormInv_eq_norm_sqrt_inv_sq hS])
  simpa only [Real.sq_sqrt hM] using isRelSmoothOn_ringInteractionKernel_half_norm_sq_closedBall
    (Real.sqrt M) _ (hmem x hx) _ (hmem y hy)

/-- Preconditioned Hessian quadratic-form inequality (`appendix/applications.tex:97`). -/
theorem precondRingKernel_hessian_quadForm_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {z : EuclideanSpace ℝ ι} {M : ℝ} (hz : quadFormInv S z ≤ M) (v : EuclideanSpace ℝ ι) :
    2 * ⟪z, S⁻¹.toEuclideanLin v⟫_ℝ ^ 2 + (quadFormInv S z - 1) * quadFormInv S v ≤
      3 * M * quadFormInv S v := by
  rw [show ⟪z, S⁻¹.toEuclideanLin v⟫_ℝ = ⟪(CFC.sqrt S⁻¹).toEuclideanLin z,
      (CFC.sqrt S⁻¹).toEuclideanLin v⟫_ℝ by
    rw [inner_toEuclideanLin_left_right, transpose_mul_sqrt_inv hS],
    quadFormInv_eq_norm_sqrt_inv_sq hS z, quadFormInv_eq_norm_sqrt_inv_sq hS v]
  rw [quadFormInv_eq_norm_sqrt_inv_sq hS z] at hz
  have hb := inner_ringInteractionHessian_le_of_norm_sq_le hz ((CFC.sqrt S⁻¹).toEuclideanLin v)
  exact hb.1.trans hb.2

/-- Gradient of `precondQuadKernel S`: `∇ K_2^S(z) = S⁻¹.toEuclideanLin z`. -/
theorem hasGradientAt_precondQuadKernel {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ ι) :
    HasGradientAt (precondQuadKernel S) (S⁻¹.toEuclideanLin z) z := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S⁻¹)
  have hco : ∀ w, L w = (CFC.sqrt S⁻¹).toEuclideanLin w := fun _ ↦ rfl
  rw [show precondQuadKernel S = (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) ∘ L from funext fun w ↦ by
    dsimp [Function.comp_def]; rw [hco]; exact (precondKernels_eq_comp_sqrt_inv hS w).2.1]
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (((hasFDerivAt_half_norm_sq (L z)).comp z L.hasFDerivAt).congr_fderiv ?_)
  ext v; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, hco, hco,
    inner_toEuclideanLin_left_right, transpose_mul_sqrt_inv hS,
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian z v]

/-- Gradient of `precondRingKernel S`: `∇ W^S(z) = S⁻¹.toEuclideanLin ((quadFormInv S z - 1) • z)`.
-/
theorem hasGradientAt_precondRingKernel {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ ι) :
    HasGradientAt (precondRingKernel S)
      (S⁻¹.toEuclideanLin ((quadFormInv S z - 1) • z)) z := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S⁻¹)
  have hco : ∀ w, L w = (CFC.sqrt S⁻¹).toEuclideanLin w := fun _ ↦ rfl
  rw [show precondRingKernel S = ringInteractionKernel ∘ L from funext fun w ↦ by
    dsimp [Function.comp_def]; rw [hco]; exact (precondKernels_eq_comp_sqrt_inv hS w).1]
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (((hasFDerivAt_ringInteractionKernel (L z)).comp z L.hasFDerivAt).congr_fderiv ?_)
  ext v; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, hco, hco,
    map_smul, real_inner_smul_left, real_inner_smul_left, ← quadFormInv_eq_norm_sqrt_inv_sq hS z,
    inner_toEuclideanLin_left_right, transpose_mul_sqrt_inv hS,
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian z v]

/-- Mirror-step `S⁻¹`-cancellation equivalence (`appendix/applications.tex:86–92`). -/
theorem precondQuadKernel_mirror_step_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (T_next m_next x m_k : EuclideanSpace ℝ ι) (γ : ℝ) :
    S⁻¹.toEuclideanLin (T_next - m_next) =
        S⁻¹.toEuclideanLin (x - m_k) - γ • S⁻¹.toEuclideanLin ((quadFormInv S x - 1) • x) ↔
      T_next - m_next = x - m_k - γ • ((quadFormInv S x - 1) • x) := by
  rw [← map_smul, ← map_sub]; refine ⟨fun h ↦ ?_, congrArg S⁻¹.toEuclideanLin⟩
  have hmul : ∀ w : EuclideanSpace ℝ ι, S.toEuclideanLin (S⁻¹.toEuclideanLin w) = w := fun w ↦ by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit)]
  simpa only [hmul] using congrArg S.toEuclideanLin h

private lemma toEuclideanLin_inv_mul {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (w : EuclideanSpace ℝ ι) :
    Λ⁻¹.toEuclideanLin (Λ.toEuclideanLin w) = w := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul Λ ((Matrix.isUnit_iff_isUnit_det Λ).1 hΛ.isUnit)]

private lemma hasGradientAt_half_inner_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H}
    (hP : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (S : H) :
    HasGradientAt (fun R : H ↦ (1 / 2 : ℝ) * ⟪R, P R⟫_ℝ) (P S) S := by
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr (((HasFDerivAt.inner ℝ (hasFDerivAt_id S)
    P.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
  ext v; change (1 / 2 : ℝ) * (⟪S, P v⟫_ℝ + ⟪v, P S⟫_ℝ) = innerSL ℝ (P S) v
  rw [innerSL_apply_apply, ← hP S v, real_inner_comm v]; ring

private lemma gateauxGrad_half_inner_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H}
    (hP : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (S : H) :
    gateauxGrad (fun R : H ↦ (1 / 2 : ℝ) * ⟪R, P R⟫_ℝ) S = P S :=
  gateauxGrad_eq_of_hasGateauxDerivAt
    (hasGradientAt_half_inner_clm hP S).hasFDerivAt.hasGateauxDerivAt

/-- Legendre–Fenchel conjugate and gradient of `precondQuadKernel Λ`
(`appendix/applications.tex:131–133`): `(K_2^Λ)*(y) = (1 / 2) * ⟪y, Λ y⟫` with gradient `Λ y`. -/
theorem fenchelConjReal_precondQuadKernel {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (y : EuclideanSpace ℝ ι) :
    fenchelConjReal (precondQuadKernel Λ) y = (1 / 2 : ℝ) * ⟪y, Λ.toEuclideanLin y⟫_ℝ ∧
      HasGradientAt (fenchelConjReal (precondQuadKernel Λ)) (Λ.toEuclideanLin y) y := by
  have hdiff : ∀ z, GateauxDifferentiableAt ℝ (precondQuadKernel Λ) z := fun z ↦
    (hasGradientAt_precondQuadKernel hΛ z).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt
  have hconv : ConvexOn ℝ Set.univ (precondQuadKernel Λ) :=
    (convexOn_iff_gateauxBregmanDiv_nonneg hdiff).2 fun x z ↦ by
      rw [(gateauxBregmanDiv_precond_eq hΛ x z).2.1, gateauxBregmanDiv_eq_bregmanDivergence
        (hasFDerivAt_half_norm_sq _).differentiableAt, bregmanDivergence_half_norm_sq]; positivity
  have hval : ∀ w, fenchelConjReal (precondQuadKernel Λ) w =
      (1 / 2 : ℝ) * ⟪w, Λ.toEuclideanLin w⟫_ℝ := fun w ↦ by
    have hg : gateauxGrad (precondQuadKernel Λ) (Λ.toEuclideanLin w) = w := by
      rw [gateauxGrad_eq_gradient (hasGradientAt_precondQuadKernel hΛ _).differentiableAt,
        (hasGradientAt_precondQuadKernel hΛ _).gradient, toEuclideanLin_inv_mul hΛ]
    have hfy := fenchelConjReal_gateauxGrad hconv (hdiff (Λ.toEuclideanLin w))
    rw [hg, precondQuadKernel_def, quadFormInv_def, toEuclideanLin_inv_mul hΛ] at hfy
    rw [hfy, real_inner_comm (Λ.toEuclideanLin w) w]; ring
  exact ⟨hval y, (hasGradientAt_half_inner_clm (P := Matrix.toEuclideanCLM (𝕜 := ℝ) Λ)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hΛ.isHermitian) y).congr_of_eventuallyEq
      (.of_forall hval)⟩

private lemma inner_compLpL_matrix {μm : Measure (EuclideanSpace ℝ ι)} (A : Matrix ι ι ℝ)
    (T S : Lp (EuclideanSpace ℝ ι) 2 μm) :
    ⟪T, (Matrix.toEuclideanCLM (𝕜 := ℝ) A).compLpL 2 μm S⟫_ℝ =
      ∫ x, ⟪T x, A.toEuclideanLin (S x)⟫_ℝ ∂μm := by
  rw [L2.inner_def]; exact integral_congr_ae (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).coeFn_compLpL
    S).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)

/-- Equivalence between `precondQuadKernel Λ` mirror descent and `fenchelConjReal`-preconditioned
gradient descent (`appendix/applications.tex:131–133`, `eq:md` vs `eq:pgd`). -/
theorem md_precondQuadKernel_eq_pgd_step {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (gF T_next : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) {τ : ℝ} (hτ : 0 < τ) :
    let μm := ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))
    let φ_ψ : Lp (EuclideanSpace ℝ ι) 2 μm → ℝ := fun R ↦ ∫ x, precondQuadKernel Λ (R x) ∂μm
    let φ_hstar : Lp (EuclideanSpace ℝ ι) 2 μm → ℝ :=
      fun R ↦ ∫ x, fenchelConjReal (precondQuadKernel Λ) (R x) ∂μm
    (φ_hstar = fun R ↦ (1 / 2 : ℝ) * ∫ x, ⟪R x, Λ.toEuclideanLin (R x)⟫_ℝ ∂μm) ∧
    (⇑(gateauxGrad φ_hstar gF) =ᵐ[μm] fun x ↦ Λ.toEuclideanLin (gF x)) ∧
    (IsMinOn (fun T ↦ gateauxBregmanDiv φ_ψ T (idLp μ) + τ * ⟪gF, T - idLp μ⟫_ℝ)
        Set.univ T_next ↔ T_next = idLp μ - τ • gateauxGrad φ_hstar gF) ∧
    (IsMinOn (fun T ↦ gateauxBregmanDiv φ_ψ T (idLp μ) + τ * ⟪gF, T - idLp μ⟫_ℝ)
        Set.univ T_next ↔
      IsMinOn (fun T ↦ τ * φ_ψ (τ⁻¹ • (idLp μ - T)) + ⟪gF, T - idLp μ⟫_ℝ) Set.univ T_next) := by
  intro μm φ_ψ φ_hstar
  let L := (Matrix.toEuclideanCLM (𝕜 := ℝ) Λ).compLpL 2 μm
  let L_inv := (Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹).compLpL 2 μm
  let L_sqrt := (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Λ⁻¹)).compLpL 2 μm
  have hsymm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (X Y : Lp (EuclideanSpace ℝ ι) 2 μm) :
      ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) A).compLpL 2 μm X, Y⟫_ℝ =
        ⟪X, (Matrix.toEuclideanCLM (𝕜 := ℝ) A).compLpL 2 μm Y⟫_ℝ := by
    rw [inner_compLpL_matrix, real_inner_comm, inner_compLpL_matrix]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [real_inner_comm, Matrix.isSymmetric_toEuclideanLin_iff.mpr hA])
  have hs_id : ∀ X Y : Lp (EuclideanSpace ℝ ι) 2 μm, ⟪L_inv X, Y⟫_ℝ = ⟪X, L_inv Y⟫_ℝ :=
    hsymm hΛ.inv.isHermitian
  have hψ_eq (R : Lp (EuclideanSpace ℝ ι) 2 μm) : φ_ψ R = (1 / 2 : ℝ) * ⟪R, L_inv R⟫_ℝ := by
    simp_rw [φ_ψ, precondQuadKernel_def, quadFormInv_def, integral_const_mul]
    rw [inner_compLpL_matrix]
  have hh_eq : φ_hstar = fun R ↦ (1 / 2 : ℝ) * ⟪R, L R⟫_ℝ := funext fun R ↦ by
    simp_rw [φ_hstar, fun y ↦ (fenchelConjReal_precondQuadKernel hΛ y).1, integral_const_mul]
    rw [inner_compLpL_matrix]
  have hgrad_h : gateauxGrad φ_hstar gF = L gF :=
    hh_eq ▸ gateauxGrad_half_inner_clm (hsymm hΛ.isHermitian) gF
  have hdiv (T : Lp (EuclideanSpace ℝ ι) 2 μm) :
      gateauxBregmanDiv φ_ψ T (idLp μ) = φ_ψ (T - idLp μ) := by
    rw [gateauxBregmanDiv_def, funext hψ_eq, gateauxGrad_half_inner_clm hs_id]
    have hcomm : ⟪T, L_inv (idLp μ)⟫_ℝ = ⟪idLp μ, L_inv T⟫_ℝ := by rw [real_inner_comm, hs_id]
    dsimp only; rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
      hcomm, hs_id (idLp μ) T, hs_id (idLp μ) (idLp μ)]; ring
  have hinv_lp : L_inv (L gF) = gF := Lp.ext_iff.2 (by
    filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹).coeFn_compLpL (L gF),
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Λ).coeFn_compLpL gF] with x hx1 hx2
    rw [hx1, hx2]; exact toEuclideanLin_inv_mul hΛ (gF x))
  set T_star : Lp (EuclideanSpace ℝ ι) 2 μm := idLp μ - τ • gateauxGrad φ_hstar gF
  have hsq (T : Lp (EuclideanSpace ℝ ι) 2 μm) :
      gateauxBregmanDiv φ_ψ T (idLp μ) + τ * ⟪gF, T - idLp μ⟫_ℝ =
        (gateauxBregmanDiv φ_ψ T_star (idLp μ) + τ * ⟪gF, T_star - idLp μ⟫_ℝ) +
          φ_ψ (T - T_star) := by
    have hlt : L_inv (T_star - idLp μ) = -(τ • gF) := by
      rw [show T_star - idLp μ = -(τ • L gF) by
        dsimp only [T_star]; rw [hgrad_h, sub_sub_cancel_left], map_neg, map_smul, hinv_lp]
    have hlt1 : ⟪T - T_star, L_inv (T_star - idLp μ)⟫_ℝ = -(τ * ⟪gF, T - T_star⟫_ℝ) := by
      rw [hlt, inner_neg_right, real_inner_smul_right, real_inner_comm]
    have hlt2 : ⟪T_star - idLp μ, L_inv (T - T_star)⟫_ℝ = -(τ * ⟪gF, T - T_star⟫_ℝ) := by
      rw [← hs_id, hlt, inner_neg_left, real_inner_smul_left, real_inner_comm (T - T_star) gF]
    rw [hdiv T, hdiv T_star, hψ_eq, hψ_eq, hψ_eq, show T - idLp μ = (T_star - idLp μ) +
      (T - T_star) by abel, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_add_right, hlt1, hlt2]; ring
  have hpos (R : Lp (EuclideanSpace ℝ ι) 2 μm) : 0 ≤ φ_ψ R ∧ (φ_ψ R = 0 → R = 0) := by
    have hnorm : φ_ψ R = (1 / 2 : ℝ) * ‖L_sqrt R‖ ^ 2 := by
      simp_rw [φ_ψ, (precondKernels_eq_comp_sqrt_inv hΛ _).2.1, integral_const_mul,
        ← real_inner_self_eq_norm_sq]; rw [L2.inner_def]
      exact congrArg ((1 / 2 : ℝ) * ·) (integral_congr_ae
        (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Λ⁻¹)).coeFn_compLpL R).mono fun x hx ↦ by
          dsimp only; rw [hx]; rfl))
    refine ⟨by rw [hnorm]; positivity, fun h0 ↦ Lp.ext_iff.2 ?_⟩
    have h0' : L_sqrt R = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by rw [hnorm] at h0; linarith))
    filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Λ⁻¹)).coeFn_compLpL R,
      Lp.coeFn_zero (EuclideanSpace ℝ ι) 2 μm] with x hx hz
    exact (bijective_toEuclideanLin_sqrt_inv hΛ).1 (by
      rw [hz, Pi.zero_apply, map_zero]
      exact hx.symm.trans (by change L_sqrt R x = _; rw [h0', hz]; rfl))
  have hpgd_eq (T : Lp (EuclideanSpace ℝ ι) 2 μm) :
      τ * φ_ψ (τ⁻¹ • (idLp μ - T)) + ⟪gF, T - idLp μ⟫_ℝ =
        τ⁻¹ * (gateauxBregmanDiv φ_ψ T (idLp μ) + τ * ⟪gF, T - idLp μ⟫_ℝ) := by
    rw [hdiv T, hψ_eq, hψ_eq, show idLp μ - T = -(T - idLp μ) by abel, smul_neg, map_neg,
      map_smul, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
      real_inner_smul_right]; field_simp [hτ.ne']
  refine ⟨funext fun R ↦ by rw [hh_eq]; exact inner_compLpL_matrix Λ R R ▸ rfl,
    hgrad_h ▸ (Matrix.toEuclideanCLM (𝕜 := ℝ) Λ).coeFn_compLpL gF, ⟨fun hmin ↦ ?_, ?_⟩, ?_⟩
  · have hle := isMinOn_iff.1 hmin T_star (mem_univ T_star)
    rw [hsq T_next, hsq T_star, sub_self, show φ_ψ 0 = 0 by simp [φ_ψ]] at hle
    exact sub_eq_zero.1 ((hpos _).2 (le_antisymm (by linarith) (hpos (T_next - T_star)).1))
  · rintro rfl; rw [isMinOn_iff]; intro T _
    rw [hsq T, hsq T_star, sub_self, show φ_ψ 0 = 0 by simp [φ_ψ]]
    linarith [(hpos (T - T_star)).1]
  · simp only [isMinOn_iff]; refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
    · rw [hpgd_eq T_next, hpgd_eq T]; exact mul_le_mul_of_nonneg_left (h T hT) (inv_nonneg.2 hτ.le)
    · have hle := h T hT; rw [hpgd_eq T_next, hpgd_eq T] at hle
      exact le_of_mul_le_mul_left hle (inv_pos.2 hτ)

end PreconditionedInteractionKernels

/-! ### 4. Simplex Negative-Entropy Mirror Map and Softmax Inverse -/

section SimplexMirrorMap

/-- Reduced open simplex `{x ∈ ℝ^d | (∀ i, 0 < x_i) ∧ ∑ i, x_i < 1}` (`applications.tex:246`). -/
def openSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

/-- Definitional formula for `openSimplex`. -/
theorem openSimplex_def (d : ℕ) :
    openSimplex d = {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := rfl

@[simp, grind =] theorem mem_openSimplex_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openSimplex d ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := Iff.rfl

/-- Negative-entropy mirror potential on `openSimplex d` (`appendix/applications.tex:246`). -/
def simplexNegEntropy {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i, x i * Real.log (x i)) + (1 - ∑ i, x i) * Real.log (1 - ∑ i, x i)

/-- Definitional formula for `simplexNegEntropy`. -/
theorem simplexNegEntropy_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    simplexNegEntropy x =
      (∑ i, x i * Real.log (x i)) + (1 - ∑ i, x i) * Real.log (1 - ∑ i, x i) := rfl

/-- Reduced-simplex log-ratio mirror map `∇ψ(x)_i = log x_i - log (1 - ∑ j, x_j)`
(`appendix/applications.tex:248`). -/
def simplexMirrorMap {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ Real.log (x i) - Real.log (1 - ∑ j, x j)

/-- Definitional formula for `simplexMirrorMap`. -/
theorem simplexMirrorMap_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    simplexMirrorMap x = (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
      Real.log (x i) - Real.log (1 - ∑ j, x j) := rfl

@[simp] theorem simplexMirrorMap_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simplexMirrorMap x i = Real.log (x i) - Real.log (1 - ∑ j, x j) := rfl

/-- Reduced-simplex softmax inverse `∇ψ*(y)_i = exp(y_i) / (1 + ∑ j, exp(y_j))`
(`appendix/applications.tex:249`). -/
def simplexSoftmax {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ Real.exp (y i) / (1 + ∑ j, Real.exp (y j))

/-- Definitional formula for `simplexSoftmax`. -/
theorem simplexSoftmax_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    simplexSoftmax y = (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
      Real.exp (y i) / (1 + ∑ j, Real.exp (y j)) := rfl

@[simp] theorem simplexSoftmax_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simplexSoftmax y i = Real.exp (y i) / (1 + ∑ j, Real.exp (y j)) := rfl

/-- `openSimplex d` is convex. -/
theorem convex_openSimplex (d : ℕ) : Convex ℝ (openSimplex d) := by
  rintro x ⟨hx_pos, hx_sum⟩ y ⟨hy_pos, hy_sum⟩ a b ha hb hab; refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy_pos i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx_pos i)) (mul_nonneg hb (hy_pos i).le)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy_sum
    · linarith [mul_lt_mul_of_pos_left hx_sum ha_pos, mul_le_mul_of_nonneg_left hy_sum.le hb]

/-- `openSimplex d` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_openSimplex (d : ℕ) : IsOpen (openSimplex d) := by
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ i : Fin d, EuclideanSpace.proj i
  rw [show openSimplex d = (⋂ i : Fin d, {x | 0 < (EuclideanSpace.proj i) x}) ∩ {x | S x < 1} by
    ext x; simp [openSimplex, S, sum_apply]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    (EuclideanSpace.proj i).continuous).inter (isOpen_lt S.continuous continuous_const)

private lemma hasDerivAt_mul_log {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t :=
  ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht.ne')).congr_deriv (by simp [ht.ne'])

/-- On `openSimplex d`, `simplexNegEntropy` has Fréchet gradient `simplexMirrorMap x`
(`appendix/applications.tex:248`). -/
theorem hasGradientAt_simplexNegEntropy {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openSimplex d) :
    HasGradientAt simplexNegEntropy (simplexMirrorMap x) x := by
  let pr : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hsum_fd := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_mul_log (hx.1 i)).comp_hasFDerivAt x (pr i).hasFDerivAt
  have h1sub := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (pr j).hasFDerivAt (x := x)).const_sub (1 : ℝ)
  have hlast := (hasDerivAt_mul_log (sub_pos.2 hx.2)).comp_hasFDerivAt x h1sub
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  rw [funext simplexNegEntropy_def]; refine (hsum_fd.fun_add hlast).congr_fderiv ?_
  ext v; simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    simplexMirrorMap_apply, add_apply, sum_apply, smul_apply, neg_apply, pr,
    EuclideanSpace.coe_proj, smul_eq_mul, mul_neg, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_sub_log_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (Real.log a - Real.log b) * (a - b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (Real.log_lt_log ha hlt).le) (sub_nonpos.2 hlt.le)
  · simp
  · exact mul_nonneg (sub_nonneg.2 (Real.log_lt_log hb hgt).le) (sub_nonneg.2 hgt.le)

private lemma mul_sub_log_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < (Real.log a - Real.log b) * (a - b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (Real.log_lt_log ha hlt)) (sub_neg.2 hlt)
  · exact mul_pos (sub_pos.2 (Real.log_lt_log hb hgt)) (sub_pos.2 hgt)

/-- `simplexNegEntropy` is strictly convex on `openSimplex d`. -/
theorem strictConvexOn_simplexNegEntropy (d : ℕ) :
    StrictConvexOn ℝ (openSimplex d) simplexNegEntropy := by
  have hf' : ∀ x ∈ openSimplex d,
      HasFDerivWithinAt simplexNegEntropy (innerSL ℝ (simplexMirrorMap x)) (openSimplex d) x :=
    fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_simplexNegEntropy hx)).hasFDerivWithinAt
  rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt (convex_openSimplex d) hf']
  intro x hx y hy hxy
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, x i₀ ≠ y i₀ := by by_contra! h; exact hxy (by ext i; exact h i)
  set rx := 1 - ∑ j, x j; set ry := 1 - ∑ j, y j
  have hsplit : (innerSL ℝ (simplexMirrorMap x) - innerSL ℝ (simplexMirrorMap y)) (x - y) =
      (∑ i : Fin d, (Real.log (x i) - Real.log (y i)) * (x i - y i)) +
        (Real.log rx - Real.log ry) * (rx - ry) := by
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left]
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      simplexMirrorMap_apply]
    have hsum : ∑ i : Fin d, (x.ofLp i - y.ofLp i) * ((Real.log (x.ofLp i) - Real.log rx) -
        (Real.log (y.ofLp i) - Real.log ry)) = ∑ i : Fin d, ((Real.log (x.ofLp i) -
          Real.log (y.ofLp i)) * (x.ofLp i - y.ofLp i) - (Real.log rx - Real.log ry) *
          (x.ofLp i - y.ofLp i)) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    dsimp only [rx, ry]; ring
  rw [hsplit]; exact add_pos_of_pos_of_nonneg (Finset.sum_pos'
    (fun i _ ↦ mul_sub_log_nonneg (hx.1 i) (hy.1 i))
    ⟨i₀, Finset.mem_univ i₀, mul_sub_log_pos (hx.1 i₀) (hy.1 i₀) hi₀⟩)
    (mul_sub_log_nonneg (sub_pos.2 hx.2) (sub_pos.2 hy.2))

/-- `simplexSoftmax` maps all of `EuclideanSpace ℝ (Fin d)` strictly into `openSimplex d`. -/
theorem simplexSoftmax_mem_openSimplex {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    simplexSoftmax y ∈ openSimplex d := by
  have hden : 0 < 1 + ∑ j : Fin d, Real.exp (y j) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (y j)).le)
  refine ⟨fun i ↦ div_pos (Real.exp_pos (y i)) hden, ?_⟩
  simp only [simplexSoftmax_apply, ← Finset.sum_div]; exact (div_lt_one hden).2 (by linarith)

/-- Left inverse identity `simplexSoftmax (simplexMirrorMap x) = x` on `openSimplex d`. -/
theorem simplexSoftmax_comp_simplexMirrorMap {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openSimplex d) : simplexSoftmax (simplexMirrorMap x) = x := by
  set r := 1 - ∑ j : Fin d, x j; have hr : 0 < r := sub_pos.2 hx.2
  have hexp (j : Fin d) : Real.exp (simplexMirrorMap x j) = x j / r := by
    rw [simplexMirrorMap_apply, Real.exp_sub, Real.exp_log (hx.1 j), Real.exp_log hr]
  have hden : 1 + ∑ j : Fin d, Real.exp (simplexMirrorMap x j) = 1 / r := by
    simp_rw [hexp, ← Finset.sum_div]; field_simp [hr.ne']; linarith [sub_add_cancel 1 (∑ j, x j)]
  ext i; rw [simplexSoftmax_apply, hexp i, hden, div_div_div_cancel_right₀ hr.ne', div_one]

/-- Right inverse identity `simplexMirrorMap (simplexSoftmax y) = y` on `ℝ^d`. -/
theorem simplexMirrorMap_comp_simplexSoftmax {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    simplexMirrorMap (simplexSoftmax y) = y := by
  set Z := 1 + ∑ j : Fin d, Real.exp (y j)
  have hZ : 0 < Z :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (y j)).le)
  have hrem : 1 - ∑ j : Fin d, simplexSoftmax y j = 1 / Z := by
    simp only [simplexSoftmax_apply, ← Finset.sum_div]; field_simp [hZ.ne']; dsimp only [Z]; ring
  ext i; rw [simplexMirrorMap_apply, hrem, simplexSoftmax_apply,
    Real.log_div (Real.exp_pos (y i)).ne' hZ.ne', Real.log_exp,
    Real.log_div one_ne_zero hZ.ne', Real.log_one]; ring

/-- Bijection `openSimplex d ≃ EuclideanSpace ℝ (Fin d)` (`appendix/applications.tex:248–250`). -/
def simplexMirrorEquiv (d : ℕ) : openSimplex d ≃ EuclideanSpace ℝ (Fin d) where
  toFun x := simplexMirrorMap x.1
  invFun y := ⟨simplexSoftmax y, simplexSoftmax_mem_openSimplex y⟩
  left_inv x := Subtype.ext (simplexSoftmax_comp_simplexMirrorMap x.2)
  right_inv := simplexMirrorMap_comp_simplexSoftmax

@[simp] theorem simplexMirrorEquiv_apply {d : ℕ} (x : openSimplex d) :
    simplexMirrorEquiv d x = simplexMirrorMap x.1 := rfl

@[simp] theorem simplexMirrorEquiv_symm_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ((simplexMirrorEquiv d).symm y : EuclideanSpace ℝ (Fin d)) = simplexSoftmax y := rfl

/-- Particle mirror-descent step `x_{k+1} = ∇ψ*(∇ψ(x_k) - γ • g_k)` on `openSimplex d`
(`appendix/applications.tex:18, 252`). -/
def simplexMirrorStep {d : ℕ} (γ : ℝ) (x g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  simplexSoftmax (simplexMirrorMap x - γ • g)

/-- Definitional formula for `simplexMirrorStep`. -/
theorem simplexMirrorStep_def {d : ℕ} (γ : ℝ) (x g : EuclideanSpace ℝ (Fin d)) :
    simplexMirrorStep γ x g = simplexSoftmax (simplexMirrorMap x - γ • g) := rfl

/-- `simplexMirrorStep γ x g` stays strictly inside `openSimplex d` for all `γ, x, g`. -/
theorem simplexMirrorStep_mem_openSimplex {d : ℕ} (γ : ℝ) (x g : EuclideanSpace ℝ (Fin d)) :
    simplexMirrorStep γ x g ∈ openSimplex d :=
  simplexSoftmax_mem_openSimplex _

/-- Optimality equivalence `x_next = simplexMirrorStep γ x g ↔ ∇ψ(x_next) = ∇ψ(x) - γ • g`. -/
theorem simplexMirrorStep_eq_iff {d : ℕ} {x_next : EuclideanSpace ℝ (Fin d)}
    (hx_next : x_next ∈ openSimplex d) (γ : ℝ) (x g : EuclideanSpace ℝ (Fin d)) :
    x_next = simplexMirrorStep γ x g ↔
      simplexMirrorMap x_next = simplexMirrorMap x - γ • g := by
  rw [simplexMirrorStep_def]
  refine ⟨fun h ↦ by rw [h, simplexMirrorMap_comp_simplexSoftmax], fun h ↦ ?_⟩
  rw [← simplexSoftmax_comp_simplexMirrorMap hx_next, h]

end SimplexMirrorMap

end Papers.arxiv_2406_08938
