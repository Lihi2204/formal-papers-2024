module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Bregman Divergence Bounds, Global Optimality, and Strong Lyapunov Decay

This module formalizes the convex-analytic foundations and continuous-time Lyapunov comparison
lemma from Jingrong Wei and Long Chen, *Accelerated Over-Relaxation Heavy-Ball Method: Achieving
Global Accelerated Convergence with Broad Generalization* (`arXiv:2406.09772`, staged revision
`arXiv:2406.09772v2`), generalized from finite-dimensional Euclidean space `ℝ^d` to arbitrary real
inner product spaces (assuming completeness only for Hilbert-space global minimizer existence)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Unique minimizer & Fermat optimality**:
  - `Papers.arxiv_2406_09772.bregmanDivergence_eq_sub_inner`,
    `Papers.arxiv_2406_09772.strongConvexOn_univ_iff_bregmanDivergence_ge`
  - `Papers.arxiv_2406_09772.grad_eq_zero_of_isMinOn`,
    `Papers.arxiv_2406_09772.isMinOn_iff_grad_eq_zero_of_convexOn`,
    `Papers.arxiv_2406_09772.bregmanDivergence_eq_sub_of_grad_eq_zero`,
    `Papers.arxiv_2406_09772.bregmanDivergence_eq_sub_of_isMinOn`
  - `Papers.arxiv_2406_09772.existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous`,
    `Papers.arxiv_2406_09772.existsUnique_isMinOn_of_strongConvexOn_of_continuous`,
    `Papers.arxiv_2406_09772.existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt`,
    `Papers.arxiv_2406_09772.existsUnique_grad_eq_zero_of_strongConvexOn`
- **Bregman divergence identities and two-sided bounds**:
  - `Papers.arxiv_2406_09772.inner_grad_sub_eq_bregmanDivergence_add`
  - `Papers.arxiv_2406_09772.half_mul_norm_sub_sq_le_bregmanDivergence`,
    `Papers.arxiv_2406_09772.half_mul_norm_sub_sq_le_bregmanDivergence_of_differentiableAt`,
    `Papers.arxiv_2406_09772.bregmanDivergence_le_half_mul_norm_sub_sq`,
    `Papers.arxiv_2406_09772.div_two_mul_norm_grad_sub_sq_le_bregmanDivergence`,
    `Papers.arxiv_2406_09772.bregmanDivergence_le_div_two_mul_norm_grad_sub_sq`,
    `Papers.arxiv_2406_09772.mul_norm_sub_sq_le_inner_grad_sub`,
    `Papers.arxiv_2406_09772.inner_grad_sub_le_mul_norm_sub_sq`,
    `Papers.arxiv_2406_09772.div_mul_norm_grad_sub_sq_le_inner_grad_sub`,
    `Papers.arxiv_2406_09772.inner_grad_sub_le_div_mul_norm_grad_sub_sq`
  - `Papers.arxiv_2406_09772.bregmanDivergence_bounds_norm_sq`,
    `Papers.arxiv_2406_09772.bregmanDivergence_bounds_grad_norm_sq`,
    `Papers.arxiv_2406_09772.inner_grad_sub_bounds_norm_sq`,
    `Papers.arxiv_2406_09772.inner_grad_sub_bounds_grad_norm_sq`,
    `Papers.arxiv_2406_09772.bregman_bounds`
  - `Papers.arxiv_2406_09772.inner_grad_sub_eq_bregmanDivergence_three_point`
- **Strong Lyapunov lemma**:
  - `Papers.arxiv_2406_09772.strong_lyapunov_exp_decay_Icc`,
    `Papers.arxiv_2406_09772.strong_lyapunov_exp_decay_at`,
    `Papers.arxiv_2406_09772.strong_lyapunov_exp_decay_Ici`,
    `Papers.arxiv_2406_09772.strong_lyapunov_exp_decay`

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):

- Section 1 (Eq. (1), lines 80–97):
  - `strongConvexOn_univ_iff_bregmanDivergence_ge` (strong convexity inequality)
  - `existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous`,
    `existsUnique_isMinOn_of_strongConvexOn_of_continuous`,
    `existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt`,
    `existsUnique_grad_eq_zero_of_strongConvexOn` (existence and uniqueness of `x^*`)
  - `grad_eq_zero_of_isMinOn`, `isMinOn_iff_grad_eq_zero_of_convexOn`,
    `bregmanDivergence_eq_sub_of_grad_eq_zero`, `bregmanDivergence_eq_sub_of_isMinOn`
    (`D_f(x, x^*) = f(x) - f(x^*)` and `∇ f(x^*) = 0`)
- Section 2 (Eq. (12), Lemma 2.1, lines 337–362):
  - `strong_lyapunov_exp_decay_Icc`, `strong_lyapunov_exp_decay_at`,
    `strong_lyapunov_exp_decay_Ici`, `strong_lyapunov_exp_decay` (Strong Lyapunov Lemma)
- Appendix A (lines 1168–1211):
  - `inner_grad_sub_eq_bregmanDivergence_add` (symmetrized Bregman identity)
  - `bregmanDivergence_bounds_norm_sq` (Eq. (30a)),
    `bregmanDivergence_bounds_grad_norm_sq` (Eq. (30b)),
    `inner_grad_sub_bounds_norm_sq` (Eq. (30c)),
    `inner_grad_sub_bounds_grad_norm_sq` (Eq. (30d)),
    `bregman_bounds` (Lemma A.1)
  - `inner_grad_sub_eq_bregmanDivergence_three_point` (Lemma A.2, Eq. (31))
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09772

section OptimalityAndStrongConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product expression for the Bregman divergence `D_f(y, x) = f y - f x - ⟪g x, y - x⟫_ℝ`
when `f` has gradient `g x` at `x`. -/
theorem bregmanDivergence_eq_sub_inner {f : E → ℝ} {g : E → E} {x : E}
    (hx : HasFDerivAt f (innerSL ℝ (g x)) x) (y : E) :
    bregmanDivergence f y x = f y - f x - ⟪g x, y - x⟫_ℝ := by
  rw [hx.bregmanDivergence_eq y, innerSL_apply_apply]

/-- A globally Fréchet-differentiable function `f : E → ℝ` with gradient field `g` is
`μ`-strongly convex on `Set.univ` if and only if
`(μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x` for all `x, y : E`. -/
theorem strongConvexOn_univ_iff_bregmanDivergence_ge {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) :
    StrongConvexOn univ μ f ↔
      ∀ x y : E, (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ (hfg z).hasFDerivWithinAt)]
  simp only [mem_univ, forall_const, innerSL_apply_apply]
  constructor
  · intro h x y
    have hxy := h y x
    rw [bregmanDivergence_eq_sub_inner (hfg x) y, norm_sub_rev y x] at *
    linarith
  · intro h y x
    have hxy := h x y
    rw [bregmanDivergence_eq_sub_inner (hfg x) y] at hxy
    rw [norm_sub_rev y x]
    linarith

/-- First-order Fermat stationarity on an arbitrary real inner product space: at any global
minimizer `xStar` of `f`, any gradient vector `g xStar` representing `fderiv ℝ f xStar` vanishes. -/
theorem grad_eq_zero_of_isMinOn {f : E → ℝ} {g : E → E} {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) (hmin : IsMinOn f univ xStar) :
    g xStar = 0 := by
  have hloc : IsLocalMin f xStar := Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hf0 : innerSL ℝ (g xStar) = 0 := hloc.hasFDerivAt_eq_zero hxStar
  have hsq : ‖g xStar‖ ^ 2 = 0 := by
    have h0 := ContinuousLinearMap.ext_iff.mp hf0 (g xStar)
    simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Fermat optimality equivalence for convex functions on an arbitrary real inner product space:
`xStar` is a global minimizer of `f` if and only if `g xStar = 0`. -/
theorem isMinOn_iff_grad_eq_zero_of_convexOn {f : E → ℝ} {g : E → E} {xStar : E}
    (hf : ConvexOn ℝ univ f) (hxStar : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) :
    IsMinOn f univ xStar ↔ g xStar = 0 := by
  constructor
  · exact grad_eq_zero_of_isMinOn hxStar
  · intro hg0 y _
    have htan := hf.add_inner_le_of_hasFDerivAt hxStar y
    simpa [hg0] using htan

/-- When `g xStar = 0`, the Bregman divergence anchored at `xStar` reduces to the objective gap
`bregmanDivergence f x xStar = f x - f xStar`. -/
theorem bregmanDivergence_eq_sub_of_grad_eq_zero {f : E → ℝ} {g : E → E} {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) (hg0 : g xStar = 0) (x : E) :
    bregmanDivergence f x xStar = f x - f xStar := by
  simp [bregmanDivergence_eq_sub_inner hxStar x, hg0]

/-- At a global minimizer `xStar` of a Fréchet-differentiable function `f`, the Bregman divergence
reduces to `bregmanDivergence f x xStar = f x - f xStar`. -/
theorem bregmanDivergence_eq_sub_of_isMinOn {f : E → ℝ} {g : E → E} {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) (hmin : IsMinOn f univ xStar) (x : E) :
    bregmanDivergence f x xStar = f x - f xStar :=
  bregmanDivergence_eq_sub_of_grad_eq_zero hxStar (grad_eq_zero_of_isMinOn hxStar hmin) x

end OptimalityAndStrongConvexity

section HilbertMinimizerExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence and uniqueness of the global minimizer** on an arbitrary real Hilbert space `H`
for a lower semicontinuous `μ`-strongly convex function `f : H → ℝ` (`0 < μ`). -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous
    {μ : ℝ} {f : H → ℝ} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hlsc : LowerSemicontinuous f) :
    ∃! xStar : H, IsMinOn f univ xStar := by
  have hψ : TauCeti.IsProper (0 : H → EReal) := TauCeti.isProper_coe (0 : H → ℝ)
  have hconv : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  obtain ⟨xStar, ⟨_, hmin⟩, huniq⟩ :=
    TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ (subset_univ _)
      hψ continuous_const.lowerSemicontinuous hconv hμ hf (hlsc.lowerSemicontinuousOn univ)
  have hdom : {x : H | (0 : H → EReal) x ≠ ⊤} = univ := by
    ext x
    simp
  have hobj : TauCeti.compositeObj f (0 : H → EReal) = f := by
    ext x
    simp [TauCeti.compositeObj_zero_right]
  rw [hdom, hobj] at hmin
  refine ⟨xStar, hmin, fun y hy ↦ huniq y ⟨by simp, ?_⟩⟩
  rwa [hdom, hobj]

/-- **Existence and uniqueness of the global minimizer** on an arbitrary real Hilbert space `H`
for a continuous `μ`-strongly convex function `f : H → ℝ` (`0 < μ`). -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_continuous
    {μ : ℝ} {f : H → ℝ} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hcont : Continuous f) :
    ∃! xStar : H, IsMinOn f univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous hμ hf hcont.lowerSemicontinuous

/-- **Existence and uniqueness of the global minimizer** on an arbitrary real Hilbert space `H`
for a Fréchet-differentiable `μ`-strongly convex function `f : H → ℝ` (`0 < μ`). -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt
    {μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hfg : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) :
    ∃! xStar : H, IsMinOn f univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn_of_continuous hμ hf
    (continuous_iff_continuousAt.mpr fun z ↦ (hfg z).continuousAt)

/-- On any real Hilbert space `H`, a Fréchet-differentiable `μ`-strongly convex function (`0 < μ`)
admits a unique global minimizer `xStar`, which is also the unique zero of `g` and satisfies
`bregmanDivergence f x xStar = f x - f xStar` for every `x : H`. -/
theorem existsUnique_grad_eq_zero_of_strongConvexOn
    {μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hfg : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) :
    ∃! xStar : H, g xStar = 0 ∧ IsMinOn f univ xStar ∧
      ∀ x : H, bregmanDivergence f x xStar = f x - f xStar := by
  obtain ⟨xStar, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasFDerivAt hμ hf hfg
  refine ⟨xStar, ⟨grad_eq_zero_of_isMinOn (hfg xStar) hmin, hmin,
    fun x ↦ bregmanDivergence_eq_sub_of_isMinOn (hfg xStar) hmin x⟩, ?_⟩
  rintro y ⟨_, hy_min, _⟩
  exact huniq y hy_min

end HilbertMinimizerExistence

section BregmanLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Symmetrized Bregman identity**: for `f : E → ℝ` Fréchet differentiable at `x` and `y`
with gradients `g x` and `g y`,
`⟪g x - g y, x - y⟫_ℝ = bregmanDivergence f y x + bregmanDivergence f x y`. -/
theorem inner_grad_sub_eq_bregmanDivergence_add {f : E → ℝ} {g : E → E} {x y : E}
    (hx : HasFDerivAt f (innerSL ℝ (g x)) x) (hy : HasFDerivAt f (innerSL ℝ (g y)) y) :
    ⟪g x - g y, x - y⟫_ℝ = bregmanDivergence f y x + bregmanDivergence f x y := by
  have hsymm := hx.bregmanDivergence_add_symm hy
  have hinner : (innerSL ℝ (g x) - innerSL ℝ (g y)) (x - y) = ⟪g x - g y, x - y⟫_ℝ := by
    simp [inner_sub_left]
  linarith

/-- Standalone quadratic lower bound on the Bregman divergence of a `μ`-strongly convex function
differentiable at `x` (without requiring `L`-smoothness):
`(μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x`. -/
theorem half_mul_norm_sub_sq_le_bregmanDivergence_of_differentiableAt {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ μ f) {x : E} (hx : DifferentiableAt ℝ f x) (y : E) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x := by
  have htan := hf.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    hx.hasFDerivAt.hasFDerivWithinAt
  rw [bregmanDivergence_def]
  rw [norm_sub_rev y x] at htan
  linarith

/-- Standalone quadratic lower bound on the Bregman divergence of a `μ`-strongly convex function
with gradient `g x` at `x` (without requiring `L`-smoothness):
`(μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x`. -/
theorem half_mul_norm_sub_sq_le_bregmanDivergence {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ μ f) {x : E} (hx : HasFDerivAt f (innerSL ℝ (g x)) x) (y : E) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x :=
  half_mul_norm_sub_sq_le_bregmanDivergence_of_differentiableAt hf hx.differentiableAt y

/-- Standalone quadratic upper bound on the Bregman divergence of an `L`-smooth function
(without requiring strong convexity): `bregmanDivergence f y x ≤ (L / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_le_half_mul_norm_sub_sq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    bregmanDivergence f y x ≤ (L / 2) * ‖x - y‖ ^ 2 := by
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
  rw [bregmanDivergence_eq_sub_inner (hsmooth.hasFDerivAt x) y]
  rw [norm_sub_rev y x] at hdesc
  linarith

/-- Standalone lower bound on the Bregman divergence of a convex `L`-smooth function (`0 < L`)
in terms of the squared gradient difference (without requiring strong convexity):
`(1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ bregmanDivergence f y x`. -/
theorem div_two_mul_norm_grad_sub_sq_le_bregmanDivergence {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x y : E) :
    (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ bregmanDivergence f y x := by
  have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq x y
  rw [norm_sub_rev (g y) (g x)] at h
  rwa [bregmanDivergence_eq_sub_inner (hsmooth.hasFDerivAt x) y]

/-- Standalone upper bound on the Bregman divergence of a `μ`-strongly convex function (`0 < μ`)
in terms of the squared gradient difference (without requiring `L`-smoothness):
`bregmanDivergence f y x ≤ (1 / (2 * μ)) * ‖g x - g y‖ ^ 2`. -/
theorem bregmanDivergence_le_div_two_mul_norm_grad_sub_sq {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) {x y : E}
    (hx : HasFDerivAt f (innerSL ℝ (g x)) x) (hy : HasFDerivAt f (innerSL ℝ (g y)) y) :
    bregmanDivergence f y x ≤ (1 / (2 * μ)) * ‖g x - g y‖ ^ 2 := by
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt hy x
  have hsq : 0 ≤ ‖(g x - g y) - μ • (x - y)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right, mul_pow]
    at hsq
  have hquad : ⟪g x - g y, x - y⟫_ℝ - μ / 2 * ‖x - y‖ ^ 2 ≤ (1 / (2 * μ)) * ‖g x - g y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * μ))
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hid : 1 / (2 * μ) *
        (‖g x - g y‖ ^ 2 - 2 * (μ * ⟪g x - g y, x - y⟫_ℝ) + μ ^ 2 * ‖x - y‖ ^ 2) =
        (1 / (2 * μ)) * ‖g x - g y‖ ^ 2 - (⟪g x - g y, x - y⟫_ℝ - μ / 2 * ‖x - y‖ ^ 2) := by
      field_simp
      ring
    linarith
  have hin : ⟪g x - g y, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  rw [bregmanDivergence_eq_sub_inner hx y]
  linarith

/-- Standalone strong monotonicity lower bound `μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`
(without requiring `L`-smoothness). -/
theorem mul_norm_sub_sq_le_inner_grad_sub {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ μ f) (hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (x y : E) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ :=
  TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hfg x y

/-- Standalone Lipschitz upper bound `⟪g x - g y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2`
(without requiring convexity). -/
theorem inner_grad_sub_le_mul_norm_sub_sq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    ⟪g x - g y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
  have hcs := real_inner_le_norm (g x - g y) (x - y)
  have hlip := mul_le_mul_of_nonneg_right (hsmooth.lipschitz x y) (norm_nonneg (x - y))
  linarith [show L * ‖x - y‖ * ‖x - y‖ = L * ‖x - y‖ ^ 2 by ring]

/-- Standalone Baillon–Haddad cocoercivity lower bound for convex `L`-smooth potentials (`0 < L`):
`(1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ` (without requiring strong convexity). -/
theorem div_mul_norm_grad_sub_sq_le_inner_grad_sub {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x y : E) :
    (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ :=
  (baillon_haddad_iff hL hsmooth.hasFDerivAt).mp ⟨hf, hsmooth.lipschitz⟩ x y

/-- Standalone upper bound `⟪g x - g y, x - y⟫_ℝ ≤ (1 / μ) * ‖g x - g y‖ ^ 2` for `μ`-strongly
convex potentials (`0 < μ`, without requiring `L`-smoothness). -/
theorem inner_grad_sub_le_div_mul_norm_grad_sub_sq {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) :
    ⟪g x - g y, x - y⟫_ℝ ≤ (1 / μ) * ‖g x - g y‖ ^ 2 := by
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hfg x y
  have hcs := real_inner_le_norm (g x - g y) (x - y)
  by_cases h0 : ‖x - y‖ = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0)
    subst hxy
    simp
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hle : μ * ‖x - y‖ ≤ ‖g x - g y‖ :=
      le_of_mul_le_mul_right
        (by nlinarith : (μ * ‖x - y‖) * ‖x - y‖ ≤ ‖g x - g y‖ * ‖x - y‖) hpos
    have hxy : ‖x - y‖ ≤ (1 / μ) * ‖g x - g y‖ := by
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / μ)
      have hμ0 : μ ≠ 0 := hμ.ne'
      rw [← mul_assoc, one_div_mul_cancel hμ0, one_mul] at hmul
      exact hmul
    nlinarith [norm_nonneg (g x - g y)]

/-- Two-sided squared primal norm bounds on the Bregman divergence of a `μ`-strongly convex,
`L`-smooth function:
`(μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x ≤ (L / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_bounds_norm_sq {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x ∧
      bregmanDivergence f y x ≤ (L / 2) * ‖x - y‖ ^ 2 :=
  ⟨half_mul_norm_sub_sq_le_bregmanDivergence hf (hsmooth.hasFDerivAt x) y,
    bregmanDivergence_le_half_mul_norm_sub_sq hsmooth x y⟩

/-- Two-sided squared gradient-difference bounds on the Bregman divergence of a `μ`-strongly
convex (`0 < μ`), `L`-smooth (`0 < L`) function:
`(1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ bregmanDivergence f y x ≤ (1 / (2 * μ)) * ‖g x - g y‖ ^ 2`. -/
theorem bregmanDivergence_bounds_grad_norm_sq {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ bregmanDivergence f y x ∧
      bregmanDivergence f y x ≤ (1 / (2 * μ)) * ‖g x - g y‖ ^ 2 :=
  ⟨div_two_mul_norm_grad_sub_sq_le_bregmanDivergence hL
      (hf.convexOn (fun _ ↦ by positivity)) hsmooth x y,
    bregmanDivergence_le_div_two_mul_norm_grad_sub_sq hμ hf
      (hsmooth.hasFDerivAt x) (hsmooth.hasFDerivAt y)⟩

/-- Two-sided squared primal norm bounds on the symmetrized Bregman pairing of a `μ`-strongly
convex, `L`-smooth function:
`μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2`. -/
theorem inner_grad_sub_bounds_norm_sq {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ ∧ ⟪g x - g y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 :=
  ⟨mul_norm_sub_sq_le_inner_grad_sub hf hsmooth.hasFDerivAt x y,
    inner_grad_sub_le_mul_norm_sub_sq hsmooth x y⟩

/-- Two-sided squared gradient-difference bounds on the symmetrized Bregman pairing of a
`μ`-strongly convex (`0 < μ`), `L`-smooth (`0 < L`) function:
`(1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ ≤ (1 / μ) * ‖g x - g y‖ ^ 2`. -/
theorem inner_grad_sub_bounds_grad_norm_sq {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ ∧
      ⟪g x - g y, x - y⟫_ℝ ≤ (1 / μ) * ‖g x - g y‖ ^ 2 :=
  ⟨div_mul_norm_grad_sub_sq_le_inner_grad_sub hL
      (hf.convexOn (fun _ ↦ by positivity)) hsmooth x y,
    inner_grad_sub_le_div_mul_norm_grad_sub_sq hμ hf hsmooth.hasFDerivAt x y⟩

/-- **Four two-sided Bregman and symmetrized-Bregman bounds** for a `μ`-strongly convex
(`0 < μ`), `L`-smooth (`0 < L`) function `f : E → ℝ` with gradient field `g : E → E` on an
arbitrary real inner product space `E`. -/
theorem bregman_bounds {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    ((μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence f y x ∧
      bregmanDivergence f y x ≤ (L / 2) * ‖x - y‖ ^ 2) ∧
    ((1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ bregmanDivergence f y x ∧
      bregmanDivergence f y x ≤ (1 / (2 * μ)) * ‖g x - g y‖ ^ 2) ∧
    (μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ ∧ ⟪g x - g y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2) ∧
    ((1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ ∧
      ⟪g x - g y, x - y⟫_ℝ ≤ (1 / μ) * ‖g x - g y‖ ^ 2) :=
  ⟨bregmanDivergence_bounds_norm_sq hf hsmooth x y,
    bregmanDivergence_bounds_grad_norm_sq hμ hL hf hsmooth x y,
    inner_grad_sub_bounds_norm_sq hf hsmooth x y,
    inner_grad_sub_bounds_grad_norm_sq hμ hL hf hsmooth x y⟩

/-- **Three-point Bregman divergence identity**: for any `f : E → ℝ` Fréchet differentiable at `x`
and `y` with gradients `g x` and `g y`, and any `z : E`,
`⟪g y - g x, y - z⟫_ℝ =`
`bregmanDivergence f z y + bregmanDivergence f y x - bregmanDivergence f z x`. -/
theorem inner_grad_sub_eq_bregmanDivergence_three_point {f : E → ℝ} {g : E → E} {x y z : E}
    (hx : HasFDerivAt f (innerSL ℝ (g x)) x) (hy : HasFDerivAt f (innerSL ℝ (g y)) y) :
    ⟪g y - g x, y - z⟫_ℝ =
      bregmanDivergence f z y + bregmanDivergence f y x - bregmanDivergence f z x := by
  have h3 := hy.bregmanDivergence_three_point hx z
  have hinner : (innerSL ℝ (g y) - innerSL ℝ (g x)) (z - y) = -⟪g y - g x, y - z⟫_ℝ := by
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply,
      show z - y = -(y - z) by abel, inner_neg_right, inner_neg_right, inner_sub_left]
    ring
  linarith

end BregmanLemmas

section StrongLyapunov

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- **Strong Lyapunov Lemma on `[0, T]`**: if `E : Z → ℝ` has gradient field `gradE : Z → Z`,
`G : Z → Z` satisfies `c * E w ≤ -⟪gradE w, G w⟫_ℝ` for every `w : Z`, and `z : ℝ → Z` is
continuous on `Icc 0 T` with `HasDerivAt z (G (z s)) s` on `Ioo 0 T`, then
`E (z t) ≤ Real.exp (-c * t) * E (z 0)` for every `t ∈ Icc 0 T`. In particular, when `0 < c`,
`E (z t)` decays exponentially at rate `c`. -/
theorem strong_lyapunov_exp_decay_Icc {G : Z → Z} {E : Z → ℝ} {gradE : Z → Z} {c T : ℝ}
    (hE : ∀ w : Z, HasFDerivAt E (innerSL ℝ (gradE w)) w)
    (hlyap : ∀ w : Z, c * E w ≤ -⟪gradE w, G w⟫_ℝ) {z : ℝ → Z}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt z (G (z s)) s) :
    ∀ t ∈ Icc 0 T, E (z t) ≤ Real.exp (-c * t) * E (z 0) := by
  intro t ht
  have hE_cont : Continuous E :=
    continuous_iff_continuousAt.mpr fun w ↦ (hE w).continuousAt
  have hcomp_cont : ContinuousOn (fun s ↦ E (z s)) (Icc 0 t) :=
    hE_cont.comp_continuousOn (hz_cont.mono (Icc_subset_Icc le_rfl ht.2))
  have hcomp_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ E (z r)) ⟪gradE (z s), G (z s)⟫_ℝ s := fun s hs ↦ by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hcomp := (hE (z s)).comp_hasDerivAt s (hz_deriv s hsT)
    simpa [Function.comp_def, innerSL_apply_apply] using hcomp
  have hineq : ∀ s ∈ Ioo 0 t, ⟪gradE (z s), G (z s)⟫_ℝ ≤ (-c) * E (z s) := fun s _ ↦ by
    linarith [hlyap (z s)]
  have hbound := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hcomp_cont
    continuousOn_const intervalIntegrable_const hcomp_deriv hineq
  have hint : ∫ _s in (0 : ℝ)..t, (-c) = -c * t := by
    simp [intervalIntegral.integral_const, mul_comm]
  rw [hint, mul_comm (E (z 0)) (Real.exp (-c * t))] at hbound
  exact hbound

/-- **Strong Lyapunov Lemma at horizon `T`** (`0 ≤ T`): endpoint form of
`strong_lyapunov_exp_decay_Icc` yielding `E (z T) ≤ Real.exp (-c * T) * E (z 0)`. -/
theorem strong_lyapunov_exp_decay_at {G : Z → Z} {E : Z → ℝ} {gradE : Z → Z} {c T : ℝ}
    (hT : 0 ≤ T) (hE : ∀ w : Z, HasFDerivAt E (innerSL ℝ (gradE w)) w)
    (hlyap : ∀ w : Z, c * E w ≤ -⟪gradE w, G w⟫_ℝ) {z : ℝ → Z}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt z (G (z s)) s) :
    E (z T) ≤ Real.exp (-c * T) * E (z 0) :=
  strong_lyapunov_exp_decay_Icc hE hlyap hz_cont hz_deriv T (right_mem_Icc.mpr hT)

/-- **Strong Lyapunov Lemma on `[0, ∞)` (right-open derivative)**: if `z` is continuous on `Ici 0`
and satisfies `HasDerivAt z (G (z s)) s` for all `s > 0`, then
`E (z t) ≤ Real.exp (-c * t) * E (z 0)` for all `t ≥ 0`. -/
theorem strong_lyapunov_exp_decay_Ici {G : Z → Z} {E : Z → ℝ} {gradE : Z → Z} {c : ℝ}
    (hE : ∀ w : Z, HasFDerivAt E (innerSL ℝ (gradE w)) w)
    (hlyap : ∀ w : Z, c * E w ≤ -⟪gradE w, G w⟫_ℝ) {z : ℝ → Z}
    (hz_cont : ContinuousOn z (Ici 0))
    (hz_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt z (G (z s)) s) :
    ∀ t ≥ (0 : ℝ), E (z t) ≤ Real.exp (-c * t) * E (z 0) := fun t ht ↦
  strong_lyapunov_exp_decay_Icc hE hlyap (hz_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hz_deriv s hs.1) t (right_mem_Icc.mpr ht)

/-- **Global Strong Lyapunov Lemma on `[0, ∞)`**: if `z : ℝ → Z` satisfies
`HasDerivAt z (G (z s)) s` for all `s ≥ 0`, then `E (z t) ≤ Real.exp (-c * t) * E (z 0)` for
all `t ≥ 0`. -/
theorem strong_lyapunov_exp_decay {G : Z → Z} {E : Z → ℝ} {gradE : Z → Z} {c : ℝ}
    (hE : ∀ w : Z, HasFDerivAt E (innerSL ℝ (gradE w)) w)
    (hlyap : ∀ w : Z, c * E w ≤ -⟪gradE w, G w⟫_ℝ) {z : ℝ → Z}
    (hz_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt z (G (z s)) s) :
    ∀ t ≥ (0 : ℝ), E (z t) ≤ Real.exp (-c * t) * E (z 0) :=
  strong_lyapunov_exp_decay_Ici hE hlyap
    (fun s hs ↦ (hz_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hz_deriv s hs.le)

end StrongLyapunov

end Papers.arxiv_2406_09772
