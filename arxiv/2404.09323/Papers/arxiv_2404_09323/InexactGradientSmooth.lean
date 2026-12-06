module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

/-!
# Inexact Gradient Iteration, Smoothness, PL Bridges, and Convex Convergence

Formalization of the optimization preliminaries and convex convergence rate (`\label{ie4}`,
`\label{cov}`, `\label{Lcondition}`, `\label{covv}`, `\label{thm4}`, `\label{PL}`, `\label{SC}`)
from Section 4.3 of Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression
for PDE-constrained optimization with a data assimilation application" (`arXiv:2404.09323`).

## Main declarations

* `Papers.arxiv_2404_09323.InexactGradient.inexactGradIter`: recursive inexact gradient sequence.
* `Papers.arxiv_2404_09323.InexactGradient.IsLDescent`, `isLDescent_of_hasLipschitzGrad`,
  `IsStronglyConvex`, `isStronglyConvex_iff_strongConvexOn`,
  `tauCeti_isPolyakLojasiewicz_sInf_iff`, `tauCeti_isPolyakLojasiewicz_of_isMinOn_iff`:
  `L`-descent, strong convexity, and canonical `TauCeti.IsPolyakLojasiewicz` bridges.
* `Papers.arxiv_2404_09323.InexactGradient.convex_first_order_ge`,
  `sq_norm_grad_div_two_mul_le_sub_sInf`, `sq_norm_grad_div_two_mul_le_sub_min`:
  supporting hyperplane and self-bounding gradient inequalities.
* `Papers.arxiv_2404_09323.InexactGradient.inexactGrad_strict_descent`,
  `inexactGrad_convex_rate`: strict descent and sublinear `O(1 / k)` convex rate.
* `Papers.arxiv_2404_09323.InexactGradient.counterexample_lemma_cov_reversed`,
  `counterexample_literal_PL_forces_const`:
  sharpness counterexamples for `\label{cov}` and `\label{PL}`.

## Source correspondence

From `sn-article.tex`: `\label{ie4}`, `\label{cov}`
(`\label{covex}`), `\label{Lcondition}`, `\label{covv}` (`\label{gradientbound}`), `\label{thm4}`
(`\label{K0}`), `\label{PL}`, and `\label{SC}`.

## Formalization notes

* `\label{cov}` (`\label{covex}`): reversed inequality `≤` (repaired in `convex_first_order_ge`).
* `\label{PL}`: `J(y)` instead of `J(x)` on the LHS (counterexample
  `counterexample_literal_PL_forces_const`; bridged to `TauCeti.IsPolyakLojasiewicz`).
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2404_09323.InexactGradient

/-- Convert `HasGradientAt J (g x) x` to `HasFDerivAt J (innerSL ℝ (g x)) x`. -/
theorem hasFDerivAt_innerSL_of_hasGradientAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {J : X → ℝ} {g : X → X} {x : X}
    (h : HasGradientAt J (g x) x) : HasFDerivAt J (innerSL ℝ (g x)) x :=
  h.hasFDerivAt.congr_fderiv (by ext v; simp)

private lemma hasGradientAt_mul_sq_real (c x : ℝ) :
    HasGradientAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro r hr
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr hc)] with w hw
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
  have hexp : c * (x + w) ^ 2 - c * x ^ 2 - ⟪2 * c * x, w⟫_ℝ = c * w ^ 2 := by
    simp [RCLike.inner_apply]; ring
  rw [hexp, Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs]
  have h1 : |c| * |w| ≤ (|c| + 1) * |w| := by nlinarith [abs_nonneg w]
  have h2 : (|c| + 1) * |w| < r := (lt_div_iff₀' hc).1 hw
  calc |c| * |w| ^ 2 = (|c| * |w|) * |w| := by ring
    _ ≤ r * |w| := mul_le_mul_of_nonneg_right (h1.trans h2.le) (abs_nonneg w)

/-- At a global minimizer `xStar`, `range J` is bounded below with `sInf (range J) = J xStar`. -/
theorem sInf_range_eq_of_isMinOn {X : Type*} {J : X → ℝ} {xStar : X}
    (hmin : IsMinOn J univ xStar) : BddBelow (range J) ∧ sInf (range J) = J xStar := by
  have hbdd : BddBelow (range J) := ⟨J xStar, by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)⟩
  refine ⟨hbdd, le_antisymm (csInf_le hbdd (mem_range_self xStar)) ?_⟩
  exact le_csInf ⟨J xStar, mem_range_self xStar⟩ (by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y))

/-! ### Inexact gradient iteration -/

section Iteration

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Inexact gradient iteration `x_{i + 1} = x_i - κ • (g x_i + ξ i)` starting from `x₀`. -/
def inexactGradIter (g : X → X) (κ : ℝ) (ξ : ℕ → X) (x₀ : X) : ℕ → X :=
  Nat.rec x₀ fun i x ↦ x - κ • (g x + ξ i)

/-- Defining formula for `inexactGradIter`. -/
theorem inexactGradIter_def (g : X → X) (κ : ℝ) (ξ : ℕ → X) (x₀ : X) (i : ℕ) :
    inexactGradIter g κ ξ x₀ i = Nat.rec x₀ (fun j x ↦ x - κ • (g x + ξ j)) i := rfl

@[simp, grind =]
theorem inexactGradIter_zero (g : X → X) (κ : ℝ) (ξ : ℕ → X) (x₀ : X) :
    inexactGradIter g κ ξ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem inexactGradIter_succ (g : X → X) (κ : ℝ) (ξ : ℕ → X) (x₀ : X) (i : ℕ) :
    inexactGradIter g κ ξ x₀ (i + 1) =
      inexactGradIter g κ ξ x₀ i - κ • (g (inexactGradIter g κ ξ x₀ i) + ξ i) := rfl

end Iteration

/-! ### Canonical `TauCeti.IsPolyakLojasiewicz` bridges, `IsLDescent`, and `IsStronglyConvex` -/

section PolyakLojasiewiczBridges

/-- Equivalence between `TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g` and the paper's
`\label{PL}` inequality `J x - sInf (range J) ≤ (1 / (2 * μ)) * ‖g x‖ ^ 2` when bounded below. -/
theorem tauCeti_isPolyakLojasiewicz_sInf_iff {X : Type*} [NormedAddCommGroup X]
    {μ : ℝ} {J : X → ℝ} {g : X → X} (hbdd : BddBelow (range J)) :
    TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g ↔
      0 < μ ∧ ∀ x : X, J x - sInf (range J) ≤ (1 / (2 * μ)) * ‖g x‖ ^ 2 := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨fun ⟨hμ, hpl⟩ ↦ ⟨hμ, fun x ↦ ?_⟩, fun ⟨hμ, hpl⟩ ↦ ⟨hμ, fun x ↦ ?_⟩⟩
  · have h2μ : 0 < 2 * μ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hpl x).2 (one_div_nonneg.2 h2μ.le)
    rwa [← mul_assoc, one_div_mul_cancel h2μ.ne', one_mul] at hmul
  · refine ⟨csInf_le hbdd (mem_range_self x), ?_⟩
    have h2μ : 0 < 2 * μ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hpl x) h2μ.le
    rwa [← mul_assoc, mul_one_div_cancel h2μ.ne', one_mul] at hmul

/-- When `IsMinOn J univ xStar`, `TauCeti.IsPolyakLojasiewicz μ (J xStar) J g` agrees with
`TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g`. -/
theorem tauCeti_isPolyakLojasiewicz_of_isMinOn_iff {X : Type*} [NormedAddCommGroup X]
    {μ : ℝ} {J : X → ℝ} {g : X → X} {xStar : X} (hmin : IsMinOn J univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (J xStar) J g ↔
      TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g := by
  rw [(sInf_range_eq_of_isMinOn hmin).2]

end PolyakLojasiewiczBridges

section SmoothAndStrongDef

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The `L`-descent quadratic upper bound condition for `J` with gradient field `g`. -/
def IsLDescent (L : ℝ) (J : X → ℝ) (g : X → X) : Prop :=
  ∀ x y : X, J y ≤ J x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2

/-- Defining condition for `IsLDescent`. -/
theorem isLDescent_def (L : ℝ) (J : X → ℝ) (g : X → X) :
    IsLDescent L J g = ∀ x y : X, J y ≤ J x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := rfl

@[simp, grind =]
theorem isLDescent_iff {L : ℝ} {J : X → ℝ} {g : X → X} :
    IsLDescent L J g ↔ ∀ x y : X, J y ≤ J x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := Iff.rfl

/-- Coordinate-free `L`-smoothness `TauCeti.HasLipschitzGrad L J g` implies `IsLDescent L J g`. -/
theorem isLDescent_of_hasLipschitzGrad {L : ℝ} {J : X → ℝ} {g : X → X}
    (h : TauCeti.HasLipschitzGrad L J g) : IsLDescent L J g :=
  fun x y ↦ h.apply_le_add_inner_add_div_norm_sq x y

/-- First-order `μ`-strong convexity condition for `J` with gradient field `g`. -/
def IsStronglyConvex (μ : ℝ) (J : X → ℝ) (g : X → X) : Prop :=
  0 < μ ∧ ∀ x y : X, J x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ J y

/-- Defining condition for `IsStronglyConvex`. -/
theorem isStronglyConvex_def (μ : ℝ) (J : X → ℝ) (g : X → X) :
    IsStronglyConvex μ J g =
      (0 < μ ∧ ∀ x y : X, J x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ J y) := rfl

@[simp, grind =]
theorem isStronglyConvex_iff {μ : ℝ} {J : X → ℝ} {g : X → X} :
    IsStronglyConvex μ J g ↔
      0 < μ ∧ ∀ x y : X, J x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ J y := Iff.rfl

/-- One-step quadratic upper bound along an inexact gradient update under `IsLDescent`. -/
theorem isLDescent_inexact_step {L κ : ℝ} {J : X → ℝ} {g : X → X}
    (hκ0 : 0 ≤ κ) (hdesc : IsLDescent L J g) (x ξ : X) :
    J (x - κ • (g x + ξ)) ≤
      J x - (κ - L * κ ^ 2 / 2) * ‖g x‖ ^ 2 + (L * κ ^ 2 - κ) * ⟪g x, ξ⟫_ℝ +
        (L * κ ^ 2 / 2) * ‖ξ‖ ^ 2 := by
  have hd := hdesc x (x - κ • (g x + ξ))
  have hdiff : x - κ • (g x + ξ) - x = (-κ) • (g x + ξ) := by rw [neg_smul]; abel
  have hin : ⟪g x, x - κ • (g x + ξ) - x⟫_ℝ = -κ * ‖g x‖ ^ 2 - κ * ⟪g x, ξ⟫_ℝ := by
    rw [hdiff, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖x - κ • (g x + ξ) - x‖ ^ 2 =
      κ ^ 2 * (‖g x‖ ^ 2 + 2 * ⟪g x, ξ⟫_ℝ + ‖ξ‖ ^ 2) := by
    rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hκ0, mul_pow, norm_add_sq_real]
  rw [hin, hnorm] at hd; linarith

end SmoothAndStrongDef

/-- Counterexample showing the literal inequality with `J y` in place of `J x` fails at
`x = 0`, `y = 1` for `J x = x ^ 2` and every `μ > 0`, while `TauCeti.IsPolyakLojasiewicz 2 0 J g`
holds. -/
theorem counterexample_literal_PL_forces_const :
    let J : ℝ → ℝ := fun x ↦ x ^ 2
    let g : ℝ → ℝ := fun x ↦ 2 * x
    (∀ x : ℝ, HasGradientAt J (g x) x) ∧ TauCeti.IsPolyakLojasiewicz 2 (sInf (range J)) J g ∧
      ∀ μ : ℝ, 0 < μ → ¬ (J 1 - sInf (range J) ≤ (1 / (2 * μ)) * ‖g 0‖ ^ 2) ∧
        ¬ (∀ x y : ℝ, J y - sInf (range J) ≤ (1 / (2 * μ)) * ‖g x‖ ^ 2) := by
  intro J g
  have hmin : IsMinOn J univ (0 : ℝ) := fun x _ ↦ by simpa [J] using sq_nonneg x
  obtain ⟨hbdd, hinf⟩ := sInf_range_eq_of_isMinOn hmin
  have hinf0 : sInf (range J) = 0 := by simpa [J] using hinf
  refine ⟨fun x ↦ by simpa [J, g] using hasGradientAt_mul_sq_real 1 x,
    (tauCeti_isPolyakLojasiewicz_sInf_iff hbdd).2 ⟨by norm_num, fun x ↦ ?_⟩, fun μ hμ ↦ ?_⟩
  · rw [hinf0]; simp only [J, g, sub_zero, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg x]
  · have hbad : ¬ (J 1 - sInf (range J) ≤ (1 / (2 * μ)) * ‖g 0‖ ^ 2) := by
      rw [hinf0]; simp [J, g]
    exact ⟨hbad, fun hfor ↦ hbad (hfor 0 1)⟩

section EquivalenceAndConvexity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Equivalence between `IsStronglyConvex μ J g` and `0 < μ ∧ StrongConvexOn univ μ J` when
`g` is everywhere the gradient of `J`. -/
theorem isStronglyConvex_iff_strongConvexOn {μ : ℝ} {J : X → ℝ} {g : X → X}
    (hgrad : ∀ z : X, HasGradientAt J (g z) z) :
    IsStronglyConvex μ J g ↔ 0 < μ ∧ StrongConvexOn univ μ J := by
  constructor
  · rintro ⟨hμ, hsc⟩
    refine ⟨hμ, convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : X := a • x + b • y
    have hxz : x - z = b • (x - y) := by dsimp only [z]; rw [eq_sub_of_add_eq hab]; module
    have hyz : y - z = (-a) • (x - y) := by dsimp only [z]; rw [eq_sub_of_add_eq' hab]; module
    have hlin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
      rw [hxz, hyz, real_inner_smul_right, real_inner_smul_right]; ring
    have hsq : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
        Real.norm_of_nonneg ha, mul_pow, mul_pow]
      have hmid : a * (b ^ 2 * ‖x - y‖ ^ 2) + b * (a ^ 2 * ‖x - y‖ ^ 2) =
          a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
      rw [hmid, hab, mul_one]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hsc z x) ha)
      (mul_le_mul_of_nonneg_left (hsc z y) hb)
    have hJz : a * J z + b * J z = J z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]; nlinarith
  · rintro ⟨hμ, hsc⟩
    exact ⟨hμ, fun x y ↦ hsc.add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_innerSL_of_hasGradientAt (hgrad x)) y⟩

/-- First-order convexity inequality: a convex function differentiable with gradient `g x` at `x`
lies above its tangent hyperplane, `J x + ⟪g x, y - x⟫_ℝ ≤ J y`. -/
theorem convex_first_order_ge {J : X → ℝ} {g : X → X} {x : X}
    (hconv : ConvexOn ℝ univ J) (hgrad : HasGradientAt J (g x) x) (y : X) :
    J x + ⟪g x, y - x⟫_ℝ ≤ J y :=
  hconv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_of_hasGradientAt hgrad) y

end EquivalenceAndConvexity

/-- Counterexample showing the reversed convexity inequality `J y ≤ J x + ⟪g x, y - x⟫_ℝ`
fails for `J x = x ^ 2` on `ℝ` at `x = 0`, `y = 1`. -/
theorem counterexample_lemma_cov_reversed :
    let J : ℝ → ℝ := fun x ↦ x ^ 2
    let g : ℝ → ℝ := fun x ↦ 2 * x
    ConvexOn ℝ univ J ∧ (∀ x : ℝ, HasGradientAt J (g x) x) ∧
      ¬ (J 1 ≤ J 0 + ⟪g 0, (1 : ℝ) - 0⟫_ℝ) := by
  intro J g
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun x ↦ by simpa [J, g] using hasGradientAt_mul_sq_real 1 x, by simp [J, g]⟩
  simp only [J, smul_eq_mul]
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [eq_sub_of_add_eq hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-! ### Self-bounding gradient inequalities (`covv`) -/

section SelfBounding

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Gradient self-bounding inequality under `L`-descent and boundedness from below:
`(1 / (2 * L)) * ‖g x‖ ^ 2 ≤ J x - sInf (range J)`. -/
theorem sq_norm_grad_div_two_mul_le_sub_sInf {L : ℝ} {J : X → ℝ} {g : X → X}
    (hL : 0 < L) (hdesc : IsLDescent L J g) (hbdd : BddBelow (range J)) (x : X) :
    (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ J x - sInf (range J) := by
  set y : X := x - (1 / L) • g x
  have hd := hdesc x y
  have hyx : y - x = -((1 / L) • g x) := by dsimp only [y]; abel
  have hin : ⟪g x, y - x⟫_ℝ = -(1 / L) * ‖g x‖ ^ 2 := by
    rw [hyx, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖y - x‖ ^ 2 = (1 / L) ^ 2 * ‖g x‖ ^ 2 := by
    rw [hyx, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow]
  rw [hin, hnorm] at hd
  have hL0 : L ≠ 0 := hL.ne'
  have halg : -(1 / L) * ‖g x‖ ^ 2 + (L / 2) * ((1 / L) ^ 2 * ‖g x‖ ^ 2) =
      -((1 / (2 * L)) * ‖g x‖ ^ 2) := by field_simp; ring
  linarith [csInf_le hbdd (mem_range_self y)]

/-- Minimizer specialization of `sq_norm_grad_div_two_mul_le_sub_sInf`:
`sInf (range J) = J xStar` and `(1 / (2 * L)) * ‖g x‖ ^ 2 ≤ J x - J xStar`. -/
theorem sq_norm_grad_div_two_mul_le_sub_min {L : ℝ} {J : X → ℝ} {g : X → X} {xStar : X}
    (hL : 0 < L) (hdesc : IsLDescent L J g) (hmin : IsMinOn J univ xStar) (x : X) :
    sInf (range J) = J xStar ∧ (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ J x - J xStar := by
  obtain ⟨hbdd, hinf⟩ := sInf_range_eq_of_isMinOn hmin
  exact ⟨hinf, by simpa only [hinf] using sq_norm_grad_div_two_mul_le_sub_sInf hL hdesc hbdd x⟩

end SelfBounding

/-! ### Convex strict descent and sublinear convergence rate (`thm4`) -/

section ConvexConvergence

/-- Strict descent along one inexact gradient step when `0 < L`, `0 < κ < 1 / L`, `J` satisfies
`IsLDescent L J g`, and `‖ξ i‖ < (2 - κ * L) / (4 - κ * L) * ‖g (x i)‖`. -/
theorem inexactGrad_strict_descent {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {L κ : ℝ} {J : X → ℝ} {g : X → X} {ξ : ℕ → X} {x₀ : X} {i : ℕ}
    (hL : 0 < L) (hκ0 : 0 < κ) (hκL : κ < 1 / L) (hdesc : IsLDescent L J g)
    (herr : ‖ξ i‖ < (2 - κ * L) / (4 - κ * L) * ‖g (inexactGradIter g κ ξ x₀ i)‖) :
    J (inexactGradIter g κ ξ x₀ (i + 1)) < J (inexactGradIter g κ ξ x₀ i) := by
  set x := inexactGradIter g κ ξ x₀ i; set d := g x + ξ i
  have hκL1 : κ * L < 1 := (lt_div_iff₀ hL).1 hκL
  have h2pos : 0 < 2 - κ * L := by linarith
  have h4pos : 0 < 4 - κ * L := by linarith
  have hstep : inexactGradIter g κ ξ x₀ (i + 1) - x = -(κ • d) := by
    rw [inexactGradIter_succ]; dsimp only [x, d]; abel
  have hLstep := hdesc x (inexactGradIter g κ ξ x₀ (i + 1))
  have hin : ⟪g x, inexactGradIter g κ ξ x₀ (i + 1) - x⟫_ℝ = -κ * ‖d‖ ^ 2 + κ * ⟪ξ i, d⟫_ℝ := by
    rw [hstep, show g x = d - ξ i by dsimp only [d]; abel, inner_neg_right,
      real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖inexactGradIter g κ ξ x₀ (i + 1) - x‖ ^ 2 = κ ^ 2 * ‖d‖ ^ 2 := by
    rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg hκ0.le, mul_pow]
  have hquad : J (inexactGradIter g κ ξ x₀ (i + 1)) ≤
      J x - ((κ - κ ^ 2 * (L / 2)) * ‖d‖ ^ 2 - κ * ‖ξ i‖ * ‖d‖) := by
    rw [hin, hnorm] at hLstep
    linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm (ξ i) d) hκ0.le]
  have herr_mul : (4 - κ * L) * ‖ξ i‖ < (2 - κ * L) * ‖g x‖ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ h4pos] at herr; linarith
  have htri : ‖g x‖ - ‖ξ i‖ ≤ ‖d‖ := by
    have hle := norm_sub_le d (ξ i)
    rw [show d - ξ i = g x by dsimp only [d]; abel] at hle; linarith
  have hd_strict : 2 * ‖ξ i‖ < (2 - κ * L) * ‖d‖ := by
    linarith [mul_le_mul_of_nonneg_left htri h2pos.le]
  have hκ_strict : κ * ‖ξ i‖ < (κ - κ ^ 2 * (L / 2)) * ‖d‖ := by
    have hmul := mul_lt_mul_of_pos_left hd_strict (half_pos hκ0)
    linarith [show κ / 2 * (2 * ‖ξ i‖) = κ * ‖ξ i‖ by ring,
      show κ / 2 * ((2 - κ * L) * ‖d‖) = (κ - κ ^ 2 * (L / 2)) * ‖d‖ by ring]
  have hd_pos : 0 < ‖d‖ :=
    pos_of_mul_pos_right ((mul_nonneg hκ0.le (norm_nonneg (ξ i))).trans_lt hκ_strict)
      (by nlinarith : 0 ≤ κ - κ ^ 2 * (L / 2))
  have hgap : 0 < (κ - κ ^ 2 * (L / 2)) * ‖d‖ ^ 2 - κ * ‖ξ i‖ * ‖d‖ := by
    rw [show (κ - κ ^ 2 * (L / 2)) * ‖d‖ ^ 2 - κ * ‖ξ i‖ * ‖d‖ =
        ‖d‖ * ((κ - κ ^ 2 * (L / 2)) * ‖d‖ - κ * ‖ξ i‖) by ring]
    exact mul_pos hd_pos (sub_pos.2 hκ_strict)
  linarith

/-- Sublinear `O(1 / k)` convergence rate for the inexact gradient method on convex `L`-descent
objectives relative to any reference point `xStar` (in particular, any global minimizer) up to the
termination condition `J (x i) - J xStar < δ`. -/
theorem inexactGrad_convex_rate {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {k : ℕ} {L κ ε δ : ℝ} {J : X → ℝ} {g : X → X} {ξ : ℕ → X}
    {x₀ xStar : X} (hk : 0 < k) (hL : 0 < L) (hκ0 : 0 < κ) (hκL : κ < 1 / L)
    (hconv : ConvexOn ℝ univ J) (hgrad : ∀ z : X, HasGradientAt J (g z) z)
    (hdesc : IsLDescent L J g) (hε : 0 ≤ ε) (hξ_le : ∀ i < k, ‖ξ i‖ ≤ ε)
    (hξ_lt : ∀ i < k, ‖ξ i‖ < (2 - κ * L) / (4 - κ * L) * ‖g (inexactGradIter g κ ξ x₀ i)‖)
    (hδ : ‖x₀ - xStar‖ * ε + κ * ε ^ 2 / (2 * (1 - κ * L)) ≤ δ) :
    (∃ i ≤ k, J (inexactGradIter g κ ξ x₀ i) - J xStar < δ) ∨
      J (inexactGradIter g κ ξ x₀ k) - J xStar ≤
        ‖x₀ - xStar‖ ^ 2 / (2 * (k : ℝ) * κ) + ‖x₀ - xStar‖ * ε +
          κ * ε ^ 2 / (2 * (1 - κ * L)) := by
  rw [or_iff_not_imp_left]; intro hnot; push Not at hnot
  set x := inexactGradIter g κ ξ x₀; set η : ℝ := 1 - κ * L
  have hη : 0 < η := by have := (lt_div_iff₀ hL).1 hκL; dsimp only [η]; linarith
  have hone_step : ∀ i : ℕ, ‖x (i + 1) - xStar‖ ^ 2 - ‖x i - xStar‖ ^ 2 ≤
      2 * κ * ((J xStar - J (x (i + 1))) + ‖ξ i‖ * ‖x i - xStar‖ +
        κ * ‖ξ i‖ ^ 2 / (2 * η)) := fun i ↦ by
    set y := x (i + 1)
    have hdiff : y - x i = (-κ) • (g (x i) + ξ i) := by
      change inexactGradIter g κ ξ x₀ (i + 1) - x i = _
      rw [inexactGradIter_succ, neg_smul]; dsimp only [x]; abel
    have hsq : ‖x i - xStar‖ ^ 2 =
        ‖y - xStar‖ ^ 2 - 2 * ⟪y - xStar, y - x i⟫_ℝ + ‖y - x i‖ ^ 2 := by
      conv_lhs => rw [show x i - xStar = (y - xStar) - (y - x i) by abel]
      rw [norm_sub_sq_real]
    have hin_eq : ⟪y - xStar, y - x i⟫_ℝ =
        -κ * (⟪g (x i), y - x i⟫_ℝ - ⟪g (x i), xStar - x i⟫_ℝ +
          ⟪ξ i, y - x i⟫_ℝ + ⟪ξ i, x i - xStar⟫_ℝ) := by
      conv_lhs => rw [real_inner_comm, hdiff, real_inner_smul_left, inner_add_left]
      have ha : ⟪g (x i), y - xStar⟫_ℝ = ⟪g (x i), y - x i⟫_ℝ - ⟪g (x i), xStar - x i⟫_ℝ := by
        rw [show y - xStar = (y - x i) - (xStar - x i) by abel, inner_sub_right]
      have hb : ⟪ξ i, y - xStar⟫_ℝ = ⟪ξ i, y - x i⟫_ℝ + ⟪ξ i, x i - xStar⟫_ℝ := by
        rw [show y - xStar = (y - x i) + (x i - xStar) by abel, inner_add_right]
      rw [ha, hb]; ring
    have hL1 : -2 * κ * ⟪g (x i), y - x i⟫_ℝ ≤ 2 * κ * (J (x i) - J y) + κ * L * ‖y - x i‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (hdesc (x i) y) (mul_pos two_pos hκ0).le]
    have hC1 : 2 * κ * ⟪g (x i), xStar - x i⟫_ℝ ≤ 2 * κ * (J xStar - J (x i)) := by
      linarith [mul_le_mul_of_nonneg_left (convex_first_order_ge hconv (hgrad (x i)) xStar)
        (mul_pos two_pos hκ0).le]
    have hK13a : -2 * κ * ⟪ξ i, y - x i⟫_ℝ ≤ η * ‖y - x i‖ ^ 2 + κ ^ 2 * ‖ξ i‖ ^ 2 / η := by
      have hcs := real_inner_le_norm (-ξ i) (y - x i); rw [inner_neg_left, norm_neg] at hcs
      have hmul : 2 * κ * ‖ξ i‖ * ‖y - x i‖ * η ≤ η * (η * ‖y - x i‖ ^ 2) + κ ^ 2 * ‖ξ i‖ ^ 2 := by
        linarith [sq_nonneg (η * ‖y - x i‖ - κ * ‖ξ i‖)]
      have hdiv := (le_div_iff₀ hη).2 hmul; rw [add_div, mul_div_cancel_left₀ _ hη.ne'] at hdiv
      linarith [mul_le_mul_of_nonneg_left hcs (mul_pos two_pos hκ0).le]
    have hK13b : -2 * κ * ⟪ξ i, x i - xStar⟫_ℝ ≤ 2 * κ * ‖ξ i‖ * ‖x i - xStar‖ := by
      have hcs := real_inner_le_norm (-ξ i) (x i - xStar); rw [inner_neg_left, norm_neg] at hcs
      linarith [mul_le_mul_of_nonneg_left hcs (mul_pos two_pos hκ0).le]
    have hη_eq : η + κ * L = 1 := by dsimp only [η]; ring
    have hκ2_eq : 2 * κ * (κ * ‖ξ i‖ ^ 2 / (2 * η)) = κ ^ 2 * ‖ξ i‖ ^ 2 / η := by
      have hη0 : η ≠ 0 := hη.ne'; field_simp
    linarith
  have hnorm_le : ∀ i ≤ k, ‖x i - xStar‖ ≤ ‖x₀ - xStar‖ := by
    intro i hi; induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have hxi := ih (Nat.le_of_lt hi)
      have h1 : ‖ξ i‖ * ‖x i - xStar‖ ≤ ε * ‖x₀ - xStar‖ :=
        mul_le_mul (hξ_le i hi) hxi (norm_nonneg _) hε
      have h2 : κ * ‖ξ i‖ ^ 2 / (2 * η) ≤ κ * ε ^ 2 / (2 * η) := by have := hξ_le i hi; gcongr
      have hJ := hnot (i + 1) hi
      have hnonpos : (J xStar - J (x (i + 1))) + ‖ξ i‖ * ‖x i - xStar‖ +
          κ * ‖ξ i‖ ^ 2 / (2 * η) ≤ 0 := by dsimp only [η] at hδ; linarith
      have hstep_sq : ‖x (i + 1) - xStar‖ ^ 2 ≤ ‖x i - xStar‖ ^ 2 := by
        linarith [hone_step i, mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hκ0).le hnonpos]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hstep_sq).trans hxi
  let E : ℕ → ℝ := fun i ↦ (1 / (2 * κ)) * ‖x i - xStar‖ ^ 2 + (i : ℝ) * (J (x i) - J xStar)
  have hE_step : ∀ i < k, E (i + 1) - E i ≤ ‖x₀ - xStar‖ * ε + κ * ε ^ 2 / (2 * η) := by
    intro i hik
    have hmono := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg i)
      (sub_nonpos.2 (inexactGrad_strict_descent hL hκ0 hκL hdesc (hξ_lt i hik)).le)
    have hnorm_div : (1 / (2 * κ)) * (‖x (i + 1) - xStar‖ ^ 2 - ‖x i - xStar‖ ^ 2) ≤
        (J xStar - J (x (i + 1))) + ‖ξ i‖ * ‖x i - xStar‖ + κ * ‖ξ i‖ ^ 2 / (2 * η) := by
      have hmul := mul_le_mul_of_nonneg_left (hone_step i)
        (one_div_nonneg.2 (mul_pos two_pos hκ0).le)
      rwa [← mul_assoc, one_div_mul_cancel (mul_pos two_pos hκ0).ne', one_mul] at hmul
    have hE_eq : E (i + 1) - E i =
        (1 / (2 * κ)) * (‖x (i + 1) - xStar‖ ^ 2 - ‖x i - xStar‖ ^ 2) +
          (J (x (i + 1)) - J xStar) + (i : ℝ) * (J (x (i + 1)) - J (x i)) := by
      dsimp only [E]; push_cast; ring
    have h1 : ‖ξ i‖ * ‖x i - xStar‖ ≤ ‖x₀ - xStar‖ * ε :=
      (mul_le_mul (hξ_le i hik) (hnorm_le i (Nat.le_of_lt hik)) (norm_nonneg _) hε).trans_eq
        (mul_comm _ _)
    have h2 : κ * ‖ξ i‖ ^ 2 / (2 * η) ≤ κ * ε ^ 2 / (2 * η) := by have := hξ_le i hik; gcongr
    linarith
  have hE_tel : ∀ n ≤ k, E n - E 0 ≤ (n : ℝ) * (‖x₀ - xStar‖ * ε + κ * ε ^ 2 / (2 * η)) := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih => have h1 := hE_step n hn; have h2 := ih (Nat.le_of_lt hn); push_cast; linarith
  have hEk := hE_tel k le_rfl; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hdiv : J (x k) - J xStar ≤
      ((1 / (2 * κ)) * ‖x₀ - xStar‖ ^ 2 +
        (k : ℝ) * (‖x₀ - xStar‖ * ε + κ * ε ^ 2 / (2 * η))) / (k : ℝ) := by
    have hsq_nonneg : 0 ≤ (1 / (2 * κ)) * ‖x k - xStar‖ ^ 2 := by positivity
    dsimp only [E] at hEk
    simp only [x, inexactGradIter_zero, Nat.cast_zero, zero_mul, add_zero] at hEk
    exact (le_div_iff₀ hk_pos).2 (by linarith)
  refine hdiv.trans_eq ?_
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hκne : κ ≠ 0 := hκ0.ne'
  dsimp only [η]; field_simp; ring

end ConvexConvergence

end Papers.arxiv_2404_09323.InexactGradient

end
