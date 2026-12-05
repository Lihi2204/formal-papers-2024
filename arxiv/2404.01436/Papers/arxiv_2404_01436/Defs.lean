module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Yi Zhou, Shaofeng Zou,
"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance", arXiv:2404.01436 (v1), https://arxiv.org/abs/2404.01436v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_01436.MomentBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Problem Formulation, Coordinate-wise `(L₀, L₁)`-Smoothness, Algorithm 1, and Affine Noise Variance

This module formalizes Section 2 of Qi Zhang, Yi Zhou, and Shaofeng
Zou, *"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance"*, arXiv:2404.01436 (v1):

1. **Euclidean space and gradient API on `EuclideanSpace ℝ (Fin d)`**: coordinate inner product,
   squared Euclidean norm, coordinate-to-norm inequalities, and first-order `ε`-stationary points
   `‖∇ f(x)‖ ≤ ε`.
2. **Assumption 1**: lower-boundedness `IsBoundedBelow f` and global
   infimum `infVal f = inf_x f(x)`.
3. **Assumption 3**: coordinate-wise `(L₀, L₁)`-smoothness
   `IsCoordGeneralizedSmooth L₀ L₁ f` and the fundamental coordinate-wise `(L₀, L₁)`-smooth descent
   inequality `IsCoordGeneralizedSmooth.descent_le` (Equation (2),
   proved unconditionally via the Mean Value Theorem).
4. **Algorithm 1**: modified Adam and RMSProp trajectories
   (`adamFirstMoment`, `adamSecondMoment`, `adamIter`, `rmspropIter`) and the auxiliary potential
   sequence `adamAuxIter` (`u_t`), together with their connection to `IsMomentRecurrence`, uniform
   step-norm bounds, and the exact decomposition of `u_{t+1} - u_t` (Equation (31)).
5. **Assumption 2**: coordinate-wise affine noise variance on a filtered
   probability space `(Ω, μ, κ)` (`IsCoordAffineNoiseVariance`), together with Bochner integral
   Cauchy–Schwarz, square-root Jensen, conditional past-fixing (`ℱ_t`-measurability of `x_t`,
   `x_{t-1}`, `m_{t-1}`, `v_{t-1}`, `u_t`), and automatic `L¹`/`L²` integrability of trajectory
   functionals.

## Main declarations

* `Papers.arxiv_2404_01436.norm_sq_eq_sum_sq` and
  `Papers.arxiv_2404_01436.norm_eq_sqrt_sum_sq`: Euclidean squared norm and norm expansions in
  coordinates on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2404_01436.IsEpsStationaryPoint`: First-order `ε`-stationary point predicate
  `‖gradient f x‖ ≤ ε` (Section 2).
* `Papers.arxiv_2404_01436.IsBoundedBelow` and `Papers.arxiv_2404_01436.infVal`: Lower
  boundedness `inf_x f(x) > -∞` (Assumption 1).
* `Papers.arxiv_2404_01436.IsCoordGeneralizedSmooth`: Coordinate-wise `(L₀, L₁)`-smoothness
  `|∂_i f(x) - ∂_i f(y)| ≤ (L₀ / √d + L₁ |∂_i f(x)|) ‖x - y‖` (Assumption 3).
* `Papers.arxiv_2404_01436.IsCoordGeneralizedSmooth.descent_le`: Coordinate-wise `(L₀, L₁)`-smooth
  descent inequality (Equation (2)).
* `Papers.arxiv_2404_01436.adamFirstMoment`, `Papers.arxiv_2404_01436.adamSecondMoment`,
  `Papers.arxiv_2404_01436.adamIter`, `Papers.arxiv_2404_01436.rmspropIter`, and
  `Papers.arxiv_2404_01436.adamAuxIter`: First-order momentum `m_t`, second-order momentum `v_t`,
  parameter iterate `x_t`, RMSProp specialization (`β₁ = 0`), and auxiliary sequence `u_t`
  (Algorithm 1, and Appendix F).
* `Papers.arxiv_2404_01436.adamAuxIter_succ_sub_apply`: Exact coordinate decomposition of
  `u_{t+1} - u_t` (Equation (31)).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance`: Coordinate-wise affine noise variance on a
  filtered probability space (Assumption 2).
* `Papers.arxiv_2404_01436.integral_mul_sq_le_sq_mul_sq` and
  `Papers.arxiv_2404_01436.integral_sqrt_le_sqrt_integral`: Bochner-integral Cauchy–Schwarz and
  square-root Jensen inequalities.

## Source correspondence

* Assumption 1 ↔ `Papers.arxiv_2404_01436.IsBoundedBelow`,
  `Papers.arxiv_2404_01436.infVal`
* Assumption 2 ↔
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance`
* Assumption 3 ↔
  `Papers.arxiv_2404_01436.IsCoordGeneralizedSmooth`
* Algorithm 1 ↔ `Papers.arxiv_2404_01436.adamFirstMoment`,
  `Papers.arxiv_2404_01436.adamSecondMoment`, `Papers.arxiv_2404_01436.adamIter`,
  `Papers.arxiv_2404_01436.rmspropIter`
* Equation (2) ↔
  `Papers.arxiv_2404_01436.IsCoordGeneralizedSmooth.descent_le`
* Equation (31) ↔ `Papers.arxiv_2404_01436.adamAuxIter`,
  `Papers.arxiv_2404_01436.adamAuxIter_succ_sub_apply`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

/-! ### 1. Euclidean vector, norm, inner product, and stationary point API -/

/-- Constructor helper converting a coordinate function `Fin d → ℝ` into
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev toEuclid {d : ℕ} (v : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm v

@[simp, grind =]
theorem toEuclid_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : toEuclid v i = v i := rfl

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin d)` as the sum of squared coordinates. -/
theorem norm_sq_eq_sum_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

/-- Euclidean norm on `EuclideanSpace ℝ (Fin d)` as the square root of the sum of squared
coordinates. -/
theorem norm_eq_sqrt_sum_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ = Real.sqrt (∑ i : Fin d, (x i) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_sum_sq]

/-- Inner product on `EuclideanSpace ℝ (Fin d)` as the coordinate sum `∑ i, x i * y i`. -/
theorem inner_eq_sum_mul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- Each coordinate magnitude `|x i|` is bounded by the Euclidean norm `‖x‖`. -/
theorem abs_apply_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, norm_eq_sqrt_sum_sq]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

/-- Each coordinate `x i` is bounded by the Euclidean norm `‖x‖`. -/
theorem apply_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x i ≤ ‖x‖ :=
  le_trans (le_abs_self (x i)) (abs_apply_le_norm x i)

/-- The Euclidean norm `‖x‖` is bounded by the `ℓ¹` sum of coordinate magnitudes `∑ i, |x i|`. -/
theorem norm_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  rw [← Real.sqrt_sq hsum_nonneg, norm_eq_sqrt_sum_sq]
  apply Real.sqrt_le_sqrt
  have h1 : ∑ i : Fin d, (x i) ^ 2 = ∑ i : Fin d, |x i| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => (sq_abs (x i)).symm
  rw [h1]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (x i)

/-- Cauchy–Schwarz bound `∑ i, |x i| ≤ √d * ‖x‖` on `EuclideanSpace ℝ (Fin d)`. -/
theorem sum_abs_le_sqrt_d_mul_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |x i| ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  have hrhs_nonneg : 0 ≤ Real.sqrt (d : ℝ) * ‖x‖ := by positivity
  rw [← Real.sqrt_sq hsum_nonneg, ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), norm_sq_eq_sum_sq]
  exact hcs

/-- Coordinate-wise adaptive denominator lower bound:
`‖∇ f(x)‖² / √(β₂ ‖v‖ + ζ) ≤ ∑_{i=1}^d (∂_i f(x))² / √(β₂ v_i + ζ)` for `v_i ≥ 0`, `β₂ ≥ 0`,
and `ζ > 0`. -/
theorem norm_gradient_sq_div_sqrt_norm_le_sum {d : ℕ} {β₂ ζ : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (hv : ∀ i, 0 ≤ v i) (hβ₂ : 0 ≤ β₂) (hζ : 0 < ζ) :
    ‖gradient f x‖ ^ 2 / Real.sqrt (β₂ * ‖v‖ + ζ) ≤
      ∑ i : Fin d, (gradient f x i) ^ 2 / Real.sqrt (β₂ * v i + ζ) := by
  rw [norm_sq_eq_sum_sq, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpos_i : 0 < β₂ * v i + ζ := by
    have := mul_nonneg hβ₂ (hv i)
    linarith
  have hvi_le : v i ≤ ‖v‖ := apply_le_norm v i
  refine div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hpos_i) ?_
  apply Real.sqrt_le_sqrt
  nlinarith

/-- A point `x ∈ ℝ^d` is a first-order `ε`-stationary point of `f` if `‖∇ f(x)‖ ≤ ε`. -/
def IsEpsStationaryPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖gradient f x‖ ≤ ε

theorem IsEpsStationaryPoint_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsEpsStationaryPoint f ε x = (‖gradient f x‖ ≤ ε) := rfl

@[simp, grind =]
theorem IsEpsStationaryPoint_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsEpsStationaryPoint f ε x ↔ ‖gradient f x‖ ≤ ε := Iff.rfl

/-! ### 2. Assumption 1: Lower-bounded objective -/

/-- Lower-boundedness of an objective `f : ℝ^d → ℝ`, i.e., `inf_x f(x) > -∞`. -/
def IsBoundedBelow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  BddBelow (Set.range f)

theorem IsBoundedBelow_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoundedBelow f = BddBelow (Set.range f) := rfl

@[simp, grind =]
theorem IsBoundedBelow_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBoundedBelow f ↔ BddBelow (Set.range f) := Iff.rfl

/-- The global infimum `f(x^*) = inf_x f(x)` of `f : ℝ^d → ℝ`. -/
noncomputable def infVal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (Set.range f)

theorem infVal_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    infVal f = sInf (Set.range f) := rfl

/-- Under `IsBoundedBelow f`, `infVal f ≤ f x` for every `x ∈ ℝ^d`. -/
theorem IsBoundedBelow.infVal_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedBelow f) (x : EuclideanSpace ℝ (Fin d)) :
    infVal f ≤ f x :=
  csInf_le hf ⟨x, rfl⟩

/-- Under `IsBoundedBelow f`, `f x - f y ≤ f x - infVal f` for all `x, y ∈ ℝ^d`. -/
theorem IsBoundedBelow.sub_le_sub_infVal {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedBelow f) (x y : EuclideanSpace ℝ (Fin d)) :
    f x - f y ≤ f x - infVal f :=
  sub_le_sub_left (hf.infVal_le y) (f x)

/-! ### 3. Assumption 3: Coordinate-wise `(L₀, L₁)`-smoothness -/

/-- A differentiable function `f : ℝ^d → ℝ` is coordinate-wise `(L₀, L₁)`-smooth if for all
`x, y ∈ ℝ^d` and `i ∈ [d]`, `|∂_i f(x) - ∂_i f(y)| ≤ (L₀ / √d + L₁ |∂_i f(x)|) ‖x - y‖`. -/
def IsCoordGeneralizedSmooth {d : ℕ} (L₀ L₁ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∀ (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      |gradient f x i - gradient f y i| ≤
        (L₀ / Real.sqrt (d : ℝ) + L₁ * |gradient f x i|) * ‖x - y‖

theorem IsCoordGeneralizedSmooth_def {d : ℕ} (L₀ L₁ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCoordGeneralizedSmooth L₀ L₁ f =
      (Differentiable ℝ f ∧
        ∀ (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
          |gradient f x i - gradient f y i| ≤
            (L₀ / Real.sqrt (d : ℝ) + L₁ * |gradient f x i|) * ‖x - y‖) := rfl

@[simp, grind =]
theorem IsCoordGeneralizedSmooth_iff {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCoordGeneralizedSmooth L₀ L₁ f ↔
      Differentiable ℝ f ∧
        ∀ (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
          |gradient f x i - gradient f y i| ≤
            (L₀ / Real.sqrt (d : ℝ) + L₁ * |gradient f x i|) * ‖x - y‖ := Iff.rfl

/-- A coordinate-wise `(L₀, L₁)`-smooth function is differentiable on `ℝ^d`. -/
theorem IsCoordGeneralizedSmooth.differentiable {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f) :
    Differentiable ℝ f := hf.1

/-- A coordinate-wise `(L₀, L₁)`-smooth function is continuous on `ℝ^d`. -/
theorem IsCoordGeneralizedSmooth.continuous {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f) :
    Continuous f := hf.1.continuous

/-- Coordinate gradient difference bound for coordinate-wise `(L₀, L₁)`-smooth functions. -/
theorem IsCoordGeneralizedSmooth.abs_gradient_sub_le {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |gradient f x i - gradient f y i| ≤
      (L₀ / Real.sqrt (d : ℝ) + L₁ * |gradient f x i|) * ‖x - y‖ :=
  hf.2 x y i

/-- Unscaled coordinate gradient difference bound
`|∂_i f(x) - ∂_i f(y)| ≤ (L₀ + L₁ |∂_i f(x)|) ‖x - y‖` for `0 ≤ L₀` (since `i : Fin d` implies
`1 ≤ d` and hence `L₀ / √d ≤ L₀`). -/
theorem IsCoordGeneralizedSmooth.abs_gradient_sub_le_unscaled {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |gradient f x i - gradient f y i| ≤
      (L₀ + L₁ * |gradient f x i|) * ‖x - y‖ := by
  have hd : 1 ≤ d := Fin.pos i
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hd_real
  have hdiv_le : L₀ / Real.sqrt (d : ℝ) ≤ L₀ :=
    div_le_self hL₀ hsqrt_ge
  refine le_trans (hf.2 x y i) ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (x - y))

/-- Coordinate gradient growth bound `|∂_i f(y)| ≤ |∂_i f(x)| + (L₀ + L₁ |∂_i f(x)|) ‖y - x‖`
for `0 ≤ L₀`. -/
theorem IsCoordGeneralizedSmooth.abs_gradient_le_add {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |gradient f y i| ≤
      |gradient f x i| + (L₀ + L₁ * |gradient f x i|) * ‖y - x‖ := by
  have hsub := hf.abs_gradient_sub_le_unscaled hL₀ x y i
  have htri : |gradient f y i| - |gradient f x i| ≤ |gradient f x i - gradient f y i| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub (gradient f y i) (gradient f x i)
  rw [norm_sub_rev x y] at hsub
  linarith

/-- Continuity of each partial derivative `x ↦ ∂_i f(x)` under `IsCoordGeneralizedSmooth`. -/
theorem IsCoordGeneralizedSmooth.continuous_gradient_apply {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (i : Fin d) :
    Continuous (fun x => gradient f x i) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  set K := L₀ + L₁ * |gradient f x i| + 1
  have hK : 0 < K := by
    have : 0 ≤ L₀ + L₁ * |gradient f x i| := by positivity
    linarith
  refine ⟨ε / K, div_pos hε hK, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  rw [dist_eq_norm, norm_sub_rev] at hy
  have h1 := hf.abs_gradient_sub_le_unscaled hL₀ x y i
  have h2 : (L₀ + L₁ * |gradient f x i|) * ‖x - y‖ ≤ K * ‖x - y‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp [K]
    linarith
  have h3 : K * ‖x - y‖ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK
  rw [mul_div_cancel₀ ε hK.ne'] at h3
  linarith

/-- Continuity of the gradient map `x ↦ gradient f x` under `IsCoordGeneralizedSmooth`. -/
theorem IsCoordGeneralizedSmooth.continuous_gradient {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    Continuous (gradient f) := by
  have hcomp : Continuous (fun x => (EuclideanSpace.equiv (Fin d) ℝ) (gradient f x)) :=
    continuous_pi fun i => hf.continuous_gradient_apply hL₀ hL₁ i
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hcomp

/-- Coordinate-wise `(L₀, L₁)`-smooth descent inequality: for any `x, y ∈ ℝ^d`,
`⟪∇ f(x), x - y⟫ ≤ f(x) - f(y) + ∑_{i=1}^d (L₀ / (2 √d)) ‖y - x‖ |y_i - x_i| +`
`∑_{i=1}^d (L₁ |∂_i f(x)| / 2) ‖y - x‖ |y_i - x_i|`. -/
theorem IsCoordGeneralizedSmooth.descent_le {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient f x, x - y⟫_ℝ ≤
      f x - f y +
        (∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) * ‖y - x‖ * |y i - x i|) +
        (∑ i : Fin d, (L₁ * |gradient f x i| / 2) * ‖y - x‖ * |y i - x i|) := by
  set v := y - x
  set M := ∑ i : Fin d, (L₀ / Real.sqrt (d : ℝ) + L₁ * |gradient f x i|) * ‖v‖ * |v i|
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => x + t • v
  let H : ℝ → ℝ := fun t =>
    f x - f (γ t) - t * ⟪gradient f x, x - y⟫_ℝ + (M / 2) * t ^ 2
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hH_deriv : ∀ t : ℝ,
      HasDerivAt H (-⟪gradient f (γ t), v⟫_ℝ - ⟪gradient f x, x - y⟫_ℝ + M * t) t := by
    intro t
    have hfγ : HasDerivAt (fun s => f (γ s)) ⟪gradient f (γ t), v⟫_ℝ t :=
      (hf.differentiable (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h1 : HasDerivAt (fun s => f x - f (γ s)) (-⟪gradient f (γ t), v⟫_ℝ) t := by
      simpa using hfγ.const_sub (f x)
    have h2 : HasDerivAt (fun s => s * ⟪gradient f x, x - y⟫_ℝ) ⟪gradient f x, x - y⟫_ℝ t := by
      simpa using (hasDerivAt_id' t).mul_const ⟪gradient f x, x - y⟫_ℝ
    have h3 : HasDerivAt (fun s => (M / 2) * s ^ 2) (M * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (M / 2) using 1
      push_cast
      ring
    exact (h1.sub h2).add h3
  have hH_mono : MonotoneOn H (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hH_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hH_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hH_deriv t).deriv]
    have ht0 : 0 ≤ t := ht.1.le
    have hinner_diff : -⟪gradient f (γ t), v⟫_ℝ - ⟪gradient f x, x - y⟫_ℝ =
        ⟪gradient f x - gradient f (γ t), v⟫_ℝ := by
      have hxy : x - y = -v := by simp [v]
      rw [hxy, inner_neg_right, inner_sub_left]
      ring
    rw [hinner_diff, inner_eq_sum_mul]
    have hMt : M * t =
        ∑ i : Fin d, (L₀ / Real.sqrt (d : ℝ) + L₁ * |gradient f x i|) * (t * ‖v‖) * |v i| := by
      dsimp [M]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hMt, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have hnorm_γ : ‖x - γ t‖ = t * ‖v‖ := by
      have hsub : x - γ t = (-t) • v := by
        simp only [γ, sub_add_cancel_left, neg_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
    have hlip := hf.2 x (γ t) i
    rw [hnorm_γ] at hlip
    have hprod : |(gradient f x - gradient f (γ t)) i * v i| ≤
        ((L₀ / Real.sqrt (d : ℝ) + L₁ * |gradient f x i|) * (t * ‖v‖)) * |v i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hlip (abs_nonneg (v i))
    have hneg_le := neg_abs_le ((gradient f x - gradient f (γ t)) i * v i)
    linarith
  have h01 : H 0 ≤ H 1 := hH_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hH0 : H 0 = 0 := by simp [H, γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  have hH1 : H 1 = f x - f y - ⟪gradient f x, x - y⟫_ℝ + M / 2 := by
    simp [H, hγ1]
  have hM_half : M / 2 =
      (∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) * ‖y - x‖ * |y i - x i|) +
        (∑ i : Fin d, (L₁ * |gradient f x i| / 2) * ‖y - x‖ * |y i - x i|) := by
    dsimp [M, v]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-! ### 4. Algorithm 1: Modified Adam, RMSProp, and Auxiliary Potential `u_t` -/

/-- First-order exponential moving average momentum sequence `m_t`, initialized at `m_0 = 0`
and updated via `m_t = β₁ m_{t-1} + (1 - β₁) g_t` for `t ≥ 1`. -/
noncomputable def adamFirstMoment {d : ℕ} (β₁ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => toEuclid fun i => β₁ * adamFirstMoment β₁ g t i + (1 - β₁) * g (t + 1) i

@[simp, grind =]
theorem adamFirstMoment_zero {d : ℕ} (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    adamFirstMoment β₁ g 0 = 0 := rfl

@[simp, grind =]
theorem adamFirstMoment_succ_apply {d : ℕ} (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin d) :
    adamFirstMoment β₁ g (t + 1) i =
      β₁ * adamFirstMoment β₁ g t i + (1 - β₁) * g (t + 1) i := rfl

/-- When `β₁ = 0` (RMSProp), `m_t = g_t` for all `t ≥ 1`. -/
@[simp, grind =]
theorem adamFirstMoment_zero_beta1 {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    adamFirstMoment 0 g t i = g t i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp

/-- Second-order exponential moving average sequence `v_t`, initialized at `v_0`
and updated via `v_t = β₂ v_{t-1} + (1 - β₂) g_t ⊙ g_t` for `t ≥ 1`. -/
noncomputable def adamSecondMoment {d : ℕ} (β₂ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v₀
  | t + 1 => toEuclid fun i => β₂ * adamSecondMoment β₂ v₀ g t i + (1 - β₂) * (g (t + 1) i) ^ 2

@[simp, grind =]
theorem adamSecondMoment_zero {d : ℕ} (β₂ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    adamSecondMoment β₂ v₀ g 0 = v₀ := rfl

@[simp, grind =]
theorem adamSecondMoment_succ_apply {d : ℕ} (β₂ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamSecondMoment β₂ v₀ g (t + 1) i =
      β₂ * adamSecondMoment β₂ v₀ g t i + (1 - β₂) * (g (t + 1) i) ^ 2 := rfl

/-- For every coordinate `i : Fin d`, `a_t = v_{t,i}`, `b_t = m_{t,i}`, and `c_t = g_{t,i}` satisfy
`IsMomentRecurrence β₁ β₂`. -/
theorem isMomentRecurrence_adam {d : ℕ} (β₁ β₂ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    IsMomentRecurrence β₁ β₂
      (fun t => adamSecondMoment β₂ v₀ g t i)
      (fun t => adamFirstMoment β₁ g t i)
      (fun t => g t i) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp

/-- Nonnegativity of `v_{t,i}` when `v_{0,i} ≥ 0` and `0 ≤ β₂ ≤ 1`. -/
theorem adamSecondMoment_nonneg {d : ℕ} {β₂ : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ) (i : Fin d) :
    0 ≤ adamSecondMoment β₂ v₀ g t i :=
  (isMomentRecurrence_adam 0 β₂ v₀ g i).nonneg_a (hv₀ i) hβ₂0 hβ₂1 t

/-- Strict positivity of `v_{t,i}` when `v_{0,i} > 0` and `0 < β₂ ≤ 1`. -/
theorem adamSecondMoment_pos {d : ℕ} {β₂ : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hv₀ : ∀ i, 0 < v₀ i)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ) (i : Fin d) :
    0 < adamSecondMoment β₂ v₀ g t i :=
  (isMomentRecurrence_adam 0 β₂ v₀ g i).pos_a (hv₀ i) hβ₂0 hβ₂1 t

/-- Upper bound `v_{t,i} ≤ v_{0,i} + ∑_{s=1}^t g_{s,i}²` when `v_{0,i} ≥ 0` and `0 ≤ β₂ ≤ 1`. -/
theorem adamSecondMoment_le_add_sum_sq {d : ℕ} {β₂ : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ) (i : Fin d) :
    adamSecondMoment β₂ v₀ g t i ≤ v₀ i + ∑ s ∈ Finset.Icc 1 t, (g s i) ^ 2 := by
  induction t with
  | zero =>
    simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, adamSecondMoment_succ_apply]
    have hvn : 0 ≤ adamSecondMoment β₂ v₀ g n i :=
      adamSecondMoment_nonneg g hv₀ hβ₂0 hβ₂1 n i
    have h1 : β₂ * adamSecondMoment β₂ v₀ g n i ≤ adamSecondMoment β₂ v₀ g n i :=
      mul_le_of_le_one_left hvn hβ₂1
    have h2 : (1 - β₂) * (g (n + 1) i) ^ 2 ≤ (g (n + 1) i) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    linarith

/-- Lower bound `β₂^t v_{0,i} ≤ v_{t,i}` when `0 ≤ β₂ ≤ 1`. -/
theorem pow_mul_le_adamSecondMoment {d : ℕ} {β₂ : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ) (i : Fin d) :
    β₂ ^ t * v₀ i ≤ adamSecondMoment β₂ v₀ g t i := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [adamSecondMoment_succ_apply, pow_succ', mul_assoc]
    have h1 : β₂ * (β₂ ^ n * v₀ i) ≤ β₂ * adamSecondMoment β₂ v₀ g n i :=
      mul_le_mul_of_nonneg_left ih hβ₂0
    have h2 : 0 ≤ (1 - β₂) * (g (n + 1) i) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hβ₂1) (sq_nonneg _)
    linarith

/-- Modified Adam parameter iterate sequence `x_t`, initialized with `x_0 = x_1` and updated
for `t ≥ 1` via `x_{t+1,i} = x_{t,i} - η m_{t,i} / √(v_{t,i} + ζ)`. -/
noncomputable def adamIter {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₁
  | 1 => x₁
  | t + 2 =>
    toEuclid fun i =>
      adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i -
        η * (adamFirstMoment β₁ g (t + 1) i /
          Real.sqrt (adamSecondMoment β₂ v₀ g (t + 1) i + ζ))

@[simp, grind =]
theorem adamIter_zero {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    adamIter η β₁ β₂ ζ x₁ v₀ g 0 = x₁ := rfl

@[simp, grind =]
theorem adamIter_one {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    adamIter η β₁ β₂ ζ x₁ v₀ g 1 = x₁ := rfl

/-- Coordinate update rule of modified Adam for `t ≥ 1`:
`x_{t+1,i} = x_{t,i} - η m_{t,i} / √(v_{t,i} + ζ)`. -/
theorem adamIter_succ_apply {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i =
      adamIter η β₁ β₂ ζ x₁ v₀ g t i -
        η * (adamFirstMoment β₁ g t i / Real.sqrt (adamSecondMoment β₂ v₀ g t i + ζ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Coordinate displacement `x_{t+1,i} - x_{t,i} = -η m_{t,i} / √(v_{t,i} + ζ)` for `t ≥ 1`
and `x_{1,i} - x_{0,i} = 0` at `t = 0`. -/
theorem adamIter_sub_apply {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i - adamIter η β₁ β₂ ζ x₁ v₀ g t i =
      -(η * (adamFirstMoment β₁ g t i / Real.sqrt (adamSecondMoment β₂ v₀ g t i + ζ))) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [adamIter_succ_apply η β₁ β₂ ζ x₁ v₀ g ht i]
    ring

/-- RMSProp iterate sequence obtained by specializing modified Adam to `β₁ = 0`. -/
noncomputable abbrev rmspropIter {d : ℕ} (η β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) :=
  adamIter η 0 β₂ ζ x₁ v₀ g

/-- Coordinate update rule of RMSProp for `t ≥ 1`:
`x_{t+1,i} = x_{t,i} - η g_{t,i} / √(v_{t,i} + ζ)`. -/
theorem rmspropIter_succ_apply {d : ℕ} (η β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    rmspropIter η β₂ ζ x₁ v₀ g (t + 1) i =
      rmspropIter η β₂ ζ x₁ v₀ g t i -
        η * (g t i / Real.sqrt (adamSecondMoment β₂ v₀ g t i + ζ)) := by
  rw [rmspropIter, adamIter_succ_apply η 0 β₂ ζ x₁ v₀ g ht i, adamFirstMoment_zero_beta1 g ht i]

/-- Pointwise coordinate step magnitude bound for Adam:
`|x_{t+1,i} - x_{t,i}| ≤ |η| (1 - β₁) / (√(1 - β₂) √(1 - β₁² / β₂))`. -/
theorem abs_adamIter_sub_apply_le {d : ℕ} {η β₁ β₂ ζ : ℝ} (x₁ : EuclideanSpace ℝ (Fin d))
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) (i : Fin d) :
    |adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i - adamIter η β₁ β₂ ζ x₁ v₀ g t i| ≤
      |η| * ((1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂))) := by
  rw [adamIter_sub_apply, abs_neg, abs_mul, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (moment_ratio_abs_le (isMomentRecurrence_adam β₁ β₂ v₀ g i) (hv₀ i) hζ hβ₁ hβ₂ hβ hβ₂1 t)
    (abs_nonneg η)

/-- Squared Euclidean step-norm bound for Adam:
`‖x_{t+1} - x_t‖² ≤ d * η² * (1 - β₁)² / ((1 - β₂) (1 - β₁² / β₂))`. -/
theorem norm_adamIter_sub_sq_le {d : ℕ} {η β₁ β₂ ζ : ℝ} (x₁ : EuclideanSpace ℝ (Fin d))
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    ‖adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) - adamIter η β₁ β₂ ζ x₁ v₀ g t‖ ^ 2 ≤
      (d : ℝ) * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) := by
  rw [norm_sq_eq_sum_sq]
  have hterm : ∀ i : Fin d,
      ((adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) - adamIter η β₁ β₂ ζ x₁ v₀ g t) i) ^ 2 ≤
        η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) := by
    intro i
    change (adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i - adamIter η β₁ β₂ ζ x₁ v₀ g t i) ^ 2 ≤ _
    rw [adamIter_sub_apply, neg_sq, mul_pow, div_pow,
      Real.sq_sqrt (add_nonneg (adamSecondMoment_nonneg g hv₀ hβ₂.le hβ₂1.le t i) hζ)]
    exact mul_le_mul_of_nonneg_left
      (moment_sq_div_le (isMomentRecurrence_adam β₁ β₂ v₀ g i) (hv₀ i) hζ hβ₁ hβ₂ hβ hβ₂1 t)
      (sq_nonneg η)
  calc ∑ i : Fin d, ((adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) - adamIter η β₁ β₂ ζ x₁ v₀ g t) i) ^ 2
      ≤ ∑ _i : Fin d, η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (d : ℝ) * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) := by
        simp [mul_assoc]

/-- Euclidean step-norm bound for Adam:
`‖x_{t+1} - x_t‖ ≤ √d * η * (1 - β₁) / (√(1 - β₂) √(1 - β₁² / β₂))` for `0 ≤ η`. -/
theorem norm_adamIter_sub_le {d : ℕ} {η β₁ β₂ ζ : ℝ} (x₁ : EuclideanSpace ℝ (Fin d))
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    ‖adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) - adamIter η β₁ β₂ ζ x₁ v₀ g t‖ ≤
      Real.sqrt (d : ℝ) * η * ((1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂))) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hratio : 0 < 1 - β₁ ^ 2 / β₂ := by rw [sub_pos, div_lt_one hβ₂]; exact hβ
  have hβ₁1 : β₁ < 1 := by nlinarith [hβ₁, hβ, hβ₂1]
  have h1β₁ : 0 ≤ 1 - β₁ := (sub_pos.mpr hβ₁1).le
  have hrhs_nonneg : 0 ≤ Real.sqrt (d : ℝ) * η *
      ((1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂))) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt
  refine le_trans (norm_adamIter_sub_sq_le x₁ g hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 t) ?_
  rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    Real.sq_sqrt h1β₂.le, Real.sq_sqrt hratio.le]

/-- Euclidean step-norm bound for RMSProp (`β₁ = 0`):
`‖x_{t+1} - x_t‖ ≤ √d * η / √(1 - β₂)` for `0 ≤ η`. -/
theorem norm_rmspropIter_sub_le {d : ℕ} {η β₂ ζ : ℝ} (x₁ : EuclideanSpace ℝ (Fin d))
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 < ζ)
    (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    ‖rmspropIter η β₂ ζ x₁ v₀ g (t + 1) - rmspropIter η β₂ ζ x₁ v₀ g t‖ ≤
      Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hrhs_nonneg : 0 ≤ Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_eq_sum_sq]
  have hterm : ∀ i : Fin d,
      ((rmspropIter η β₂ ζ x₁ v₀ g (t + 1) - rmspropIter η β₂ ζ x₁ v₀ g t) i) ^ 2 ≤
        η ^ 2 / (1 - β₂) := by
    intro i
    change (rmspropIter η β₂ ζ x₁ v₀ g (t + 1) i - rmspropIter η β₂ ζ x₁ v₀ g t i) ^ 2 ≤ _
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h0 : rmspropIter η β₂ ζ x₁ v₀ g 1 i - rmspropIter η β₂ ζ x₁ v₀ g 0 i = 0 := sub_self _
      rw [h0, sq, zero_mul]
      positivity
    · rw [rmspropIter_succ_apply η β₂ ζ x₁ v₀ g ht i, sub_sub_cancel_left, neg_sq,
        mul_pow, div_pow,
        Real.sq_sqrt
          (add_pos_of_nonneg_of_pos (adamSecondMoment_nonneg g hv₀ hβ₂ hβ₂1.le t i) hζ).le]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have hsq := sq_div_secondMoment_le (adamSecondMoment_succ_apply β₂ v₀ g k i)
        hβ₂ hβ₂1 (adamSecondMoment_nonneg g hv₀ hβ₂ hβ₂1.le k i) hζ
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
      rwa [mul_one_div] at hmul
  calc ∑ i : Fin d, ((rmspropIter η β₂ ζ x₁ v₀ g (t + 1) - rmspropIter η β₂ ζ x₁ v₀ g t) i) ^ 2
      ≤ ∑ _i : Fin d, η ^ 2 / (1 - β₂) := Finset.sum_le_sum fun i _ => hterm i
    _ = (Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt h1β₂.le,
          mul_div_assoc]

/-- Cumulative displacement bound
`‖x_t - x₁‖ ≤ t * (√d * η * (1 - β₁) / (√(1 - β₂) √(1 - β₁² / β₂)))`
for every modified Adam iterate `x_t`. -/
theorem norm_adamIter_sub_init_le {d : ℕ} {η β₁ β₂ ζ : ℝ} (x₁ : EuclideanSpace ℝ (Fin d))
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    ‖adamIter η β₁ β₂ ζ x₁ v₀ g t - x₁‖ ≤
      (t : ℝ) * (Real.sqrt (d : ℝ) * η *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)))) := by
  set R := Real.sqrt (d : ℝ) * η *
    ((1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)))
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hratio : 0 < 1 - β₁ ^ 2 / β₂ := by rw [sub_pos, div_lt_one hβ₂]; exact hβ
  have hβ₁1 : β₁ < 1 := by nlinarith [hβ₁, hβ, hβ₂1]
  have h1β₁ : 0 ≤ 1 - β₁ := (sub_pos.mpr hβ₁1).le
  have hR : 0 ≤ R := by positivity
  induction t with
  | zero =>
    simp
  | succ n ih =>
    have hstep := norm_adamIter_sub_le x₁ g hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 n
    have htri : ‖adamIter η β₁ β₂ ζ x₁ v₀ g (n + 1) - x₁‖ ≤
        ‖adamIter η β₁ β₂ ζ x₁ v₀ g (n + 1) - adamIter η β₁ β₂ ζ x₁ v₀ g n‖ +
          ‖adamIter η β₁ β₂ ζ x₁ v₀ g n - x₁‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub
        (adamIter η β₁ β₂ ζ x₁ v₀ g (n + 1)) (adamIter η β₁ β₂ ζ x₁ v₀ g n) x₁
    push_cast
    linarith

/-- Auxiliary potential sequence `u_t = (x_t - (β₁ / √β₂) x_{t-1}) / (1 - β₁ / √β₂)` used in the
Adam convergence analysis. -/
noncomputable def adamAuxIter {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  toEuclid fun i =>
    (adamIter η β₁ β₂ ζ x₁ v₀ g t i -
      (β₁ / Real.sqrt β₂) * adamIter η β₁ β₂ ζ x₁ v₀ g (t - 1) i) /
      (1 - β₁ / Real.sqrt β₂)

@[simp, grind =]
theorem adamAuxIter_apply {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamAuxIter η β₁ β₂ ζ x₁ v₀ g t i =
      (adamIter η β₁ β₂ ζ x₁ v₀ g t i -
        (β₁ / Real.sqrt β₂) * adamIter η β₁ β₂ ζ x₁ v₀ g (t - 1) i) /
        (1 - β₁ / Real.sqrt β₂) := rfl

/-- At `t = 1`, `u_1 = x_1` whenever `1 - β₁ / √β₂ ≠ 0`. -/
theorem adamAuxIter_one {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hC₁ : 1 - β₁ / Real.sqrt β₂ ≠ 0) :
    adamAuxIter η β₁ β₂ ζ x₁ v₀ g 1 = x₁ := by
  ext i
  simp only [adamAuxIter_apply, Nat.sub_self, adamIter_one, adamIter_zero]
  have h1 : x₁ i - β₁ / Real.sqrt β₂ * x₁ i = (1 - β₁ / Real.sqrt β₂) * x₁ i := by ring
  rw [h1, mul_div_cancel_left₀ (x₁ i) hC₁]

/-- Coordinate difference
`u_{t,i} - x_{t,i} = ((β₁ / √β₂) / (1 - β₁ / √β₂)) (x_{t,i} - x_{t-1,i})`. -/
theorem adamAuxIter_sub_adamIter_apply {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hC₁ : 1 - β₁ / Real.sqrt β₂ ≠ 0) (t : ℕ) (i : Fin d) :
    adamAuxIter η β₁ β₂ ζ x₁ v₀ g t i - adamIter η β₁ β₂ ζ x₁ v₀ g t i =
      ((β₁ / Real.sqrt β₂) / (1 - β₁ / Real.sqrt β₂)) *
        (adamIter η β₁ β₂ ζ x₁ v₀ g t i - adamIter η β₁ β₂ ζ x₁ v₀ g (t - 1) i) := by
  rw [adamAuxIter_apply]
  field_simp [hC₁]
  ring

/-- Euclidean norm of `u_t - x_t`:
`‖u_t - x_t‖ = ((β₁ / √β₂) / (1 - β₁ / √β₂)) ‖x_t - x_{t-1}‖` for `0 ≤ β₁ < √β₂`. -/
theorem norm_adamAuxIter_sub_adamIter {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hβ₁ : 0 ≤ β₁)
    (hC₁ : 0 < 1 - β₁ / Real.sqrt β₂) (t : ℕ) :
    ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ g t - adamIter η β₁ β₂ ζ x₁ v₀ g t‖ =
      ((β₁ / Real.sqrt β₂) / (1 - β₁ / Real.sqrt β₂)) *
        ‖adamIter η β₁ β₂ ζ x₁ v₀ g t - adamIter η β₁ β₂ ζ x₁ v₀ g (t - 1)‖ := by
  have hvec : adamAuxIter η β₁ β₂ ζ x₁ v₀ g t - adamIter η β₁ β₂ ζ x₁ v₀ g t =
      ((β₁ / Real.sqrt β₂) / (1 - β₁ / Real.sqrt β₂)) •
        (adamIter η β₁ β₂ ζ x₁ v₀ g t - adamIter η β₁ β₂ ζ x₁ v₀ g (t - 1)) := by
    ext i
    exact adamAuxIter_sub_adamIter_apply η β₁ β₂ ζ x₁ v₀ g hC₁.ne' t i
  have hcoeff : 0 ≤ (β₁ / Real.sqrt β₂) / (1 - β₁ / Real.sqrt β₂) :=
    div_nonneg (div_nonneg hβ₁ (Real.sqrt_nonneg β₂)) hC₁.le
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]

/-- First-difference identity for `u_{t+1,i} - u_{t,i}` in terms of `x_{t+1} - x_t` and
`x_t - x_{t-1}`. -/
theorem adamAuxIter_succ_sub_eq_diff {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    adamAuxIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i - adamAuxIter η β₁ β₂ ζ x₁ v₀ g t i =
      (adamIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i - adamIter η β₁ β₂ ζ x₁ v₀ g t i) /
        (1 - β₁ / Real.sqrt β₂) -
      (β₁ / Real.sqrt β₂) *
        ((adamIter η β₁ β₂ ζ x₁ v₀ g t i - adamIter η β₁ β₂ ζ x₁ v₀ g (t - 1) i) /
          (1 - β₁ / Real.sqrt β₂)) := by
  simp only [adamAuxIter_apply, Nat.add_sub_cancel]
  ring

/-- Exact three-term decomposition of `u_{t+1,i} - u_{t,i}`:
`u_{t+1,i} - u_{t,i} = -(η (1 - β₁) g_{t,i} / √(β₂ v_{t-1,i} + ζ)) / (1 - β₁ / √β₂)`
`+ (-η m_{t,i} / √(v_{t,i} + ζ) + η m_{t,i} / √(β₂ v_{t-1,i} + ζ)) / (1 - β₁ / √β₂)`
`+ (η β₁ m_{t-1,i} / √(β₂ v_{t-1,i} + β₂ ζ) - η β₁ m_{t-1,i} / √(β₂ v_{t-1,i} + ζ)) /`
`(1 - β₁ / √β₂)`. -/
theorem adamAuxIter_succ_sub_apply {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1) (hζ : 0 ≤ ζ) {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    adamAuxIter η β₁ β₂ ζ x₁ v₀ g (t + 1) i - adamAuxIter η β₁ β₂ ζ x₁ v₀ g t i =
      -(η * ((1 - β₁) * g t i / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ g (t - 1) i + ζ))) /
          (1 - β₁ / Real.sqrt β₂) +
        (-(η * (adamFirstMoment β₁ g t i / Real.sqrt (adamSecondMoment β₂ v₀ g t i + ζ))) +
            η * (adamFirstMoment β₁ g t i /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ g (t - 1) i + ζ))) /
          (1 - β₁ / Real.sqrt β₂) +
        (η * (β₁ * adamFirstMoment β₁ g (t - 1) i /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ g (t - 1) i + β₂ * ζ)) -
            η * (β₁ * adamFirstMoment β₁ g (t - 1) i /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ g (t - 1) i + ζ))) /
          (1 - β₁ / Real.sqrt β₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [adamAuxIter_succ_sub_eq_diff]
  simp only [Nat.add_sub_cancel]
  rw [adamIter_sub_apply η β₁ β₂ ζ x₁ v₀ g (k + 1) i,
    adamIter_sub_apply η β₁ β₂ ζ x₁ v₀ g k i]
  have hrec := adamFirstMoment_succ_apply β₁ g k i
  have hv_nonneg : 0 ≤ adamSecondMoment β₂ v₀ g k i + ζ :=
    add_nonneg (adamSecondMoment_nonneg g hv₀ hβ₂.le hβ₂1 k i) hζ
  have hsqrt_mul :
      Real.sqrt β₂ * Real.sqrt (adamSecondMoment β₂ v₀ g k i + ζ) =
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ g k i + β₂ * ζ) := by
    rw [← Real.sqrt_mul hβ₂.le, mul_add]
  have hterm2 :
      (β₁ / Real.sqrt β₂) *
          (-(η * (adamFirstMoment β₁ g k i /
            Real.sqrt (adamSecondMoment β₂ v₀ g k i + ζ))) /
            (1 - β₁ / Real.sqrt β₂)) =
        -(η * (β₁ * adamFirstMoment β₁ g k i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ g k i + β₂ * ζ))) /
          (1 - β₁ / Real.sqrt β₂) := by
    rw [← hsqrt_mul]
    ring
  rw [hterm2, hrec]
  ring

/-! ### 5. Determinism of `m_t`, `v_t`, `x_t`, `u_t` on past gradient prefixes -/

/-- If two gradient trajectories `g₁, g₂` agree on steps `1, ..., t`, then `m_t(g₁) = m_t(g₂)`. -/
theorem adamFirstMoment_congr {d : ℕ} (β₁ : ℝ)
    {g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s ≤ t → g₁ s = g₂ s) :
    adamFirstMoment β₁ g₁ t = adamFirstMoment β₁ g₂ t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    ext i
    simp only [adamFirstMoment_succ_apply]
    rw [ih (fun s hs1 hsn => h s hs1 (Nat.le_succ_of_le hsn)),
      h (n + 1) (by omega) le_rfl]

/-- If two gradient trajectories `g₁, g₂` agree on steps `1, ..., t`, then `v_t(g₁) = v_t(g₂)`. -/
theorem adamSecondMoment_congr {d : ℕ} (β₂ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s ≤ t → g₁ s = g₂ s) :
    adamSecondMoment β₂ v₀ g₁ t = adamSecondMoment β₂ v₀ g₂ t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    ext i
    simp only [adamSecondMoment_succ_apply]
    rw [ih (fun s hs1 hsn => h s hs1 (Nat.le_succ_of_le hsn)),
      h (n + 1) (by omega) le_rfl]

/-- If two gradient trajectories `g₁, g₂` agree on steps `1, ..., t - 1`, then
`x_t(g₁) = x_t(g₂)`. -/
theorem adamIter_congr {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    {g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s < t → g₁ s = g₂ s) :
    adamIter η β₁ β₂ ζ x₁ v₀ g₁ t = adamIter η β₁ β₂ ζ x₁ v₀ g₂ t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · ext i
      rw [adamIter_succ_apply η β₁ β₂ ζ x₁ v₀ g₁ hn i,
        adamIter_succ_apply η β₁ β₂ ζ x₁ v₀ g₂ hn i,
        ih (fun s hs1 hsn => h s hs1 (Nat.lt_succ_of_lt hsn)),
        adamFirstMoment_congr β₁ (fun s hs1 hsn => h s hs1 (Nat.lt_succ_of_le hsn)),
        adamSecondMoment_congr β₂ v₀ (fun s hs1 hsn => h s hs1 (Nat.lt_succ_of_le hsn))]

/-- If two gradient trajectories `g₁, g₂` agree on steps `1, ..., t - 1`, then
`u_t(g₁) = u_t(g₂)`. -/
theorem adamAuxIter_congr {d : ℕ} (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    {g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s < t → g₁ s = g₂ s) :
    adamAuxIter η β₁ β₂ ζ x₁ v₀ g₁ t = adamAuxIter η β₁ β₂ ζ x₁ v₀ g₂ t := by
  ext i
  simp only [adamAuxIter_apply]
  rw [adamIter_congr η β₁ β₂ ζ x₁ v₀ h,
    adamIter_congr η β₁ β₂ ζ x₁ v₀
      (fun s hs1 hst => h s hs1 (Nat.lt_of_lt_of_le hst (Nat.sub_le t 1)))]

/-! ### 6. Bochner-integral Cauchy–Schwarz, square-root Jensen, and domination integrability -/

/-- Bochner-integral Cauchy–Schwarz inequality for nonnegative integrable random variables:
`(∫ X Y dν)² ≤ (∫ X² dν) (∫ Y² dν)`. -/
theorem integral_mul_sq_le_sq_mul_sq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {X Y : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω)
    (hX2 : Integrable (fun ω => (X ω) ^ 2) ν)
    (hY2 : Integrable (fun ω => (Y ω) ^ 2) ν)
    (hXY : Integrable (fun ω => X ω * Y ω) ν) :
    (∫ ω, X ω * Y ω ∂ν) ^ 2 ≤ (∫ ω, (X ω) ^ 2 ∂ν) * (∫ ω, (Y ω) ^ 2 ∂ν) := by
  set A := ∫ ω, (X ω) ^ 2 ∂ν
  set B := ∫ ω, (Y ω) ^ 2 ∂ν
  set C := ∫ ω, X ω * Y ω ∂ν
  have hA : 0 ≤ A := integral_nonneg fun ω => sq_nonneg (X ω)
  have hB : 0 ≤ B := integral_nonneg fun ω => sq_nonneg (Y ω)
  have hC : 0 ≤ C := integral_nonneg fun ω => mul_nonneg (hX ω) (hY ω)
  have hquad : ∀ a b : ℝ, 2 * a * b * C ≤ a ^ 2 * A + b ^ 2 * B := by
    intro a b
    have hpt : ∀ ω, 2 * a * b * (X ω * Y ω) ≤ a ^ 2 * (X ω) ^ 2 + b ^ 2 * (Y ω) ^ 2 := by
      intro ω
      have hsq : 0 ≤ (a * X ω - b * Y ω) ^ 2 := sq_nonneg _
      linarith
    have hint1 : Integrable (fun ω => 2 * a * b * (X ω * Y ω)) ν := hXY.const_mul (2 * a * b)
    have hint2 : Integrable (fun ω => a ^ 2 * (X ω) ^ 2 + b ^ 2 * (Y ω) ^ 2) ν :=
      (hX2.const_mul (a ^ 2)).add (hY2.const_mul (b ^ 2))
    have hle := integral_mono hint1 hint2 hpt
    rw [integral_const_mul, integral_add (hX2.const_mul _) (hY2.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  rcases eq_or_lt_of_le hB with hB0 | hB_pos
  · have h1 := hquad C (A + 1)
    rw [← hB0] at h1
    nlinarith [hA]
  · have h1 := hquad B C
    have h2 : B * (C ^ 2 - A * B) ≤ 0 := by nlinarith [h1]
    have h3 : C ^ 2 - A * B ≤ 0 := nonpos_of_mul_nonpos_right h2 hB_pos
    linarith

/-- Bochner-integral square-root Jensen inequality `∫ √Z dν ≤ √(∫ Z dν)` on any probability
space `[IsProbabilityMeasure ν]`. -/
theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {Z : Ω → ℝ} (hZ : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable Z ν) (hsqrt_int : Integrable (fun ω => Real.sqrt (Z ω)) ν) :
    ∫ ω, Real.sqrt (Z ω) ∂ν ≤ Real.sqrt (∫ ω, Z ω ∂ν) := by
  set I := ∫ ω, Real.sqrt (Z ω) ∂ν
  set J := ∫ ω, Z ω ∂ν
  have hI : 0 ≤ I := integral_nonneg fun ω => Real.sqrt_nonneg (Z ω)
  have hJ : 0 ≤ J := integral_nonneg hZ
  have hpt : ∀ ω, 2 * I * Real.sqrt (Z ω) ≤ Z ω + I ^ 2 := by
    intro ω
    have hsq : 0 ≤ (Real.sqrt (Z ω) - I) ^ 2 := sq_nonneg _
    have hZ_sq : (Real.sqrt (Z ω)) ^ 2 = Z ω := Real.sq_sqrt (hZ ω)
    linarith
  have hle :=
    integral_mono (hsqrt_int.const_mul (2 * I)) (hZ_int.add (integrable_const (I ^ 2))) hpt
  have hadd : ∫ ω, (Z ω + I ^ 2) ∂ν = J + I ^ 2 := by
    rw [integral_add hZ_int (integrable_const (I ^ 2)), integral_const, probReal_univ, one_smul]
  rw [integral_const_mul] at hle
  change 2 * I * I ≤ ∫ ω, (Z ω + I ^ 2) ∂ν at hle
  rw [hadd] at hle
  have hI2 : I ^ 2 ≤ J := by linarith
  rw [← Real.sqrt_sq hI]
  exact Real.sqrt_le_sqrt hI2

/-! ### 7. Assumption 2: Coordinate-wise Affine Noise Variance -/

/-- Coordinate-wise affine noise variance on a filtered probability space `(Ω, μ)` with regular
conditional probability distributions `κ t : Ω → Measure Ω` given `ℱ_t = σ(g_1, ..., g_{t-1})`:
* `κ t ω` is a probability measure fixing the past gradients `g_1, ..., g_{t-1}` at `ω`;
* `g_{t,i}` is measurable and square-integrable under `μ` and `κ t ω`;
* conditional expectation satisfies the tower property
  `∫ ω, (∫ ω', Z ω' ∂(κ t ω)) ∂μ = ∫ ω, Z ω ∂μ`;
* `𝔼[g_{t,i} | ℱ_t] = ∂_i f(x_t)` (unbiased stochastic gradient);
* `𝔼[g_{t,i}² | ℱ_t] ≤ D₀ + D₁ (∂_i f(x_t))²` for all `i ∈ [d]` (coordinate-wise affine noise
  variance). -/
structure IsCoordAffineNoiseVariance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (κ : ℕ → Ω → Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (D₀ D₁ η β₁ β₂ ζ : ℝ)
    (x₁ v₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Each conditional distribution `κ t ω` given `ℱ_t` is a probability measure for active
  steps `t ≥ 1`. -/
  isProb : ∀ {t : ℕ}, 1 ≤ t → ∀ (ω : Ω), IsProbabilityMeasure (κ t ω)
  /-- Conditioned on `ℱ_t = σ(g_1, ..., g_{t-1})` at `ω`, the past gradients `g_s` (`1 ≤ s < t`)
  coincide with `g_s(ω)` almost everywhere under `κ t ω`. -/
  past_fixed : ∀ {t : ℕ}, 1 ≤ t → ∀ ω : Ω, ∀ᵐ ω' ∂(κ t ω), ∀ s, 1 ≤ s → s < t → g s ω' = g s ω
  /-- Measurability of each active stochastic gradient coordinate `ω ↦ g_t(ω)_i` (`t ≥ 1`). -/
  measurable_g : ∀ {t : ℕ}, 1 ≤ t → ∀ (i : Fin d), Measurable (fun ω => g t ω i)
  /-- Square-integrability of `g_{t,i}` under `κ t ω` for every active step `t ≥ 1`. -/
  integrable_sq_cond : ∀ {t : ℕ}, 1 ≤ t → ∀ (ω : Ω) (i : Fin d),
    Integrable (fun ω' => (g t ω' i) ^ 2) (κ t ω)
  /-- Square-integrability of `g_{t,i}` under `μ` for every active step `t ≥ 1`. -/
  integrable_sq : ∀ {t : ℕ}, 1 ≤ t → ∀ (i : Fin d), Integrable (fun ω => (g t ω i) ^ 2) μ
  /-- Tower property (law of total expectation) for `κ t`:
  `𝔼[𝔼[Z | ℱ_t]] = 𝔼[Z]`. -/
  tower : ∀ {t : ℕ}, 1 ≤ t → ∀ Z : Ω → ℝ,
    Integrable Z μ → (∀ ω, Integrable Z (κ t ω)) →
      Integrable (fun ω => ∫ ω', Z ω' ∂(κ t ω)) μ ∧
        ∫ ω, (∫ ω', Z ω' ∂(κ t ω)) ∂μ = ∫ ω, Z ω ∂μ
  /-- Unbiasedness of the stochastic gradient estimate `𝔼[g_{t,i} | ℱ_t] = ∂_i f(x_t)`. -/
  unbiased : ∀ {t : ℕ}, 1 ≤ t → ∀ (ω : Ω) (i : Fin d),
    ∫ ω', g t ω' i ∂(κ t ω) =
      gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i
  /-- Coordinate-wise affine noise variance bound
  `𝔼[g_{t,i}² | ℱ_t] ≤ D₀ + D₁ (∂_i f(x_t))²`. -/
  affine_variance : ∀ {t : ℕ}, 1 ≤ t → ∀ (ω : Ω) (i : Fin d),
    ∫ ω', (g t ω' i) ^ 2 ∂(κ t ω) ≤
      D₀ + D₁ * (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2

namespace IsCoordAffineNoiseVariance

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₁ β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Under `κ t ω`, past and current squared gradient coordinates `(g s · i)²` (`1 ≤ s ≤ t`) are
integrable: for `s = t` this is `integrable_sq_cond`, and for `1 ≤ s < t` it follows from
`past_fixed` and `isProb`. -/
theorem integrable_sq_cond_of_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ω : Ω) (i : Fin d) :
    Integrable (fun ω' => (g s ω' i) ^ 2) (κ t ω) := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  · have := h.isProb (le_trans hs hst) ω
    refine (integrable_const ((g s ω i) ^ 2)).congr ?_
    filter_upwards [h.past_fixed (le_trans hs hst) ω] with ω' hω'
    rw [hω' s hs hlt]
  · exact h.integrable_sq_cond hs ω i

/-- Under `κ t ω`, `m_{t-1}(ω') = m_{t-1}(ω)`, `v_{t-1}(ω') = v_{t-1}(ω)`,
`x_t(ω') = x_t(ω)`, `x_{t-1}(ω') = x_{t-1}(ω)`, and `u_t(ω') = u_t(ω)` almost everywhere. -/
theorem ae_past_trajectories_eq
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∀ᵐ ω' ∂(κ t ω),
      adamFirstMoment β₁ (fun s => g s ω') (t - 1) =
        adamFirstMoment β₁ (fun s => g s ω) (t - 1) ∧
      adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) =
        adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) ∧
      adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') t =
        adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t ∧
      adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1) =
        adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1) ∧
      adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') t =
        adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t := by
  filter_upwards [h.past_fixed ht ω] with ω' hω'
  have hle : ∀ s, 1 ≤ s → s ≤ t - 1 → g s ω' = g s ω :=
    fun s hs1 hst => hω' s hs1 (by omega)
  have hlt_prev : ∀ s, 1 ≤ s → s < t - 1 → g s ω' = g s ω :=
    fun s hs1 hst => hω' s hs1 (by omega)
  exact ⟨adamFirstMoment_congr β₁ hle,
    adamSecondMoment_congr β₂ v₀ hle,
    adamIter_congr η β₁ β₂ ζ x₁ v₀ hω',
    adamIter_congr η β₁ β₂ ζ x₁ v₀ hlt_prev,
    adamAuxIter_congr η β₁ β₂ ζ x₁ v₀ hω'⟩

/-- Measurability of `ω ↦ m_t(ω)_i`. -/
theorem measurable_adamFirstMoment
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (t : ℕ) (i : Fin d) :
    Measurable (fun ω => adamFirstMoment β₁ (fun s => g s ω) t i) := by
  induction t with
  | zero =>
    simp only [adamFirstMoment_zero]
    exact measurable_const
  | succ n ih =>
    simp only [adamFirstMoment_succ_apply]
    exact (ih.const_mul β₁).add ((h.measurable_g (Nat.succ_pos n) i).const_mul (1 - β₁))

/-- Measurability of `ω ↦ v_t(ω)_i`. -/
theorem measurable_adamSecondMoment
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (t : ℕ) (i : Fin d) :
    Measurable (fun ω => adamSecondMoment β₂ v₀ (fun s => g s ω) t i) := by
  induction t with
  | zero =>
    simp only [adamSecondMoment_zero]
    exact measurable_const
  | succ n ih =>
    simp only [adamSecondMoment_succ_apply]
    exact (ih.const_mul β₂).add
      (((h.measurable_g (Nat.succ_pos n) i).pow_const 2).const_mul (1 - β₂))

/-- Measurability of `ω ↦ x_t(ω)_i`. -/
theorem measurable_adamIter_apply
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (t : ℕ) (i : Fin d) :
    Measurable (fun ω => adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t i) := by
  induction t with
  | zero =>
    simp only [adamIter_zero]
    exact measurable_const
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · change Measurable (fun _ : Ω => x₁ i)
      exact measurable_const
    · have hstep : (fun ω => adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (n + 1) i) =
          fun ω => adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) n i -
            η * (adamFirstMoment β₁ (fun s => g s ω) n i /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) n i + ζ)) := by
        ext ω
        exact adamIter_succ_apply η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) hn i
      rw [hstep]
      exact ih.sub (((h.measurable_adamFirstMoment n i).div
        ((h.measurable_adamSecondMoment n i).add_const ζ).sqrt).const_mul η)

/-- Measurability of `ω ↦ F (x_t(ω))` for any continuous function
`F : EuclideanSpace ℝ (Fin d) → ℝ`. -/
theorem measurable_comp_adamIter
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (t : ℕ) :
    Measurable (fun ω => F (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)) := by
  have hpi : Measurable (fun ω => (fun i : Fin d =>
      adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t i)) :=
    Measurable.of_eval fun i => h.measurable_adamIter_apply t i
  have hcont : Continuous (fun v : Fin d → ℝ => F ((EuclideanSpace.equiv (Fin d) ℝ).symm v)) :=
    hF.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  exact hcont.measurable.comp hpi

/-- Measurability of `ω ↦ u_t(ω)_i`. -/
theorem measurable_adamAuxIter_apply
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (t : ℕ) (i : Fin d) :
    Measurable (fun ω => adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t i) := by
  simp only [adamAuxIter_apply]
  exact ((h.measurable_adamIter_apply t i).sub
    ((h.measurable_adamIter_apply (t - 1) i).const_mul (β₁ / Real.sqrt β₂))).div_const
    (1 - β₁ / Real.sqrt β₂)

/-- Measurability of `ω ↦ F (u_t(ω))` for any continuous function
`F : EuclideanSpace ℝ (Fin d) → ℝ`. -/
theorem measurable_comp_adamAuxIter
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (t : ℕ) :
    Measurable (fun ω => F (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)) := by
  have hpi : Measurable (fun ω => (fun i : Fin d =>
      adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t i)) :=
    Measurable.of_eval fun i => h.measurable_adamAuxIter_apply t i
  have hcont : Continuous (fun v : Fin d → ℝ => F ((EuclideanSpace.equiv (Fin d) ℝ).symm v)) :=
    hF.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  exact hcont.measurable.comp hpi

/-- Any measurable function `Z : Ω → ℝ` uniformly bounded in absolute value by a constant `C` is
integrable on any finite measure space `[IsFiniteMeasure ν]`. -/
theorem integrable_of_abs_le_const {ν : Measure Ω} [IsFiniteMeasure ν]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {C : ℝ} (hbound : ∀ ω, |Z ω| ≤ C) :
    Integrable Z ν := by
  refine (integrable_const C).mono' hZ_meas.aestronglyMeasurable (ae_of_all ν fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hbound ω

/-- Any measurable function `Z : Ω → ℝ` uniformly bounded in absolute value by a constant `C` is
integrable under `κ t ω` for any active step `t ≥ 1`. -/
theorem integrable_cond_of_abs_le_const
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    {C : ℝ} (hbound : ∀ ω', |Z ω'| ≤ C) :
    Integrable Z (κ t ω) := by
  have := h.isProb ht ω
  exact integrable_of_abs_le_const hZ_meas hbound

private lemma integrable_finset_sum_aux {ι : Type*} {ν : Measure Ω} (s : Finset ι)
    {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Integrable (F i) ν) :
    Integrable (fun ω => ∑ i ∈ s, F i ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero Ω ℝ ν
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Domination integrability criterion on any finite measure space `[IsFiniteMeasure ν]`:
any measurable function `Z : Ω → ℝ` bounded in absolute value by
`C₀ + C₁ * ∑_{s=1}^T ∑_{i : Fin d} g_{s,i}²` is integrable whenever each `g_{s,i}²` (`1 ≤ s ≤ T`)
is integrable. -/
theorem integrable_of_abs_le_sum_sq {ν : Measure Ω} [IsFiniteMeasure ν] {T : ℕ}
    (hsq : ∀ {s : ℕ}, 1 ≤ s → s ≤ T → ∀ (i : Fin d), Integrable (fun ω => (g s ω i) ^ 2) ν)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {C₀ C₁ : ℝ}
    (hbound : ∀ ω, |Z ω| ≤ C₀ + C₁ * ∑ s ∈ Finset.Icc 1 T, ∑ i : Fin d, (g s ω i) ^ 2) :
    Integrable Z ν := by
  have hsum : Integrable (fun ω => ∑ s ∈ Finset.Icc 1 T, ∑ i : Fin d, (g s ω i) ^ 2) ν :=
    integrable_finset_sum_aux (Finset.Icc 1 T) fun s hs =>
      integrable_finset_sum_aux Finset.univ fun i _ =>
        hsq (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2 i
  have hdom : Integrable
      (fun ω => C₀ + C₁ * ∑ s ∈ Finset.Icc 1 T, ∑ i : Fin d, (g s ω i) ^ 2) ν :=
    (integrable_const C₀).add (hsum.const_mul C₁)
  refine hdom.mono' hZ_meas.aestronglyMeasurable (ae_of_all ν fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hbound ω

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
