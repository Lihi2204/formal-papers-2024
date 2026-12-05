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

public import Papers.arxiv_2412_09077.ContinuousRate

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial and Exponential ODE Coefficient Schedules and 2D Witnesses

This module formalizes the polynomial and exponential coefficient schedules from Section 2 of
Yuan–Zhang (`arXiv:2412.09077v1`, `\label{ex:continuouspolynomial}` and
`\label{ex:continuousexponential}`), their resulting $O(1 / t^p)$ and $O(\exp(-\lambda t))$
convergence rate corollaries, and concrete non-degenerate 2D intended-domain solution witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2412_09077.polyODEA`, `Papers.arxiv_2412_09077.polyODEB`,
  `Papers.arxiv_2412_09077.polyODEC`,
  `Papers.arxiv_2412_09077.continuous_rate_bound_polynomial`: polynomial ODE schedule
  (`a_t = c_t = p t^{p-1}`, `b_t = t / p`) and $O(1 / t^p)$ convergence rate.
* `Papers.arxiv_2412_09077.expODEA`, `Papers.arxiv_2412_09077.expODEB`,
  `Papers.arxiv_2412_09077.expODEC`,
  `Papers.arxiv_2412_09077.continuous_rate_bound_exponential`: exponential ODE schedule
  (`a_t = c_t = λ exp(λ t)`, `b_t = λ⁻¹`) and $O(\exp(-\lambda t))$ convergence rate.
* `Papers.arxiv_2412_09077.witnessOp2`, `Papers.arxiv_2412_09077.isPosDefOp_witnessOp2`,
  `Papers.arxiv_2412_09077.continuous_ode_witness_2d`,
  `Papers.arxiv_2412_09077.continuous_ode_witness_diagPosDefOp2`: non-degenerate 2D
  intended-domain witnesses jointly satisfying all continuous ODE rate hypotheses.

## Source correspondence

* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 269–272): `polyODEA`,
  `Papers.arxiv_2412_09077.polyODEB`, `Papers.arxiv_2412_09077.polyODEC`,
  `Papers.arxiv_2412_09077.continuous_rate_bound_polynomial`.
* Section 2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 274–277): `expODEA`,
  `Papers.arxiv_2412_09077.expODEB`, `Papers.arxiv_2412_09077.expODEC`,
  `Papers.arxiv_2412_09077.continuous_rate_bound_exponential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2412_09077

section ExamplesAndWitnesses

/-- Polynomial ODE coefficient `a_t = p * t ^ (p - 1)`. -/
def polyODEA (p t : ℝ) : ℝ := p * t ^ (p - 1)

/-- Definitional formula for `Papers.arxiv_2412_09077.polyODEA`. -/
theorem polyODEA_def (p t : ℝ) : polyODEA p t = p * t ^ (p - 1) := (rfl)

/-- Polynomial ODE coefficient `b_t = t / p`. -/
def polyODEB (p t : ℝ) : ℝ := t / p

/-- Definitional formula for `Papers.arxiv_2412_09077.polyODEB`. -/
theorem polyODEB_def (p t : ℝ) : polyODEB p t = t / p := (rfl)

/-- Polynomial ODE coefficient `c_t = p * t ^ (p - 1)`. -/
def polyODEC (p t : ℝ) : ℝ := p * t ^ (p - 1)

/-- Definitional formula for `Papers.arxiv_2412_09077.polyODEC`. -/
theorem polyODEC_def (p t : ℝ) : polyODEC p t = p * t ^ (p - 1) := (rfl)

/-- Positivity of `polyODEA p t` for `1 ≤ p` and `t > 0`. -/
theorem polyODEA_pos {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) : 0 < polyODEA p t := by
  rw [polyODEA_def]
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos ht _)

/-- Positivity of `polyODEB p t` for `1 ≤ p` and `t > 0`. -/
theorem polyODEB_pos {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) : 0 < polyODEB p t := by
  rw [polyODEB_def]
  exact div_pos ht (by linarith)

/-- Positivity of `polyODEC p t` for `1 ≤ p` and `t > 0`. -/
theorem polyODEC_pos {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) : 0 < polyODEC p t := by
  rw [polyODEC_def]
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos ht _)

/-- Nonnegativity of `polyODEA p 0` for `1 ≤ p`. -/
theorem polyODEA_nonneg_zero {p : ℝ} (hp : 1 ≤ p) : 0 ≤ polyODEA p 0 := by
  rw [polyODEA_def]
  exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)

/-- Vanishing `polyODEB p 0 = 0`. -/
@[simp, grind =]
theorem polyODEB_zero (p : ℝ) : polyODEB p 0 = 0 := by simp [polyODEB_def]

/-- Nonnegativity of `polyODEC p 0` for `1 ≤ p`. -/
theorem polyODEC_nonneg_zero {p : ℝ} (hp : 1 ≤ p) : 0 ≤ polyODEC p 0 := by
  rw [polyODEC_def]
  exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)

/-- Identity `polyODEA p t * polyODEB p t = t ^ p` for `1 ≤ p` and `t ≥ 0`. -/
theorem polyODEA_mul_b_eq {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    polyODEA p t * polyODEB p t = t ^ p := by
  rw [polyODEA_def, polyODEB_def]
  have hp0 : p ≠ 0 := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hp0]
  · rw [show p * t ^ (p - 1) * (t / p) = (p / p) * (t ^ (p - 1) * t) by ring,
      div_self hp0, one_mul, ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]

/-- Differentiability of `t ↦ polyODEA p t * polyODEB p t` on `[0, ∞)` for `1 ≤ p`. -/
theorem differentiableOn_polyODE_mul {p : ℝ} (hp : 1 ≤ p) :
    DifferentiableOn ℝ (fun t ↦ polyODEA p t * polyODEB p t) (Ici 0) :=
  (Real.differentiable_rpow_const hp).differentiableOn.congr
    fun _ ht ↦ polyODEA_mul_b_eq hp ht

/-- Derivative identity `deriv (fun s ↦ polyODEA p s * polyODEB p s) t = polyODEA p t` for
`1 ≤ p` and `t > 0`. -/
theorem deriv_polyODE_mul_eq {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) :
    deriv (fun s ↦ polyODEA p s * polyODEB p s) t = polyODEA p t := by
  have hev : (fun s ↦ polyODEA p s * polyODEB p s) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ p := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact polyODEA_mul_b_eq hp hs.le
  rw [hev.deriv_eq, (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv, polyODEA_def]

/-- `O(1 / t ^ p)` convergence rate for the polynomial ODE parameter family (`1 ≤ p`). -/
theorem continuous_rate_bound_polynomial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {x₀ : H} {X Z : ℝ → H} {p : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty) (hp : 1 ≤ p)
    (hsol : IsSymplecticODESol L hL f (polyODEA p) (polyODEB p) (polyODEC p) x₀ X Z)
    {t : ℝ} (ht : 0 < t) :
    f (X t) - realMinValue f ≤ distL L x₀ (realMinimizerSet f) ^ 2 / (2 * t ^ p) := by
  have hA_nn : ∀ s > 0, 0 ≤ deriv (fun u ↦ polyODEA p u * polyODEB p u) s := fun s hs ↦ by
    rw [deriv_polyODE_mul_eq hp hs]
    exact (polyODEA_pos hp hs).le
  have hA_le : ∀ s > 0, deriv (fun u ↦ polyODEA p u * polyODEB p u) s ≤ polyODEA p s :=
    fun s hs ↦ (deriv_polyODE_mul_eq hp hs).le
  have hrate := continuous_rate_bound hf_conv hf_diff hΩ hsol hA_nn hA_le ht
  rw [polyODEA_mul_b_eq hp le_rfl, Real.zero_rpow (by linarith), zero_div, zero_mul, zero_add,
    polyODEA_mul_b_eq hp ht.le] at hrate
  exact hrate

/-- Exponential ODE coefficient `a_t = λ * exp(λ t)`. -/
def expODEA (lam t : ℝ) : ℝ := lam * Real.exp (lam * t)

/-- Definitional formula for `Papers.arxiv_2412_09077.expODEA`. -/
theorem expODEA_def (lam t : ℝ) : expODEA lam t = lam * Real.exp (lam * t) := (rfl)

/-- Exponential ODE coefficient `b_t = λ⁻¹`. -/
def expODEB (lam _ : ℝ) : ℝ := lam⁻¹

/-- Definitional formula for `Papers.arxiv_2412_09077.expODEB`. -/
theorem expODEB_def (lam t : ℝ) : expODEB lam t = lam⁻¹ := (rfl)

/-- Exponential ODE coefficient `c_t = λ * exp(λ t)`. -/
def expODEC (lam t : ℝ) : ℝ := lam * Real.exp (lam * t)

/-- Definitional formula for `Papers.arxiv_2412_09077.expODEC`. -/
theorem expODEC_def (lam t : ℝ) : expODEC lam t = lam * Real.exp (lam * t) := (rfl)

/-- Positivity of `expODEA lam t` for `0 < lam`. -/
theorem expODEA_pos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : 0 < expODEA lam t :=
  mul_pos hlam (Real.exp_pos _)

/-- Positivity of `expODEB lam t` for `0 < lam`. -/
theorem expODEB_pos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : 0 < expODEB lam t :=
  inv_pos.2 hlam

/-- Positivity of `expODEC lam t` for `0 < lam`. -/
theorem expODEC_pos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : 0 < expODEC lam t :=
  mul_pos hlam (Real.exp_pos _)

/-- Identity `expODEA lam t * expODEB lam t = exp(λ t)` for `0 < lam`. -/
theorem expODEA_mul_b_eq {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    expODEA lam t * expODEB lam t = Real.exp (lam * t) := by
  rw [expODEA_def, expODEB_def, mul_right_comm, mul_inv_cancel₀ hlam.ne', one_mul]

/-- Differentiability of `t ↦ expODEA lam t * expODEB lam t` on `[0, ∞)` for `0 < lam`. -/
theorem differentiableOn_expODE_mul {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableOn ℝ (fun t ↦ expODEA lam t * expODEB lam t) (Ici 0) :=
  ((differentiable_id.const_mul lam).exp).differentiableOn.congr
    fun t _ ↦ expODEA_mul_b_eq hlam t

/-- Derivative identity `deriv (fun s ↦ expODEA lam s * expODEB lam s) t = expODEA lam t` for
`0 < lam`. -/
theorem deriv_expODE_mul_eq {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    deriv (fun s ↦ expODEA lam s * expODEB lam s) t = expODEA lam t := by
  have heq : (fun s ↦ expODEA lam s * expODEB lam s) = fun s ↦ Real.exp (lam * s) :=
    funext (expODEA_mul_b_eq hlam)
  have hd : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul lam).exp
  rw [heq, hd.deriv, mul_comm, expODEA_def]

/-- `O(exp(-λ t))` convergence rate for the exponential ODE parameter family (`0 < λ`). -/
theorem continuous_rate_bound_exponential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : H →L[ℝ] H} {hL : IsPosDefOp L}
    {f : H → ℝ} {x₀ : H} {X Z : ℝ → H} {lam : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ContDiff ℝ 1 f)
    (hΩ : (realMinimizerSet f).Nonempty) (hlam : 0 < lam)
    (hsol : IsSymplecticODESol L hL f (expODEA lam) (expODEB lam) (expODEC lam) x₀ X Z)
    {t : ℝ} (ht : 0 < t) :
    f (X t) - realMinValue f ≤
      Real.exp (-lam * t) *
        (f x₀ - realMinValue f + (1 / 2 : ℝ) * distL L x₀ (realMinimizerSet f) ^ 2) := by
  have hA_nn : ∀ s > 0, 0 ≤ deriv (fun u ↦ expODEA lam u * expODEB lam u) s := fun s _ ↦ by
    rw [deriv_expODE_mul_eq hlam s]
    exact (expODEA_pos hlam s).le
  have hA_le : ∀ s > 0, deriv (fun u ↦ expODEA lam u * expODEB lam u) s ≤ expODEA lam s :=
    fun s _ ↦ (deriv_expODE_mul_eq hlam s).le
  have hrate := continuous_rate_bound hf_conv hf_diff hΩ hsol hA_nn hA_le ht
  rw [expODEA_mul_b_eq hlam 0, expODEA_mul_b_eq hlam t, mul_zero, Real.exp_zero] at hrate
  refine hrate.trans_eq ?_
  rw [show -lam * t = -(lam * t) by ring, Real.exp_neg, inv_eq_one_div]
  ring

private def e1Vec2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Anisotropic 2D positive definite diagonal operator `L(x₀, x₁) = (x₀, 2 x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessOp2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (innerSL ℝ e1Vec2).smulRight e1Vec2

/-- Coordinate evaluation of `Papers.arxiv_2412_09077.witnessOp2`. -/
@[simp, grind =]
theorem witnessOp2_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    witnessOp2 x i = if i = 0 then x 0 else 2 * x 1 := by
  have hinner : ⟪e1Vec2, x⟫_ℝ = x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e1Vec2]
  simp only [witnessOp2, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hinner]
  fin_cases i
  · simp [e1Vec2]
  · simp [e1Vec2]
    ring

/-- `witnessOp2` is a non-scalar positive definite operator on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPosDefOp_witnessOp2 :
    IsPosDefOp witnessOp2 ∧
      ∀ c : ℝ, witnessOp2 ≠ c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨isPosDefOp_iff.2 ⟨fun x y ↦ ?_, 1, zero_lt_one, fun x ↦ ?_⟩, fun c hc ↦ ?_⟩
  · change ⟪witnessOp2 x, y⟫_ℝ = ⟪x, witnessOp2 y⟫_ℝ
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessOp2_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Real.inner_apply]
    ring
  · rw [one_mul, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessOp2_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Real.inner_apply,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1)]
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun hc (WithLp.toLp 2 ![1, 1]))
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun hc (WithLp.toLp 2 ![1, 1]))
    simp only [witnessOp2_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    norm_num at h0 h1
    linarith

private lemma witness_exp_ode_sol
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hL : IsPosDefOp L)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = L x) :
    let a : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-2 * (Real.exp (t / 2) - 1)) • x₀
    IsSymplecticODESol L hL f a b c x₀ X X ∧
      (∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t) ∧
      (∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t) ∧
      X 1 ≠ X 0 := by
  intro a b c x₀ X
  have hinv_grad : ∀ x, posDefInv L hL (gradient f x) = x := fun x ↦ by
    rw [hgrad x, posDefInv_apply]
  have hφ : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * (Real.exp (s / 2) - 1)))
        (-(Real.exp (t / 2)) * Real.exp (-2 * (Real.exp (t / 2) - 1))) t := fun t ↦ by
    have hs2 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id t).div_const 2
    have hexp : HasDerivAt (fun s : ℝ ↦ -2 * (Real.exp (s / 2) - 1))
        (-2 * (Real.exp (t / 2) * (1 / 2))) t := (hs2.exp.sub_const 1).const_mul (-2)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hexp.exp
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (-(Real.exp (t / 2)) • X t) t := fun t ↦ by
    simpa [X, smul_smul, neg_smul] using (hφ t).smul_const x₀
  have hsol : IsSymplecticODESol L hL f a b c x₀ X X := by
    rw [isSymplecticODESol_iff]
    refine ⟨fun t _ ↦ ⟨Real.exp_pos _, zero_lt_one, Real.exp_pos _⟩,
      ⟨(Real.exp_pos _).le, zero_le_one, (Real.exp_pos _).le⟩,
      ((differentiable_id.div_const 2).exp.mul (differentiable_const 1)).differentiableOn,
      fun t _ ↦ (hX_deriv t).differentiableAt.differentiableWithinAt,
      fun t _ ↦ (hX_deriv t).differentiableAt.differentiableWithinAt,
      by simp [X], by simp [X], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [(hX_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht), hinv_grad]
      simp [b, c]
    · rw [(hX_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht), hinv_grad]
  have hA_deriv : ∀ t : ℝ, deriv (fun s ↦ a s * b s) t = (1 / 2 : ℝ) * Real.exp (t / 2) :=
    fun t ↦ by
      have hd : HasDerivAt (fun s ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t :=
        ((hasDerivAt_id t).div_const 2).exp
      have heq : (fun s ↦ a s * b s) = fun s ↦ Real.exp (s / 2) := funext fun s ↦ by simp [a, b]
      rw [heq, hd.deriv, mul_comm]
  refine ⟨hsol, fun t _ ↦ by rw [hA_deriv]; positivity,
    fun t _ ↦ by rw [hA_deriv]; dsimp [a]; linarith [Real.exp_pos (t / 2)], fun h01 ↦ ?_⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
  simp only [X, PiLp.smul_apply, smul_eq_mul, x₀, Matrix.cons_val_zero, mul_one,
    zero_div, Real.exp_zero, sub_self, mul_zero] at hcoord
  have hneg : -2 * (Real.exp (1 / 2 : ℝ) - 1) < 0 := by
    have : 1 < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.2 (by norm_num)
    linarith
  exact (Real.exp_lt_one_iff.2 hneg).ne hcoord

/-- Non-degenerate 2D intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with `witnessOp2`
(`L(x₀, x₁) = (x₀, 2 x₁)`), `f(x) = (1 / 2) x₀² + x₁²`, `x₀ = (1, 1)`, and exponentially growing
`a_t = c_t = exp(t / 2)`, `b_t = 1`, jointly satisfying all continuous ODE rate hypotheses and
producing a non-constant, non-trivial solution trajectory. -/
theorem continuous_ode_witness_2d :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (x 1) ^ 2
    let a : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-2 * (Real.exp (t / 2) - 1)) • x₀
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) := X
    ∃ hL : IsPosDefOp witnessOp2,
      ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (realMinimizerSet f).Nonempty ∧
      IsSymplecticODESol witnessOp2 hL f a b c x₀ X Z ∧
      (∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t) ∧
      (∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t) ∧
      X 1 ≠ X 0 := by
  intro f a b c x₀ X Z
  have hL := isPosDefOp_witnessOp2.1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf_eq : f = fun x ↦ (1 / 2 : ℝ) * (p0 x) ^ 2 + (p1 x) ^ 2 := rfl
  have hsq : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) := even_two.convexOn_pow (𝕜 := ℝ)
  have hf_conv : ConvexOn ℝ univ f := by
    rw [hf_eq]
    exact ((hsq.comp_linearMap p0.toLinearMap).smul (by norm_num)).add
      (hsq.comp_linearMap p1.toLinearMap)
  have hf_diff : ContDiff ℝ 1 f := by
    rw [hf_eq]
    exact (contDiff_const.mul ((p0.contDiff).pow 2)).add ((p1.contDiff).pow 2)
  have hmin0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ realMinimizerSet f := by
    rw [mem_realMinimizerSet_iff]
    intro y
    change (1 / 2 : ℝ) * ((0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ≤ (1 / 2 : ℝ) * (y 0) ^ 2 + (y 1) ^ 2
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    positivity
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = witnessOp2 x := fun x ↦ by
    have hfd0 := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
    have hfd1 := (p1.hasFDerivAt (x := x)).pow 2
    have hfd : HasFDerivAt f (innerSL ℝ (witnessOp2 x)) x := by
      convert hfd0.add hfd1 using 1
      ext v
      simp only [add_apply, smul_apply, p0, p1, EuclideanSpace.proj, PiLp.proj_apply,
        smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, witnessOp2_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, Real.inner_apply]
      ring
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient
  obtain ⟨hsol, hAnn, hAle, hne⟩ := witness_exp_ode_sol witnessOp2 hL f hgrad
  exact ⟨hL, hf_conv, hf_diff, ⟨0, hmin0⟩, hsol, hAnn, hAle, hne⟩

/-- Non-degenerate 2D witness directly using `Papers.arxiv_2412_09077.diagPosDefOp2` with
quadratic potential `f(x) = (1 / 2) ‖x‖_{diagPosDefOp2}²`. -/
theorem continuous_ode_witness_diagPosDefOp2 :
    let hL : IsPosDefOp diagPosDefOp2 := isPosDefOp_diagPosDefOp2_and_nonscalar.1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * normL diagPosDefOp2 x ^ 2
    let a : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-2 * (Real.exp (t / 2) - 1)) • x₀
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) := X
    ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (realMinimizerSet f).Nonempty ∧
      IsSymplecticODESol diagPosDefOp2 hL f a b c x₀ X Z ∧
      (∀ t > 0, 0 ≤ deriv (fun s ↦ a s * b s) t) ∧
      (∀ t > 0, deriv (fun s ↦ a s * b s) t ≤ a t) ∧
      X 1 ≠ X 0 := by
  intro hL f a b c x₀ X Z
  have hf_eq : ∀ x, f x = (1 / 2 : ℝ) * ⟪diagPosDefOp2 x, x⟫_ℝ := fun x ↦ by
    simp [f, normL_sq hL.isPositive]
  have hf_fun : f = fun x ↦ (1 / 2 : ℝ) * ⟪diagPosDefOp2 x, x⟫_ℝ := funext hf_eq
  have hfd_at : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (innerSL ℝ (diagPosDefOp2 x)) x := fun x ↦ by
    rw [hf_fun]
    have h0 := (diagPosDefOp2.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    convert h0 using 1
    · rfl
    · ext v
      change ⟪diagPosDefOp2 x, v⟫_ℝ =
        (1 / 2 : ℝ) * (⟪diagPosDefOp2 x, v⟫_ℝ + ⟪diagPosDefOp2 v, x⟫_ℝ)
      rw [hL.isSymmetric.apply_clm v x, real_inner_comm v (diagPosDefOp2 x)]
      ring
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = diagPosDefOp2 x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hfd_at x)).gradient
  have hf_diff : ContDiff ℝ 1 f := by
    rw [hf_fun]
    exact contDiff_const.mul (diagPosDefOp2.contDiff.inner ℝ contDiff_id)
  have hf_conv : ConvexOn ℝ univ f := by
    rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hfd_at x))]
    intro x _ y _
    rw [hf_eq x, hf_eq y, inner_sub_right]
    have hquad : 0 ≤ ⟪diagPosDefOp2 (y - x), y - x⟫_ℝ := hL.inner_nonneg _
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hL.isSymmetric.apply_clm y x, real_inner_comm (diagPosDefOp2 x) y] at hquad
    linarith
  have hmin0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ realMinimizerSet f := by
    rw [mem_realMinimizerSet_iff]
    intro y
    rw [hf_eq 0, hf_eq y, map_zero, inner_zero_left, mul_zero]
    exact mul_nonneg (by norm_num) (hL.inner_nonneg y)
  obtain ⟨hsol, hAnn, hAle, hne⟩ := witness_exp_ode_sol diagPosDefOp2 hL f hgrad
  exact ⟨hf_conv, hf_diff, ⟨0, hmin0⟩, hsol, hAnn, hAle, hne⟩

end ExamplesAndWitnesses

end Papers.arxiv_2412_09077
